/-
  The contract library: the `Contract` monad, the storage and ABI types, and the constructs a
  `contract` declaration writes its functions in. Each construct has one Solidity form
  (`Construct.toSolidity`) and lemmas that state its behaviour. Design record: armada-laconic
  `labbook/2026-11-11-concrete-specification-design.md` §1 (the monad) and §2 (the storage
  types). Charter states no Armada or Nitro fact; an instance supplies its storage type `σ`
  and its custom-error type `ε`.
-/
import Charter.Basic

namespace Charter

variable {n m : Nat} {α β γ κ ν σ ε : Type}

/-! ## Value types -/

/-- A 160-bit account address. -/
structure Address where
  val : Fin (2 ^ 160)
  deriving DecidableEq, Repr

/-- An unsigned word of `n` bits: Solidity `uintN`. -/
structure UIntN (n : Nat) where
  val : Fin (2 ^ n)
  deriving DecidableEq, Repr

/-- A 256-bit unsigned word. -/
abbrev UInt256 := UIntN 256
/-- A 128-bit unsigned word. Two of them share one storage slot. -/
abbrev UInt128 := UIntN 128
/-- A 120-bit unsigned word. -/
abbrev UInt120 := UIntN 120

/-- A 32-byte value, such as a hash or a commitment. -/
structure Bytes32 where
  val : Fin (2 ^ 256)
  deriving DecidableEq, Repr

/-- A 4-byte value: a Solidity `bytes4`, such as an `IERC1271`/function-selector magic value.
Its number is the 4 bytes read big-endian, as `UIntN 32` reads a `uint32` (but see `AbiType
Bytes4`: its ABI word is left-aligned, not the same layout as a `uint32`'s). -/
structure Bytes4 where
  val : Fin (2 ^ 32)
  deriving DecidableEq, Repr

/-- A Solidity dynamic `bytes` value as a domain type: the raw `ByteArray` it carries, under a
name of its own, so a storage field, a parameter or a mapping value can say "Solidity `bytes`"
rather than borrow the host type. Its Solidity type (`Command.solType`) and its ABI encoding
(`AbiType SolBytes`, below) are exactly `ByteArray`'s. The coercions both ways let it flow into
every construct that takes raw bytes (`decode`, `keccak`, `call`) and let a raw result be bound
under the domain name (`let b : SolBytes ← value raw`). -/
structure SolBytes where
  data : ByteArray
  deriving DecidableEq, Inhabited

/-- The empty `bytes` value (Solidity `""`/`new bytes(0)`), the value zero storage holds. -/
def SolBytes.empty : SolBytes := ⟨ByteArray.empty⟩

/-- The number of bytes (Solidity `b.length`); the DSL's `bytesLen(b)` reads it. -/
def SolBytes.size (b : SolBytes) : Nat := b.data.size

def SolBytes.ofBytes (b : ByteArray) : SolBytes := ⟨b⟩

def SolBytes.toBytes (b : SolBytes) : ByteArray := b.data

instance : Coe SolBytes ByteArray := ⟨SolBytes.toBytes⟩
instance : Coe ByteArray SolBytes := ⟨SolBytes.ofBytes⟩

/-- A Solidity `bool` as a domain type, its first constructor `false` being the value zero
storage holds (the derived `Inhabited`). Its Solidity type (`Command.solType`) and its ABI
encoding (`AbiType SolBool`, below) are exactly `Bool`'s. The coercions both ways let it stand
wherever the DSL needs a condition (`require`, `if`, `? :`, `!`, `&&`, `||`) and let a `Bool`
result or literal be bound or stored under the domain name. -/
inductive SolBool where
  | false
  | true
  deriving DecidableEq, Inhabited, Repr

def SolBool.toBool : SolBool → Bool
  | .false => Bool.false
  | .true => Bool.true

def SolBool.ofBool : Bool → SolBool
  | Bool.false => .false
  | Bool.true => .true

instance : Coe SolBool Bool := ⟨SolBool.toBool⟩
instance : Coe Bool SolBool := ⟨SolBool.ofBool⟩

/-- An unsigned word: its width, its number, and the word of a number below the bound. -/
class Word (α : Type) where
  bits : Nat
  toNat : α → Nat
  ofNat? : Nat → Option α

instance : Word (UIntN n) where
  bits := n
  toNat x := x.val.val
  ofNat? m := if h : m < 2 ^ n then some ⟨⟨m, h⟩⟩ else none

/-- The 256-bit word of a word of at most 256 bits: the same number. -/
def Word.widen [Word α] (a : α) : UInt256 :=
  ⟨⟨Word.toNat a % 2 ^ 256, Nat.mod_lt _ (Nat.two_pow_pos 256)⟩⟩

/-- The 32-byte value of a word or an address: the same number, zero-extended, as Solidity's
`bytes32(uint256(x))` and `bytes32(uint256(uint160(a)))` give. -/
class ToBytes32 (α : Type) where
  toBytes32 : α → Bytes32

-- A word's 32 bytes come from `Word.widen`.
instance : ToBytes32 Address :=
  ⟨fun a => ⟨⟨a.val.val, Nat.lt_of_lt_of_le a.val.isLt (Nat.pow_le_pow_right (by decide) (by decide))⟩⟩⟩
instance [Word α] : ToBytes32 α := ⟨fun x => ⟨(Word.widen x).val⟩⟩

/-- A word literal: `m mod 2^n`. -/
instance : OfNat (UIntN n) m := ⟨⟨m % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩⟩

/-- The word of `m mod 2^n` (a total conversion, unlike `Word.ofNat?`'s partial check): Solidity's
implicit `uint256 → uintN` truncation, used where the source is already known to fit (such as a
`ByteArray.size`, far below `2^256`). -/
def UIntN.ofNat (m : Nat) : UIntN n := ⟨⟨m % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩⟩

/-- Words compare as numbers. -/
instance : LT (UIntN n) := ⟨fun a b => a.val < b.val⟩
instance : LE (UIntN n) := ⟨fun a b => a.val ≤ b.val⟩
instance (a b : UIntN n) : Decidable (a < b) := inferInstanceAs (Decidable (a.val < b.val))
instance (a b : UIntN n) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))

/-- Words of one width take the remainder as numbers; `a % 0 = a`, as Lean's `Fin` gives. The
emitted Solidity takes `%` only with a divisor that is a nonzero literal. -/
instance : Mod (UIntN n) := ⟨fun a b => ⟨a.val % b.val⟩⟩

/-- The word of a 32-byte value: the same number (Solidity `uint256(b)`). -/
def Bytes32.toWord (b : Bytes32) : UInt256 := ⟨b.val⟩

/-- The `bytes32` value of `n mod 2^256` (Solidity `bytes32(uint256(n))`). -/
def Bytes32.ofNat (n : Nat) : Bytes32 :=
  ⟨⟨n % 2 ^ 256, Nat.mod_lt _ (Nat.two_pow_pos 256)⟩⟩

/-- A `bytes32` literal: `m mod 2^256`. -/
instance : OfNat Bytes32 m := ⟨Bytes32.ofNat m⟩

/-- The `bytes4` value whose 4 bytes are the low 4 bytes of `n` (Solidity `bytes4(uint32(n))`). -/
def Bytes4.ofNat (n : Nat) : Bytes4 :=
  ⟨⟨n % 2 ^ 32, Nat.mod_lt _ (Nat.two_pow_pos 32)⟩⟩

/-- A `bytes4` literal: `m mod 2^32`. -/
instance : OfNat Bytes4 m := ⟨Bytes4.ofNat m⟩

/-- The number a `bytes4` value holds, zero-extended (Solidity `uint256(uint32(b))`); not the same
value as its ABI word (`AbiType Bytes4`), which is left-aligned. -/
def Bytes4.toWord (b : Bytes4) : UInt256 :=
  ⟨⟨b.val.val, Nat.lt_of_lt_of_le b.val.isLt (Nat.pow_le_pow_right (by decide) (by decide))⟩⟩

/-- The `bytes4` of a 256-bit word's low 4 bytes (Solidity `bytes4(uint32(w))`). -/
def Bytes4.ofWord (w : UInt256) : Bytes4 := Bytes4.ofNat w.val.val

/-- The 4 raw bytes of a `bytes4` value, big-endian (Solidity's own byte layout for `bytes4`,
not the 32-byte, right-padded ABI word `bytes4Bytes` gives): the prefix `abi.encodeWithSelector`
puts before its arguments' ABI encoding. -/
def Bytes4.toBytes (b : Bytes4) : ByteArray :=
  ⟨(Array.range 4).map fun i => (b.val.val / 2 ^ (8 * (3 - i)) % 256).toUInt8⟩

/-- A value whose `uint256` is the same number: Solidity `uint256(x)`. -/
class AsWord (α : Type) where
  asWord : α → UInt256

instance : AsWord Bytes32 := ⟨Bytes32.toWord⟩
instance : AsWord (UIntN n) := ⟨Word.widen⟩

/-! ## Storage types -/

/-- A Solidity `mapping`: a total function, where an unwritten key reads the default value. -/
structure Mapping (κ ν : Type) where
  get : κ → ν

/-- The mapping after one write. -/
def Mapping.set [DecidableEq κ] (m : Mapping κ ν) (k : κ) (v : ν) : Mapping κ ν :=
  ⟨fun k' => if k' = k then v else m.get k'⟩

/-- A Solidity fixed-size array `T[n]`. -/
structure FixedArray (n : Nat) (α : Type) where
  get : Fin n → α

/-- The array after one write at index `i` (Solidity `a[i] = v`). -/
def FixedArray.set (a : FixedArray n α) (i : Fin n) (v : α) : FixedArray n α :=
  ⟨fun i' => if i' = i then v else a.get i'⟩

/-- The address with number `n` (Solidity `address(n)`), such as a precompile's. -/
def Address.ofNat (n : Nat) : Address :=
  ⟨⟨n % 2 ^ 160, Nat.mod_lt _ (Nat.two_pow_pos 160)⟩⟩

/-- The address of a 32-byte value's low 20 bytes (Solidity `address(uint160(uint256(b)))`, such
as an unshield's recipient packed into an `npk`): the same number, modulo `2^160`. -/
def bytes32ToAddress (b : Bytes32) : Address := Address.ofNat b.val.val

theorem bytes32ToAddress_val (b : Bytes32) :
    (bytes32ToAddress b).val.val = b.val.val % 2 ^ 160 := rfl

/-- `(a * b) mod m` with no overflow in between (Solidity `mulmod`). The emitted Solidity takes
`mulmod` only with a nonzero literal modulus; here `m = 0` gives `0`. -/
def mulmod (a b m : UInt256) : UInt256 :=
  ⟨⟨(a.val.val * b.val.val) % m.val.val % 2 ^ 256, Nat.mod_lt _ (Nat.two_pow_pos 256)⟩⟩

/-- `(a + b) mod m` with no overflow in between (Solidity `addmod`), as `mulmod`. -/
def addmod (a b m : UInt256) : UInt256 :=
  ⟨⟨(a.val.val + b.val.val) % m.val.val % 2 ^ 256, Nat.mod_lt _ (Nat.two_pow_pos 256)⟩⟩

/-- Bitwise OR of two equal-width words (Solidity `a | b`): the number whose bits are the union
of `a`'s and `b`'s, always below `2^n` (a defensive `mod` keeps the result in range the same way
`mulmod`/`addmod` do, though OR of two values below `2^n` never needs to reduce). -/
def UIntN.lor (a b : UIntN n) : UIntN n :=
  ⟨⟨Nat.lor a.val.val b.val.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩⟩

/-- Values that share one storage slot, read and written together. -/
structure Packed (α : Type) where
  val : α

/-! ## The zero of storage

A contract's storage starts with every slot zero. For each value and storage type, `default` is
the value that zero storage holds: the number 0, the zero address, a mapping and a fixed array
of zeros. A storage structure that derives `Inhabited` from these instances has the genesis
storage as its `default`, so that a statement "from genesis" starts at `default`. An enum's first
constructor (value 0) and the empty `String` and `Array` are also what zero storage holds. -/

instance : Inhabited Address := ⟨⟨0⟩⟩
instance : Inhabited (UIntN n) := ⟨⟨⟨0, Nat.two_pow_pos n⟩⟩⟩
instance : Inhabited Bytes32 := ⟨⟨0⟩⟩
instance : Inhabited Bytes4 := ⟨⟨0⟩⟩
instance [Inhabited ν] : Inhabited (Mapping κ ν) := ⟨⟨fun _ => default⟩⟩
instance [Inhabited α] : Inhabited (FixedArray n α) := ⟨⟨fun _ => default⟩⟩
instance [Inhabited α] : Inhabited (Packed α) := ⟨⟨default⟩⟩

/-! ## ABI -/

/-- The big-endian 32-byte form of `n mod 2^256`, the ABI head of a static value. -/
def wordBytes (n : Nat) : ByteArray :=
  ⟨(Array.range 32).map fun i => (n / 2 ^ (8 * (31 - i)) % 256).toUInt8⟩

/-- The number the first 32 bytes of `b` hold as a big-endian word, or `none` when `b` is
shorter than one word: real `abi.decode` of a single scalar likewise only needs the buffer hold
at least one word, tolerating any trailing bytes (such as a return value's later tuple
components, read this way by `abiFieldAt` below). -/
def wordValue (b : ByteArray) : Option Nat :=
  if b.size ≥ 32 then some ((b.extract 0 32).data.foldl (fun acc x => acc * 256 + x.toNat) 0)
  else none

/-- The big-endian 4-byte form of `n mod 2^32`, left-aligned in a 32-byte word and padded with
zeros on the right, the ABI head of a `bytes4` (the Solidity ABI specification: a fixed-size
`bytesN` is right-padded, not left-padded like a number). -/
def bytes4Bytes (n : Nat) : ByteArray :=
  ⟨(Array.range 4).map fun i => (n / 2 ^ (8 * (3 - i)) % 256).toUInt8⟩ ++ ⟨Array.replicate 28 0⟩

/-- The number the first 4 bytes of a `bytes4` ABI word hold, or `none` when the input is
shorter than one word (see `wordValue`). -/
def bytes4Value (b : ByteArray) : Option Nat :=
  if b.size ≥ 32 then some ((b.data.extract 0 4).foldl (fun acc x => acc * 256 + x.toNat) 0)
  else none

/-- A type that crosses the ABI boundary: its Solidity type name, whether its ABI encoding is
dynamic, its encoding, and its decoding. For a static type, `encode` gives the head words; for a
dynamic type, it gives the tail that an offset points to (the Solidity ABI specification, "Formal
Specification of the Encoding"). Calldata is decoded once, at the edge (design record §4). -/
class AbiType (α : Type) where
  solidityName : String
  dynamic : Bool := false
  encode : α → ByteArray
  decode : ByteArray → Option α

/-- One part of a tuple: whether it is dynamic, and its encoding. -/
def AbiType.part [AbiType α] (x : α) : Bool × ByteArray :=
  (AbiType.dynamic α, AbiType.encode x)

/-- The ABI encoding of a tuple: the heads (a static part, or the offset of a dynamic part's tail
from the start of the tuple), then the tails of the dynamic parts, in order. `abi.encode(a, b)` is
`abiTuple [part a, part b]`, and a struct is the tuple of its fields. -/
def abiTuple (parts : List (Bool × ByteArray)) : ByteArray :=
  let headSize := parts.foldl (fun n (dyn, enc) => n + if dyn then 32 else enc.size) 0
  let (heads, tails) := parts.foldl (fun (heads, tails) (dyn, enc) =>
    if dyn then (heads ++ wordBytes (headSize + tails.size), tails ++ enc)
    else (heads ++ enc, tails)) (ByteArray.empty, ByteArray.empty)
  heads ++ tails

/-- The bytes, padded with zeros to a multiple of 32. -/
def padTo32 (b : ByteArray) : ByteArray :=
  b ++ ⟨Array.replicate ((32 - b.size % 32) % 32) 0⟩

/-- The byte range an ABI tuple's field at `headOffset` occupies in `b`: the head word itself
when the field's type is static (every static scalar `AbiType` instance in this library takes
exactly one word), or the tail its head's offset word points to, when the type is dynamic (the
Solidity ABI specification, "Formal Specification of the Encoding" — the head/tail split
`abiTuple` encodes, read back). `none` when the head, or (for a dynamic field) the tail its
offset names, runs past `b`. -/
def abiFieldAt (dyn : Bool) (headOffset : Nat) (b : ByteArray) : Option ByteArray :=
  if headOffset + 32 ≤ b.size then
    let head := b.extract headOffset (headOffset + 32)
    if dyn then (wordValue head).bind fun off =>
      if off ≤ b.size then some (b.extract off b.size) else none
    else some head
  else none

/-- `n` elements of a uniform ABI type, back-to-back by their own one-word heads (Solidity's
`T[]`/`T[n]` body, after any length word), starting at element index `i`: plain structural
recursion on `n`, not `List.range`/`List.mapM` (needed for the `decide +kernel` proofs of a
round trip through a nested dynamic array to reduce by the kernel's ordinary iota rule on a
closed input). -/
def decodeAbiElemsFrom (α : Type) [AbiType α] (b : ByteArray) : Nat → Nat → Option (List α)
  | 0, _ => some []
  | n + 1, i => do
    let x ← (abiFieldAt (AbiType.dynamic α) (i * 32) b).bind AbiType.decode
    let rest ← decodeAbiElemsFrom α b n (i + 1)
    some (x :: rest)

def decodeAbiElems (α : Type) [AbiType α] (n : Nat) (b : ByteArray) : Option (List α) :=
  decodeAbiElemsFrom α b n 0

instance : AbiType ByteArray where
  solidityName := "bytes"
  dynamic := true
  encode b := wordBytes b.size ++ padTo32 b
  decode b :=
    if b.size < 32 then none else
    (wordValue (b.extract 0 32)).bind fun n =>
      if 32 + n ≤ b.size then some (b.extract 32 (32 + n)) else none

instance : AbiType String where
  solidityName := "string"
  dynamic := true
  encode s := wordBytes s.toUTF8.size ++ padTo32 s.toUTF8
  decode b :=
    if b.size < 32 then none else
    (wordValue (b.extract 0 32)).bind fun n =>
      if 32 + n ≤ b.size then String.fromUTF8? (b.extract 32 (32 + n)) else none

instance [AbiType α] : AbiType (List α) where
  solidityName := s!"{AbiType.solidityName α}[]"
  dynamic := true
  encode xs := wordBytes xs.length ++ abiTuple (xs.map AbiType.part)
  decode b :=
    if b.size < 32 then none else
    (wordValue (b.extract 0 32)).bind fun n => decodeAbiElems α n (b.extract 32 b.size)

instance [AbiType α] : AbiType (FixedArray n α) where
  solidityName := s!"{AbiType.solidityName α}[{n}]"
  dynamic := AbiType.dynamic α
  encode xs := abiTuple ((List.finRange n).map fun i => AbiType.part (xs.get i))
  decode _ := none

instance : AbiType (UIntN n) where
  solidityName := s!"uint{n}"
  encode x := wordBytes x.val.val
  decode b := (wordValue b).bind Word.ofNat?

instance : AbiType Bytes32 where
  solidityName := "bytes32"
  encode x := wordBytes x.val.val
  decode b := (wordValue b).bind fun n => if h : n < 2 ^ 256 then some ⟨⟨n, h⟩⟩ else none

instance : AbiType Address where
  solidityName := "address"
  encode x := wordBytes x.val.val
  decode b := (wordValue b).bind fun n => if h : n < 2 ^ 160 then some ⟨⟨n, h⟩⟩ else none

instance : AbiType Bytes4 where
  solidityName := "bytes4"
  encode x := bytes4Bytes x.val.val
  decode b := (bytes4Value b).bind fun n => if h : n < 2 ^ 32 then some ⟨⟨n, h⟩⟩ else none

/-- A fixed-size array value given by its elements: Solidity `[a, b]`. Its ABI encoding is that
of a fixed-size array of its elements. -/
structure Static (α : Type) where
  elems : List α

instance [AbiType α] : AbiType (Static α) where
  solidityName := s!"{AbiType.solidityName α}[]"
  dynamic := AbiType.dynamic α
  encode xs := abiTuple (xs.elems.map AbiType.part)
  decode _ := none

instance : AbiType Bool where
  solidityName := "bool"
  encode b := wordBytes (if b then 1 else 0)
  decode b := match wordValue b with
    | some 0 => some false
    | some 1 => some true
    | _ => none

/-- `bytes`, encoded and decoded exactly as the `ByteArray` it carries. -/
instance : AbiType SolBytes where
  solidityName := "bytes"
  dynamic := true
  encode x := AbiType.encode x.data
  decode b := (AbiType.decode (α := ByteArray) b).map SolBytes.mk

/-- `bool`, encoded and decoded exactly as the `Bool` it stands for. -/
instance : AbiType SolBool where
  solidityName := "bool"
  encode x := AbiType.encode x.toBool
  decode b := (AbiType.decode (α := Bool) b).map SolBool.ofBool

/-! ## The monad -/

/-- A call to a token contract that a construct makes. -/
inductive TokenCall where
  | transfer (to : Address) (amount : UInt256)
  | transferFrom (src dst : Address) (amount : UInt256)

/-- The external world a call can reach. Its behaviour is a hypothesis of each proof, not a
model of the other contracts (design record §1). -/
structure World where
  /-- Whether the token at the address accepts the call. -/
  tokenAccepts : Address → TokenCall → Bool
  /-- The return data of an external call, or `none` when the callee reverts. -/
  call : Address → ByteArray → Option ByteArray
  /-- The return data of a call of a linked library function, by `"Library.function"` and the
  ABI-encoded arguments; `none` when it reverts. -/
  library : String → ByteArray → Option ByteArray
  /-- Keccak-256 of a byte string. -/
  keccak : ByteArray → Bytes32
  /-- Whether the address holds contract code (Solidity `addr.code.length > 0`); `false` for
  every address by default, so an existing `World` literal still elaborates unchanged. -/
  hasCode : Address → Bool := fun _ => false
  /-- The signer address a signature recovers (Solidity `ecrecover`); the zero address for
  every input by default. -/
  ecrecover : Bytes32 → UIntN 8 → Bytes32 → Bytes32 → Address := fun _ _ _ _ => Address.ofNat 0
  /-- The return data of a call that also sends value (Solidity `target.call{value: v}(data)`);
  `call` with the value ignored by default, so an existing `World` literal still elaborates
  unchanged. -/
  callValue : Address → UInt256 → ByteArray → Option ByteArray := fun target _ data => call target data

/-- The context of one call. `chainId`, `timestamp` and `gasPrice` default to `0` so that an
existing `Env` literal (built with the four original fields) still elaborates unchanged. -/
structure Env where
  caller : Address
  value : UInt256
  self : Address
  ext : World
  /-- `block.chainid`. -/
  chainId : UInt256 := 0
  /-- `block.timestamp`. -/
  timestamp : UInt256 := 0
  /-- `tx.gasprice`. -/
  gasPrice : UInt256 := 0

/-- A log entry. -/
structure Event where
  topics : List Bytes32
  data : ByteArray
  deriving DecidableEq

/-- The outcome of a contract function: a value, the new storage and the logs; or a revert
with a custom-error value. A revert carries no string. -/
inductive Result (σ ε α : Type) where
  | ok (a : α) (s : σ) (logs : List Event)
  | revert (e : ε)
  deriving DecidableEq

/-- Whether the outcome is a success. On a closed term the kernel decides it
(`decide +kernel`), which gives a call's success without stating its post-state. -/
def Result.isOk : Result σ ε α → Bool
  | .ok .. => true
  | .revert _ => false

theorem Result.exists_ok_of_isOk {r : Result σ ε α} (h : r.isOk = true) :
    ∃ a s logs, r = .ok a s logs := by
  cases r with
  | ok a s logs => exact ⟨a, s, logs, rfl⟩
  | revert e => simp [Result.isOk] at h

/-- A contract function over storage `σ` with custom errors `ε` and result `α`. -/
def Contract (σ ε α : Type) := Env → σ → Result σ ε α

instance : Monad (Contract σ ε) where
  pure a := fun _ s => .ok a s []
  bind x f := fun env s =>
    match x env s with
    | .ok a s₁ logs₁ =>
      match f a env s₁ with
      | .ok b s₂ logs₂ => .ok b s₂ (logs₁ ++ logs₂)
      | .revert e => .revert e
    | .revert e => .revert e

/-! ## Constructs -/

namespace Contract

/-- Read a storage field. -/
def getField (field : σ → α) : Contract σ ε α :=
  fun _ s => .ok (field s) s []

/-- Write a storage field. -/
def setField (set : α → σ → σ) (a : α) : Contract σ ε Unit :=
  fun _ s => .ok () (set a s) []

/-- Read one entry of a storage mapping. -/
def mapRead (field : σ → Mapping κ ν) (k : κ) : Contract σ ε ν :=
  fun _ s => .ok ((field s).get k) s []

/-- Write one entry of a storage mapping. -/
def mapWrite [DecidableEq κ] (field : σ → Mapping κ ν) (set : Mapping κ ν → σ → σ)
    (k : κ) (v : ν) : Contract σ ε Unit :=
  fun _ s => .ok () (set ((field s).set k v) s) []

/-- Revert with `e` unless `c` holds. -/
def require (c : Bool) (e : ε) : Contract σ ε Unit :=
  fun _ s => if c then .ok () s [] else .revert e

/-- Append a log entry. -/
def emit (ev : Event) : Contract σ ε Unit :=
  fun _ s => .ok () s [ev]

/-- Call a token contract; revert with `e` when the token does not accept the call. -/
def tokenCall (token : Address) (c : TokenCall) (e : ε) : Contract σ ε Unit :=
  fun env s => if env.ext.tokenAccepts token c then .ok () s [] else .revert e

/-- Transfer `amount` of a token to `to` from this contract's own balance (Solidity
`IERC20(token).transfer(to, amount)`); revert with `e` when the token does not accept the
call. -/
def tokenTransfer (token to : Address) (amount : UInt256) (e : ε) : Contract σ ε Unit :=
  tokenCall token (.transfer to amount) e

/-- Call another contract and return its return data; revert with `e` when the callee reverts. -/
def extCall (target : Address) (data : ByteArray) (e : ε) : Contract σ ε ByteArray :=
  fun env s =>
    match env.ext.call target data with
    | some out => .ok out s []
    | none => .revert e

/-- Call another contract with a selector-prefixed, ABI-encoded calldata (Solidity
`target.call(abi.encodeWithSelector(sel, args))`), the standard inter-contract call form (no
`fallback()` dispatch); revert with `e` when the callee reverts. -/
def callSelector (target : Address) (sel : Bytes4) (args : ByteArray) (e : ε) :
    Contract σ ε ByteArray :=
  extCall target (Bytes4.toBytes sel ++ args) e

/-- `staticcall` with a selector-prefixed, ABI-encoded calldata (Solidity
`target.staticcall(abi.encodeWithSelector(sel, args))`); revert with `e` when the callee
reverts. The world gives no read/write distinction (`World.call` serves both), as the existing
`extCall`/`staticCall` pair already does. -/
def staticCallSelector (target : Address) (sel : Bytes4) (args : ByteArray) (e : ε) :
    Contract σ ε ByteArray :=
  extCall target (Bytes4.toBytes sel ++ args) e

/-- Whether an address holds contract code (Solidity `addr.code.length > 0`), such as an
EIP-1271 signer that must be a contract. -/
def hasCode (addr : Address) : Contract σ ε Bool :=
  fun env s => .ok (env.ext.hasCode addr) s []

/-- The signer address a signature recovers (Solidity `ecrecover(digest, v, r, s)`). -/
def ecrecover (digest : Bytes32) (v : UIntN 8) (r sig : Bytes32) : Contract σ ε Address :=
  fun env s => .ok (env.ext.ecrecover digest v r sig) s []

/-- Call another contract, sending `val` with the call (Solidity
`target.call{value: val}(data)`); revert with `e` when the callee reverts. -/
def callValue (target : Address) (val : UInt256) (data : ByteArray) (e : ε) :
    Contract σ ε ByteArray :=
  fun env s =>
    match env.ext.callValue target val data with
    | some out => .ok out s []
    | none => .revert e

/-- `staticcall` with a selector-prefixed, ABI-encoded calldata, reporting failure instead of
reverting (Solidity `(bool ok, bytes memory out) = target.staticcall(abi.encodeWithSelector(sel,
args))`, with no `if (!ok) revert` after it): the EIP-1271/Nitro pattern of trying a call and
falling back when it fails, rather than treating failure as this call's own error. -/
def tryStaticCallSelector (target : Address) (sel : Bytes4) (args : ByteArray) :
    Contract σ ε (Bool × ByteArray) :=
  fun env s =>
    match env.ext.call target (Bytes4.toBytes sel ++ args) with
    | some out => .ok (true, out) s []
    | none => .ok (false, ByteArray.empty) s []

/-- Call a function of a linked library (`Library.function`) and return its return data; revert
with `e` when it reverts. -/
def libCall (fn : String) (data : ByteArray) (e : ε) : Contract σ ε ByteArray :=
  fun env s =>
    match env.ext.library fn data with
    | some out => .ok out s []
    | none => .revert e

/-- Keccak-256 of `data` (Solidity `keccak256(data)`). -/
def keccak (data : ByteArray) : Contract σ ε Bytes32 :=
  fun env s => .ok (env.ext.keccak data) s []

/-- Whether `candidate` authorized `digest` signed by `(v, r, sig)`: as an EOA, when `ecrecover`
recovers `candidate` itself; or, when `candidate` holds contract code, via EIP-1271
(`candidate`'s `isValidSignature`-shaped `staticcall`, at selector `sel`, returning the magic
value `magic`) — the two ways `armada-nitro`'s `NitroUtils.isAuthorizedBy` lets a participant
authorize a message, built only from the same world hooks `ecrecover`/`hasCode`/
`tryStaticCallSelector` read (`sel` and `magic` are parameters, so the construct names no
particular protocol's selector or magic value); written as one flat function of `env`/`s`, not
a `do`-composition of those three constructs, so the construct reduces directly (no `Contract`
bind chain to unfold) for the evaluation lemma below.
`sigBytes` is the caller's own encoding of the signature for the EIP-1271 call; this shallow
model does not fix one packing of `v`/`r`/`sig` into it. -/
def isAuthorizedBy (digest : Bytes32) (v : UIntN 8) (r sig : Bytes32) (candidate : Address)
    (sel magic : Bytes4) (sigBytes : ByteArray) : Contract σ ε Bool :=
  fun env s =>
    .ok (env.ext.ecrecover digest v r sig == candidate || (env.ext.hasCode candidate &&
        match env.ext.call candidate
            (Bytes4.toBytes sel ++ abiTuple [AbiType.part digest, AbiType.part sigBytes]) with
        | some out => (abiFieldAt false 0 out).bind AbiType.decode == some magic
        | none => false)) s []

/-- Parse a raw value into `Option α` by a zero sentinel: `none` when `raw` is the type's zero
(`default`), `some raw` otherwise (design record `2026-11-24-pool-for-nitro.md` §2.3/D-b: "the
parsed call is a typed value, not the ABI's tagged fields" — a value whose absence an ABI caller
spells as the type's own zero, such as an optional `address`, parsed once at the edge into a real
`Option`, rather than carried onward as a bare possibly-zero value and a separate tag). -/
def optionOfZero [Inhabited α] [DecidableEq α] (raw : α) : Contract σ ε (Option α) :=
  fun _ s => .ok (if raw = default then none else some raw) s []

/-- Run `body` for each index below `n`, after a check that `n` is at most `bound`
(design record §4: every loop has a declared bound). -/
def forBounded (n bound : Nat) (e : ε) (body : Nat → Contract σ ε Unit) : Contract σ ε Unit := do
  require (decide (n ≤ bound)) e
  (List.range n).forM body

/-- Fold `body` over each index below `n`, from `init`, after a check that `n` is at most
`bound` (design record §4). -/
def foldBounded (n bound : Nat) (e : ε) (init : β) (body : Nat → β → Contract σ ε β) :
    Contract σ ε β := do
  require (decide (n ≤ bound)) e
  (List.range n).foldlM (fun acc i => body i acc) init

/-- Run `body` for each index below the literal count `n`, with no bound check (design record
§4: a loop whose count is a Lean literal needs no runtime check). -/
def forRange (n : Nat) (body : Nat → Contract σ ε Unit) : Contract σ ε Unit :=
  (List.range n).forM body

/-- Fold `body` over each index below the literal count `n`, from `init`, with no bound check. -/
def foldRange (n : Nat) (init : β) (body : Nat → β → Contract σ ε β) : Contract σ ε β :=
  (List.range n).foldlM (fun acc i => body i acc) init

/-- The element at index `i`; revert with `e` when `i` is not below the length. -/
def indexAt (xs : List α) (i : Nat) (e : ε) : Contract σ ε α :=
  fun _ s =>
    match xs[i]? with
    | some a => .ok a s []
    | none => .revert e

/-- The element at index `k` of a storage `FixedArray`; revert with `e` when `k` is not below
the array's length. -/
def arrRead (field : σ → FixedArray n α) (k : Nat) (e : ε) : Contract σ ε α :=
  fun _ s => if h : k < n then .ok ((field s).get ⟨k, h⟩) s [] else .revert e

/-- Write the element at index `k` of a storage `FixedArray`; revert with `e` when `k` is not
below the array's length. -/
def arrWrite (field : σ → FixedArray n α) (set : FixedArray n α → σ → σ) (k : Nat) (v : α)
    (e : ε) : Contract σ ε Unit :=
  fun _ s => if h : k < n then .ok () (set ((field s).set ⟨k, h⟩ v) s) [] else .revert e

/-- The caller of the current call (`msg.sender`). -/
def caller : Contract σ ε Address :=
  fun env s => .ok env.caller s []

/-- The address of the contract (`address(this)`). -/
def selfAddress : Contract σ ε Address :=
  fun env s => .ok env.self s []

/-- The chain ID (`block.chainid`). -/
def chainId : Contract σ ε UInt256 :=
  fun env s => .ok env.chainId s []

/-- The timestamp of the current block (`block.timestamp`). -/
def timestamp : Contract σ ε UInt256 :=
  fun env s => .ok env.timestamp s []

/-- `tx.gasprice`. -/
def gasPrice : Contract σ ε UInt256 :=
  fun env s => .ok env.gasPrice s []

/-- The value sent with the current call (`msg.value`): the same `Env.value` a token transfer's
own call context carries, read here under its Solidity name. -/
def msgValue : Contract σ ε UInt256 :=
  fun env s => .ok env.value s []

/-- Revert with `e`. -/
def revert (e : ε) : Contract σ ε α :=
  fun _ _ => .revert e

/-- `a + b`; revert with `e` when the sum is not below `2^256`. -/
def addChecked (a b : UInt256) (e : ε) : Contract σ ε UInt256 :=
  fun _ s => if h : a.val.val + b.val.val < 2 ^ 256 then .ok ⟨⟨_, h⟩⟩ s [] else .revert e

/-- `a - b`; revert with `e` when `b > a`. -/
def subChecked (a b : UInt256) (e : ε) : Contract σ ε UInt256 :=
  fun _ s =>
    if b.val.val ≤ a.val.val then .ok ⟨⟨a.val.val - b.val.val, by omega⟩⟩ s [] else .revert e

/-- `a * b`; revert with `e` when the product is not below `2^256`. -/
def mulChecked (a b : UInt256) (e : ε) : Contract σ ε UInt256 :=
  fun _ s => if h : a.val.val * b.val.val < 2 ^ 256 then .ok ⟨⟨_, h⟩⟩ s [] else .revert e

/-- `a / b`, rounded down; revert with `e` when `b = 0`. -/
def divChecked (a b : UInt256) (e : ε) : Contract σ ε UInt256 :=
  fun _ s =>
    if b.val.val = 0 then .revert e
    else .ok ⟨⟨a.val.val / b.val.val, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.val.isLt⟩⟩ s []

/-- Decode ABI bytes into a value of `α`; revert with `e` when the bytes do not decode. -/
def decode [AbiType α] (b : ByteArray) (e : ε) : Contract σ ε α :=
  fun _ s =>
    match AbiType.decode b with
    | some a => .ok a s []
    | none => .revert e

/-- The narrower word of a 256-bit word; revert with `e` when the number does not fit. -/
def narrow [Word α] (x : UInt256) (e : ε) : Contract σ ε α :=
  fun _ s =>
    match Word.ofNat? x.val.val with
    | some a => .ok a s []
    | none => .revert e

/-! ### Construct lemmas -/

theorem require_ok (e : ε) (env : Env) (s : σ) :
    (require true e : Contract σ ε Unit) env s = .ok () s [] := rfl

theorem require_revert (e : ε) (env : Env) (s : σ) :
    (require false e : Contract σ ε Unit) env s = .revert e := rfl

theorem revert_revert (e : ε) (env : Env) (s : σ) :
    (revert e : Contract σ ε α) env s = .revert e := rfl

theorem caller_ok (env : Env) (s : σ) :
    (caller : Contract σ ε Address) env s = .ok env.caller s [] := rfl

theorem chainId_ok (env : Env) (s : σ) :
    (chainId : Contract σ ε UInt256) env s = .ok env.chainId s [] := rfl

theorem timestamp_ok (env : Env) (s : σ) :
    (timestamp : Contract σ ε UInt256) env s = .ok env.timestamp s [] := rfl

theorem gasPrice_ok (env : Env) (s : σ) :
    (gasPrice : Contract σ ε UInt256) env s = .ok env.gasPrice s [] := rfl

theorem tokenTransfer_ok (token to : Address) (amount : UInt256) (e : ε) (env : Env) (s : σ)
    (h : env.ext.tokenAccepts token (.transfer to amount) = true) :
    (tokenTransfer token to amount e : Contract σ ε Unit) env s = .ok () s [] := by
  simp [tokenTransfer, tokenCall, h]

theorem tokenTransfer_revert (token to : Address) (amount : UInt256) (e : ε) (env : Env) (s : σ)
    (h : env.ext.tokenAccepts token (.transfer to amount) = false) :
    (tokenTransfer token to amount e : Contract σ ε Unit) env s = .revert e := by
  simp [tokenTransfer, tokenCall, h]

theorem callSelector_ok (target : Address) (sel : Bytes4) (args out : ByteArray) (e : ε)
    (env : Env) (s : σ) (h : env.ext.call target (Bytes4.toBytes sel ++ args) = some out) :
    (callSelector target sel args e : Contract σ ε ByteArray) env s = .ok out s [] := by
  simp [callSelector, extCall, h]

theorem staticCallSelector_ok (target : Address) (sel : Bytes4) (args out : ByteArray) (e : ε)
    (env : Env) (s : σ) (h : env.ext.call target (Bytes4.toBytes sel ++ args) = some out) :
    (staticCallSelector target sel args e : Contract σ ε ByteArray) env s = .ok out s [] := by
  simp [staticCallSelector, extCall, h]

theorem hasCode_ok (addr : Address) (env : Env) (s : σ) :
    (hasCode addr : Contract σ ε Bool) env s = .ok (env.ext.hasCode addr) s [] := rfl

theorem ecrecover_ok (digest : Bytes32) (v : UIntN 8) (r sig : Bytes32) (env : Env) (s : σ) :
    (ecrecover digest v r sig : Contract σ ε Address) env s
      = .ok (env.ext.ecrecover digest v r sig) s [] := rfl

theorem callValue_ok (target : Address) (val : UInt256) (data out : ByteArray) (e : ε)
    (env : Env) (s : σ) (h : env.ext.callValue target val data = some out) :
    (callValue target val data e : Contract σ ε ByteArray) env s = .ok out s [] := by
  simp [callValue, h]

theorem tryStaticCallSelector_ok (target : Address) (sel : Bytes4) (args out : ByteArray)
    (env : Env) (s : σ) (h : env.ext.call target (Bytes4.toBytes sel ++ args) = some out) :
    (tryStaticCallSelector target sel args : Contract σ ε (Bool × ByteArray)) env s
      = .ok (true, out) s [] := by
  simp [tryStaticCallSelector, h]

theorem tryStaticCallSelector_none (target : Address) (sel : Bytes4) (args : ByteArray)
    (env : Env) (s : σ) (h : env.ext.call target (Bytes4.toBytes sel ++ args) = none) :
    (tryStaticCallSelector target sel args : Contract σ ε (Bool × ByteArray)) env s
      = .ok (false, ByteArray.empty) s [] := by
  simp [tryStaticCallSelector, h]

theorem decode_ok [AbiType α] (b : ByteArray) (e : ε) (a : α) (env : Env) (s : σ)
    (h : AbiType.decode b = some a) :
    (decode b e : Contract σ ε α) env s = .ok a s [] := by
  simp [decode, h]

theorem decode_revert [AbiType α] (b : ByteArray) (e : ε) (env : Env) (s : σ)
    (h : AbiType.decode (α := α) b = none) :
    (decode b e : Contract σ ε α) env s = .revert e := by
  simp [decode, h]

theorem isAuthorizedBy_eq (digest : Bytes32) (v : UIntN 8) (r sig : Bytes32) (candidate : Address)
    (sel magic : Bytes4) (sigBytes : ByteArray) (env : Env) (s : σ) :
    (isAuthorizedBy digest v r sig candidate sel magic sigBytes : Contract σ ε Bool) env s
      = .ok (env.ext.ecrecover digest v r sig == candidate || (env.ext.hasCode candidate &&
          match env.ext.call candidate
              (Bytes4.toBytes sel ++ abiTuple [AbiType.part digest, AbiType.part sigBytes]) with
          | some out => (abiFieldAt false 0 out).bind AbiType.decode == some magic
          | none => false)) s [] := by
  rfl

theorem optionOfZero_none [Inhabited α] [DecidableEq α] (env : Env) (s : σ) :
    (optionOfZero (default : α) : Contract σ ε (Option α)) env s = .ok none s [] := by
  simp [optionOfZero]

theorem optionOfZero_some [Inhabited α] [DecidableEq α] (raw : α) (h : raw ≠ default)
    (env : Env) (s : σ) :
    (optionOfZero raw : Contract σ ε (Option α)) env s = .ok (some raw) s [] := by
  simp [optionOfZero, h]

/-- A value parsed by `optionOfZero` round-trips back to the raw value under `getD default`: the
Solidity side needs no separate representation for `Option` (`Command.lean` erases it to the
payload's own type), because this identity holds regardless of which branch the value took. -/
theorem optionOfZero_getD_eq [Inhabited α] [DecidableEq α] (raw : α) :
    (if raw = default then (none : Option α) else some raw).getD default = raw := by
  split <;> simp_all

theorem msgValue_ok (env : Env) (s : σ) :
    (msgValue : Contract σ ε UInt256) env s = .ok env.value s [] := rfl

theorem addChecked_ok (a b : UInt256) (e : ε) (h : a.val.val + b.val.val < 2 ^ 256)
    (env : Env) (s : σ) :
    (addChecked a b e : Contract σ ε UInt256) env s = .ok ⟨⟨_, h⟩⟩ s [] := by
  simp [addChecked, h]


theorem subChecked_ok (a b : UInt256) (e : ε) (h : b.val.val ≤ a.val.val) (env : Env) (s : σ) :
    (subChecked a b e : Contract σ ε UInt256) env s =
      .ok ⟨⟨a.val.val - b.val.val, by omega⟩⟩ s [] := by simp [subChecked, h]

theorem subChecked_revert (a b : UInt256) (e : ε) (h : a.val.val < b.val.val) (env : Env) (s : σ) :
    (subChecked a b e : Contract σ ε UInt256) env s = .revert e := by
  simp only [subChecked]
  rw [ite_eq_right (by omega)]

theorem setField_getField (get : σ → α) (set : α → σ → σ) (hget : ∀ a s, get (set a s) = a)
    (a : α) (env : Env) (s : σ) :
    ((setField set a >>= fun _ => getField get) : Contract σ ε α) env s = .ok a (set a s) [] := by
  have hrun : ((setField set a >>= fun _ => getField get) : Contract σ ε α) env s
      = .ok (get (set a s)) (set a s) [] := rfl
  rw [hrun, hget]

theorem mapWrite_mapRead [DecidableEq κ] (field : σ → Mapping κ ν) (set : Mapping κ ν → σ → σ)
    (hfield : ∀ m s, field (set m s) = m) (k : κ) (v : ν) (env : Env) (s : σ) :
    ((mapWrite field set k v >>= fun _ => mapRead field k) : Contract σ ε ν) env s
      = .ok v (set ((field s).set k v) s) [] := by
  have hrun : ((mapWrite field set k v >>= fun _ => mapRead field k) : Contract σ ε ν) env s
      = .ok ((field (set ((field s).set k v) s)).get k) (set ((field s).set k v) s) [] := rfl
  rw [hrun, hfield]
  simp [Mapping.set]

theorem forBounded_bound (n bound : Nat) (e : ε) (body : Nat → Contract σ ε Unit)
    (h : bound < n) (env : Env) (s : σ) :
    forBounded n bound e body env s = .revert e := by
  have hc : decide (n ≤ bound) = false := decide_eq_false (by omega)
  unfold forBounded
  rw [hc]
  rfl

theorem arrWrite_arrRead (field : σ → FixedArray n α) (set : FixedArray n α → σ → σ)
    (hfield : ∀ a s, field (set a s) = a) (k : Nat) (v : α) (e : ε) (h : k < n)
    (env : Env) (s : σ) :
    ((arrWrite field set k v e >>= fun _ => arrRead field k e) : Contract σ ε α) env s
      = .ok v (set ((field s).set ⟨k, h⟩ v) s) [] := by
  unfold arrWrite arrRead
  simp only [h, dite_true, bind, Bind.bind]
  simp [hfield, FixedArray.set]

end Contract

/-! ## Solidity forms -/

/-- The constructs of the library, one constructor each. -/
inductive Construct where
  | getField | setField | mapRead | mapWrite | require | emit | tokenCall | tokenTransfer
  | extCall | forBounded | caller | selfAddress | revert | addChecked | subChecked | mulChecked
  | divChecked | decode | widen | narrow | libCall | keccak | staticCall | foldBounded | indexAt
  | forRange | foldRange | arrRead | arrWrite | chainId | timestamp | gasPrice
  | callSelector | staticCallSelector | bytes32ToAddress
  deriving DecidableEq, Repr

/-- The Solidity text of each construct, with `$`-named holes that the emitter fills. -/
def Construct.toSolidity : Construct → String
  | .getField => "$x = $field;"
  | .setField => "$field = $x;"
  | .mapRead => "$x = $map[$key];"
  | .mapWrite => "$map[$key] = $x;"
  | .require => "if (!($cond)) revert $Error();"
  | .emit => "emit $Event($args);"
  | .tokenCall => "SafeERC20.$fn(IERC20($token), $args);"
  | .extCall => "(bool ok, bytes memory $out) = $target.call($data); if (!ok) revert $Error();"
  | .forBounded => "if ($n > $bound) revert $Error(); for (uint256 i = 0; i < $n; ++i) { $body }"
  | .caller => "$x = msg.sender;"
  | .selfAddress => "$x = address(this);"
  | .revert => "revert $Error();"
  | .addChecked => "unchecked { $x = $a + $b; } if ($x < $a) revert $Error();"
  | .subChecked => "if ($b > $a) revert $Error(); unchecked { $x = $a - $b; }"
  | .mulChecked => "if ($a != 0 && $b > type(uint256).max / $a) revert $Error(); unchecked { $x = $a * $b; }"
  | .divChecked => "if ($b == 0) revert $Error(); unchecked { $x = $a / $b; }"
  | .decode => "$x = abi.decode($data, ($Type));"
  | .widen => "$x = $a;"
  | .narrow => "if ($a > type($Type).max) revert $Error(); $x = $Type($a);"
  | .libCall => "$x = $Library.$fn($args);"
  | .keccak => "$x = keccak256($data);"
  | .staticCall => "(bool ok, bytes memory $out) = $target.staticcall($data); if (!ok) revert $Error();"
  | .foldBounded => "if ($n > $bound) revert $Error(); $T $acc = $init; for (uint256 i = 0; i < $n; ++i) { $body $acc = $next; }"
  | .indexAt => "if ($i >= $xs.length) revert $Error(); $x = $xs[$i];"
  | .forRange => "for (uint256 i = 0; i < $n; ++i) { $body }"
  | .foldRange => "$T $acc = $init; for (uint256 i = 0; i < $n; ++i) { $body $acc = $next; }"
  | .arrRead => "if (!($k < $n)) revert $Error(); $x = $arr[$k];"
  | .arrWrite => "if (!($k < $n)) revert $Error(); $arr[$k] = $x;"
  | .chainId => "$x = block.chainid;"
  | .timestamp => "$x = block.timestamp;"
  | .gasPrice => "$x = tx.gasprice;"
  | .tokenTransfer => "if (!IERC20($token).transfer($to, $amount)) revert $Error();"
  | .callSelector =>
    "(bool ok, bytes memory $out) = $target.call(abi.encodeWithSelector($sel, $args)); if (!ok) revert $Error();"
  | .staticCallSelector =>
    "(bool ok, bytes memory $out) = $target.staticcall(abi.encodeWithSelector($sel, $args)); if (!ok) revert $Error();"
  | .bytes32ToAddress => "$x = address(uint160(uint256($b)));"

end Charter
