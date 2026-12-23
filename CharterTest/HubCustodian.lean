/-
  A HubCustodian-like test contract: the five new first-class Solidity primitives together in one
  realistic contract (armada-sol `HubCustodianContract.lean`'s own shape). Covers:
  - a multi-arg `view` linked library function (Charter/Command.lean's `libD`/`libcall`,
    Charter/Sol.lean's `LibraryFn.params`/`.view`);
  - a `bytes32 public constant` and `bytes4` constants (`Sol.StateVar.isPublic`, the typed
    constant printer);
  - a `payable` function using `callValue`/`msgValue`, and `receive() external payable {}`;
  - an indexed event parameter;
  - `bytesLen` and an `isValidSignature` returning `bytes4`, with the EIP-1271 early-return
    pattern via the `if … { … } else { … }` statement form.
-/
import Charter

open Charter

namespace CharterTest.HubCustodianTest

namespace HubCustodianTypes

structure Storage where
  nonce : UInt256

inductive Error where
  | badSig | execFailed
  deriving DecidableEq

instance : Inhabited Storage := ⟨⟨default⟩⟩

/-- An FROST signature, decoded from the raw `bytes` an `isValidSignature` caller supplies
(armada-sol `HubCustodianContract.lean`'s own `FROST`-verified signature shape). -/
structure Sig where
  px : UInt256
  py : UInt256

instance : AbiType Sig where
  solidityName := "Sig"
  encode p := abiTuple [AbiType.part p.px, AbiType.part p.py]
  decode b :=
    if b.size = 64 then do
      let px ← AbiType.decode (b.extract 0 32)
      let py ← AbiType.decode (b.extract 32 64)
      some ⟨px, py⟩
    else none

end HubCustodianTypes

open HubCustodianTypes in
contract HubCustodianSol storage Storage errors Error
  library view FROST verify (px : UInt256) (py : UInt256) (hash : UInt256) : Bool
  public constant DOMAIN_SEPARATOR : Bytes32 :=
    0x1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef
  constant EIP1271_MAGIC_VALID : Bytes4 := 0x1626ba7e
  constant EIP1271_MAGIC_INVALID : Bytes4 := 0xffffffff
  event Executed (indexed target : Address) (value : UInt256) (data : ByteArray)
  receive
  payable function execute (target : Address) (data : ByteArray) : ByteArray {
    let v : UInt256 ← msgValue
    let out : ByteArray ← callValue target v data execFailed
    emit Executed(target, v, data)
    return out
  }
  function isValidSignature (hash : Bytes32) (signature : ByteArray) : Bytes4 {
    if bytesLen(signature) != 64 {
      return EIP1271_MAGIC_INVALID
    } else {
      let hWord : UInt256 ← value toWord(hash)
      let sig : Sig ← decode signature badSig
      let ok : Bool ← libcall FROST verify(sig.px, sig.py, hWord) badSig
      let m : Bytes4 ← value (ok ? EIP1271_MAGIC_VALID : EIP1271_MAGIC_INVALID)
      return m
    }
  }

open HubCustodianTypes

/-! ## The emitted Solidity -/

-- A multi-arg `view` library function: three parameters, `public view`, each silenced so solc
-- gives zero unused-parameter warnings.
#guard (HubCustodianSol.sol.print.splitOn
  "function verify(uint256 px, uint256 py, uint256 hash) public view returns (bool)").length > 1
#guard (HubCustodianSol.sol.print.splitOn
  "        (px);\n        (py);\n        (hash);\n").length > 1

-- `bytes32 public constant`, zero-padded to 64 lowercase hex digits.
#guard (HubCustodianSol.sol.print.splitOn
  "bytes32 public constant DOMAIN_SEPARATOR = 0x1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef;").length > 1

-- `bytes4` constants stay `internal` (no `public` keyword given) and print `bytes4(0x…)`.
#guard (HubCustodianSol.sol.print.splitOn
  "bytes4 internal constant EIP1271_MAGIC_VALID = bytes4(0x1626ba7e);").length > 1
#guard (HubCustodianSol.sol.print.splitOn
  "bytes4 internal constant EIP1271_MAGIC_INVALID = bytes4(0xffffffff);").length > 1

-- The indexed event parameter.
#guard (HubCustodianSol.sol.print.splitOn
  "event Executed(address indexed target, uint256 value, bytes data);").length > 1

-- `receive() external payable {}`, right after the constructor, and `execute` is `external
-- payable`, using `callValue`.
#guard (HubCustodianSol.sol.print.splitOn "receive() external payable {}").length > 1
#guard (HubCustodianSol.sol.print.splitOn
  "function execute(address target, bytes memory data) external payable returns (bytes memory)").length > 1
#guard (HubCustodianSol.sol.print.splitOn ".call{value: v}(data);").length > 1

-- `isValidSignature` returns `bytes4`, reads `signature.length` (`bytesLen`), and branches with
-- an `if … else …` (the library-view `verify` call makes the whole function `view`).
#guard (HubCustodianSol.sol.print.splitOn
  "function isValidSignature(bytes32 hash, bytes memory signature) external view returns (bytes4)").length > 1
#guard (HubCustodianSol.sol.print.splitOn "signature.length").length > 1
#guard (HubCustodianSol.sol.print.splitOn "} else {").length > 1

/-! ## The Lean semantics -/

def target₀ : Address := Address.ofNat 0xBEEF
def amount₀ : UInt256 := 1000
def wrongAmount : UInt256 := 1001
def data₀ : ByteArray := ByteArray.mk #[0xca, 0xfe]
def px₀ : UInt256 := 42
def py₀ : UInt256 := 7
def hash₀ : Bytes32 := ⟨9⟩
def sig₀ : ByteArray := abiTuple [AbiType.part px₀, AbiType.part py₀]

/-- A world that answers every `FROST.verify` call `true`, and accepts a `callValue` whose
target and value match exactly (an `Address`/`UIntN` comparison reduces by `rfl`; the `data`
argument is echoed back unconditionally, as `SelectorCall.lean`'s `echoWorld` does for a plain
call — a `ByteArray` built by `abiTuple` does not compare by `==` under `rfl`, so a world used in
a `rfl` proof must not gate on one). -/
def hubWorldAccept : World :=
  { tokenAccepts := fun _ _ => false, call := fun _ _ => none,
    library := fun _ _ => some (AbiType.encode true),
    keccak := fun _ => default,
    callValue := fun target val data => if target == target₀ && val == amount₀ then some data else none }

/-- A world that answers every `FROST.verify` call `false`. -/
def hubWorldReject : World :=
  { tokenAccepts := fun _ _ => false, call := fun _ _ => none,
    library := fun _ _ => some (AbiType.encode false),
    keccak := fun _ => default, callValue := fun _ _ _ => none }

def im : HubCustodianSol.Immutables := {}

def envOf (w : World) (v : UInt256) : Env := { caller := default, value := v, self := default, ext := w }

-- `execute` forwards `msg.value` to `callValue` and returns the callee's own output, emitting
-- `Executed` with the target, the value and the data.
theorem execute_ok :
    (HubCustodianSol.execute im target₀ data₀ :
        Contract HubCustodianTypes.Storage HubCustodianTypes.Error ByteArray)
      (envOf hubWorldAccept amount₀) default
      = .ok data₀ default
          [⟨[], abiTuple [AbiType.part target₀, AbiType.part amount₀, AbiType.part data₀]⟩] := rfl

-- A `msg.value` the world does not expect makes `callValue` fail, and `execute` reverts.
theorem execute_reverts_on_wrong_value :
    (HubCustodianSol.execute im target₀ data₀ :
        Contract HubCustodianTypes.Storage HubCustodianTypes.Error ByteArray)
      (envOf hubWorldAccept wrongAmount) default
      = .revert HubCustodianTypes.Error.execFailed := rfl

def env₀ : Env := envOf hubWorldAccept 0

-- A signature of the wrong length is rejected without ever consulting the library.
theorem isValidSignature_wrong_length :
    (HubCustodianSol.isValidSignature im hash₀ (ByteArray.mk #[1, 2, 3]) :
        Contract HubCustodianTypes.Storage HubCustodianTypes.Error Bytes4) env₀ default
      = .ok (0xffffffff : Bytes4) default [] := rfl

/-- Whether a result is a success with exactly this return value (`WalkForms.lean`'s own
helper): the DSL's `isValidSignature` decodes `signature` via `ByteArray.extract`, which does not
reduce under plain `rfl`/`decide`'s kernel `whnf` (it needs `decide +kernel`, the kernel's
compiled `Nat`/`Array` evaluation). -/
def isOkValue {σ ε α : Type} [DecidableEq α] (r : Result σ ε α) (v : α) : Bool :=
  match r with
  | .ok a _ _ => decide (a = v)
  | .revert _ => false

theorem exists_ok_of_isOkValue {σ ε α : Type} [DecidableEq α] {r : Result σ ε α} {v : α}
    (h : isOkValue r v = true) : ∃ s logs, r = .ok v s logs := by
  cases r with
  | ok a s logs =>
    simp only [isOkValue, decide_eq_true_eq] at h
    subst h
    exact ⟨s, logs, rfl⟩
  | revert e => simp [isOkValue] at h

-- A signature the library accepts gives back the EIP-1271 magic value.
theorem isValidSignature_accepted :
    ∃ s logs, (HubCustodianSol.isValidSignature im hash₀ sig₀ :
        Contract HubCustodianTypes.Storage HubCustodianTypes.Error Bytes4) env₀ default
      = .ok (0x1626ba7e : Bytes4) s logs :=
  exists_ok_of_isOkValue (by decide +kernel)

-- A signature the library rejects gives back the EIP-1271 invalid magic value.
theorem isValidSignature_rejected :
    ∃ s logs, (HubCustodianSol.isValidSignature im hash₀ sig₀ :
        Contract HubCustodianTypes.Storage HubCustodianTypes.Error Bytes4)
      (envOf hubWorldReject 0) default
      = .ok (0xffffffff : Bytes4) s logs :=
  exists_ok_of_isOkValue (by decide +kernel)

end CharterTest.HubCustodianTest
