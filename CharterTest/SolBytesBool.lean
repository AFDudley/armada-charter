/-
  A test of the domain types `SolBytes`/`SolBool` (Charter/Contract.lean: the types, their
  coercions and their `AbiType`) and of their Solidity types (Charter/Command.lean's `solType`):
  one contract written twice with the same DSL text, once over the host types `ByteArray`/`Bool`
  and once over `SolBytes`/`SolBool`, emits the same Solidity text, byte for byte (storage,
  mapping, event, parameter, local and return types; without `solType`'s two arms `SolBool`
  would emit as an enum and `SolBytes` as a struct). The domain contract also runs: the DSL's
  conditions, `bytesLen`, `decode`, `value` and `tryStaticcallSelector` take the domain types.
-/
import Charter

open Charter

namespace CharterTest.SolBytesBoolTest

/-- The call context: no external call succeeds. -/
def env₀ : Env :=
  { caller := default, value := default, self := default,
    ext := { tokenAccepts := fun _ _ => false, call := fun _ _ => none,
             library := fun _ _ => none, keccak := fun _ => default } }

def okValue {σ ε α : Type} : Result σ ε α → Option α
  | .ok a _ _ => some a
  | .revert _ => none

def revertError {σ ε α : Type} : Result σ ε α → Option ε
  | .ok .. => none
  | .revert e => some e

namespace Plain

structure Storage where
  flags : Mapping Address Bool
  blob : ByteArray

instance : Inhabited Storage := ⟨⟨default, default⟩⟩

inductive Error where
  | denied | badData
  deriving DecidableEq

contract C storage Storage errors Error
  event Stored (who : Address) (data : ByteArray) (on : Bool)
  function store (who : Address) (data : ByteArray) (on : Bool) : Bool {
    require on denied
    writeAt flags [who] := on
    write blob data
    let n : UInt256 ← value bytesLen(data)
    let big : Bool ← value (n > 32)
    let pick : UInt256 ← value (big ? 1 : 2)
    touch pick
    let inner : ByteArray ← decode data badData
    let (ok : Bool, out : ByteArray) ← tryStaticcallSelector who selector(0x12345678) (inner)
    touch out
    if ok { revert denied }
    emit Stored(who, inner, on)
    let wasSet : Bool ← readAt flags [who]
    if !wasSet { revert denied }
    return wasSet
  }

end Plain

namespace Dom

structure Storage where
  flags : Mapping Address SolBool
  blob : SolBytes

instance : Inhabited Storage := ⟨⟨default, default⟩⟩

inductive Error where
  | denied | badData
  deriving DecidableEq

contract C storage Storage errors Error
  event Stored (who : Address) (data : SolBytes) (on : SolBool)
  function store (who : Address) (data : SolBytes) (on : SolBool) : SolBool {
    require on denied
    writeAt flags [who] := on
    write blob data
    let n : UInt256 ← value bytesLen(data)
    let big : SolBool ← value (n > 32)
    let pick : UInt256 ← value (big ? 1 : 2)
    touch pick
    let inner : SolBytes ← decode data badData
    let (ok : SolBool, out : SolBytes) ← tryStaticcallSelector who selector(0x12345678) (inner)
    touch out
    if ok { revert denied }
    emit Stored(who, inner, on)
    let wasSet : SolBool ← readAt flags [who]
    if !wasSet { revert denied }
    return wasSet
  }

end Dom

-- The domain types emit exactly the Solidity the host types do.
#guard Plain.C.sol.print == Dom.C.sol.print
#guard (Dom.C.sol.print.splitOn "mapping(address => bool)").length > 1

-- Their ABI encodings are exactly the host types'.
def raw : ByteArray := ⟨#[0xde, 0xad, 0xbe, 0xef]⟩
#guard AbiType.encode (SolBytes.ofBytes raw) == AbiType.encode raw
#guard AbiType.decode (AbiType.encode raw) == some (SolBytes.ofBytes raw)
#guard AbiType.encode SolBool.true == AbiType.encode true
#guard AbiType.encode SolBool.false == AbiType.encode false
#guard AbiType.decode (AbiType.encode true) == some SolBool.true
#guard AbiType.decode (AbiType.encode false) == some SolBool.false
#guard AbiType.decode (α := SolBool) (wordBytes 2) == none
#guard AbiType.solidityName SolBytes == "bytes" && AbiType.dynamic SolBytes
#guard AbiType.solidityName SolBool == "bool" && !AbiType.dynamic SolBool
#guard (default : SolBool) == .false && (default : SolBytes).size == 0

def im : Dom.C.Immutables := {}

-- `store` of the ABI encoding of `raw`: `on` passes `require`, the flag is written and read back.
#guard okValue (Dom.C.store im default (AbiType.encode raw) .true env₀ default) == some .true
-- `on = false` fails the `require`.
#guard revertError (Dom.C.store im default (AbiType.encode raw) .false env₀ default)
  == some Dom.Error.denied
-- Bytes that are not an ABI `bytes` encoding fail the `decode`.
#guard revertError (Dom.C.store im default (SolBytes.ofBytes raw) .true env₀ default)
  == some Dom.Error.badData

end CharterTest.SolBytesBoolTest
