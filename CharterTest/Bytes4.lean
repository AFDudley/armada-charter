/-
  A test of `Bytes4` (Charter/Contract.lean: the structure, its `OfNat` literal and its
  `AbiType`) and of `SolType.bytes4`/its printing (Charter/Sol.lean, Charter/Command.lean): a
  function whose return type is `Bytes4` emits Solidity `returns (bytes4)`, matching
  `IERC1271.isValidSignature`'s own return type (armada-sol `HubCustodianContract.lean`'s own
  gap, closed here).
-/
import Charter

open Charter

namespace CharterTest.Bytes4Test

namespace Bytes4TestTypes

structure Storage where
  dummy : UInt256

inductive Error where
  | bad

instance : Inhabited Storage := ⟨⟨default⟩⟩

end Bytes4TestTypes

open Bytes4TestTypes in
contract Bytes4Sol storage Storage errors Error
  constant EIP1271_MAGIC_VALID : Bytes4 := 0x1626ba7e
  constant EIP1271_MAGIC_INVALID : Bytes4 := 0xffffffff
  function magic (ok : Bool) : Bytes4 {
    let m : Bytes4 ← value (ok ? EIP1271_MAGIC_VALID : EIP1271_MAGIC_INVALID)
    return m
  }

open Bytes4TestTypes

/-- The call context: the test needs no particular caller, value or external behaviour. -/
def env₀ : Env :=
  { caller := default, value := default, self := default,
    ext := { tokenAccepts := fun _ _ => false, call := fun _ _ => none,
             library := fun _ _ => none, keccak := fun _ => default } }

def im : Bytes4Sol.Immutables := {}

def hexByte (x : UInt8) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d[x.toNat / 16]!, d[x.toNat % 16]!]

def hex (b : ByteArray) : String := "0x" ++ String.join (b.toList.map hexByte)

-- The ABI head of a `bytes4` is its 4 bytes, left-aligned and zero-padded on the right (the
-- Solidity ABI specification), unlike a `uint32`'s right-aligned word.
#guard hex (AbiType.encode (0x1626ba7e : Bytes4)) ==
  "0x1626ba7e00000000000000000000000000000000000000000000000000000000"

#guard AbiType.decode (AbiType.encode (0x1626ba7e : Bytes4)) == some (0x1626ba7e : Bytes4)

#guard Charter.Sol.SolType.bytes4.print == "bytes4"

-- `magic`'s declared return type is `bytes4`, the same type `IERC1271.isValidSignature` returns.
#guard (Bytes4Sol.sol.print.splitOn "returns (bytes4)").length > 1

theorem magic_valid :
    (Bytes4Sol.magic im true : Contract Storage Error Bytes4) env₀ default
      = .ok (0x1626ba7e : Bytes4) default [] := rfl

theorem magic_invalid :
    (Bytes4Sol.magic im false : Contract Storage Error Bytes4) env₀ default
      = .ok (0xffffffff : Bytes4) default [] := rfl

end CharterTest.Bytes4Test
