/-
  A test of `bytes32ToAddress` (Charter/Contract.lean's pure conversion, Charter/Command.lean's
  `bytes32ToAddress(...)` expression form): Solidity's own `address(uint160(uint256(b)))`,
  lossless and explicit, so a contract can turn a packed commitment field such as an `npk` into
  a recipient address inline, without an external helper.
-/
import Charter

open Charter

namespace CharterTest.Bytes32AddressTest

namespace Bytes32AddressTypes

structure Storage where
  dummy : UInt256

inductive Error where
  | bad

instance : Inhabited Storage := ⟨⟨default⟩⟩

end Bytes32AddressTypes

open Bytes32AddressTypes in
contract B32AddrSol storage Storage errors Error
  function toAddr (npk : Bytes32) : Address {
    let a : Address ← value bytes32ToAddress(npk)
    return a
  }

open Bytes32AddressTypes

def im : B32AddrSol.Immutables := {}

def env₀ : Env :=
  { caller := default, value := default, self := default,
    ext := { tokenAccepts := fun _ _ => false, call := fun _ _ => none,
             library := fun _ _ => none, keccak := fun _ => default } }

/-! ## The emitted Solidity -/

#guard (B32AddrSol.sol.print.splitOn "address(uint160(uint256(npk)))").length > 1

/-! ## The Lean semantics: `address(uint160(uint256(b)))`, i.e. `b mod 2^160` -/

-- The pure conversion, direct: the same number, modulo `2^160` (`bytes32ToAddress_val`,
-- Charter/Contract.lean's general lemma, applied concretely by computation).
theorem bytes32ToAddress_truncates :
    (bytes32ToAddress (⟨2 ^ 160 + 7⟩ : Bytes32)).val.val = 7 := by
  rw [bytes32ToAddress_val]; decide

-- A `Bytes32` already below `2^160` round-trips unchanged.
theorem bytes32ToAddress_small :
    (bytes32ToAddress (⟨5⟩ : Bytes32)).val.val = 5 := by
  rw [bytes32ToAddress_val]; decide

-- Through the DSL: the generated function gives exactly `bytes32ToAddress npk`.
theorem toAddr_eq (npk : Bytes32) :
    (B32AddrSol.toAddr im npk : Contract Bytes32AddressTypes.Storage Bytes32AddressTypes.Error Address)
      env₀ default = .ok (bytes32ToAddress npk) default [] := rfl

-- Concretely: a packed `npk` with high bits set still recovers the low-160-bit address.
theorem toAddr_truncates :
    (B32AddrSol.toAddr im (⟨2 ^ 160 + 7⟩ : Bytes32) :
        Contract Bytes32AddressTypes.Storage Bytes32AddressTypes.Error Address)
      env₀ default = .ok (Address.ofNat 7) default [] := rfl

end CharterTest.Bytes32AddressTest
