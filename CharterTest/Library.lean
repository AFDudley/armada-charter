/-
  A test that two `library` declarations of the same name merge into one Solidity `library`
  block (Charter/Command.lean's `elabContract`, Charter/Sol.lean's `LibraryDecl`/`LibraryFn`):
  declaring `FROST.verifySignature` and `FROST.isValidPublicKey` separately (armada-sol
  `HubCustodianContract.lean`'s own `FROST` stub, module comment) emits one `library FROST { ...
  }`, not two conflicting ones of the same name.
-/
import Charter

open Charter

namespace CharterTest.LibraryTest

namespace LibraryTestTypes

structure Storage where
  dummy : UInt256

inductive Error where
  | bad

instance : Inhabited Storage := ⟨⟨default⟩⟩

end LibraryTestTypes

open LibraryTestTypes in
contract FrostSol storage Storage errors Error
  library FROST verifySignature (input : FixedArray 2 UInt256) : Bool
  library FROST isValidPublicKey (input : FixedArray 2 UInt256) : Bool
  function checkKey (x : UInt256) (y : UInt256) : Bool {
    let ok : Bool ← libcall FROST isValidPublicKey(array(x, y)) bad
    return ok
  }
  function checkSig (x : UInt256) (y : UInt256) : Bool {
    let ok : Bool ← libcall FROST verifySignature(array(x, y)) bad
    return ok
  }

-- Exactly one `library FROST { … }` block: one occurrence of the opening, not two.
#guard (FrostSol.sol.print.splitOn "library FROST ").length == 2

-- Both functions are declared, inside that one block.
#guard (FrostSol.sol.print.splitOn "function verifySignature").length == 2
#guard (FrostSol.sol.print.splitOn "function isValidPublicKey").length == 2

end CharterTest.LibraryTest
