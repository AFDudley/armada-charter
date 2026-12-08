/-
  A test of inline outgoing ERC-20 transfer (Charter/Contract.lean's `Contract.tokenTransfer`,
  Charter/Command.lean's `tokenTransfer` statement form): a contract pays a token out of its own
  custody with `IERC20(token).transfer(to, amount)`, strict-bool-checked and reverting on
  failure, as `transferFrom` already does for an incoming transfer — no external
  `PayoutHelper`-style workaround.
-/
import Charter

open Charter

namespace CharterTest.TokenTransferTest

namespace TokenTransferTypes

structure Storage where
  dummy : UInt256

inductive Error where
  | rejected
  deriving DecidableEq

instance : Inhabited Storage := ⟨⟨default⟩⟩

end TokenTransferTypes

open TokenTransferTypes in
contract PayOutSol storage Storage errors Error
  function payOut (token : Address) (to : Address) (amount : UInt256) {
    tokenTransfer token to amount rejected
  }

open TokenTransferTypes

def im : PayOutSol.Immutables := {}

/-! ## The emitted Solidity -/

-- The exact outgoing-transfer form, strict-bool-checked with a revert on failure, matching
-- `tokenCall`'s own style for `transferFrom`.
#guard (PayOutSol.sol.print.splitOn "if (!IERC20(token).transfer(to, amount)) revert rejected();").length > 1

-- The minimal IERC20 interface gains `transfer`, alongside the existing `transferFrom`.
#guard (PayOutSol.sol.print.splitOn
  "function transfer(address to, uint256 amount) external returns (bool);").length > 1
#guard (PayOutSol.sol.print.splitOn
  "function transferFrom(address from, address to, uint256 amount) external returns (bool);").length > 1

/-! ## The Lean semantics -/

def token₀ : Address := Address.ofNat 0xD00D
def to₀ : Address := Address.ofNat 0xFEED
def amount₀ : UInt256 := 42

def acceptWorld : World :=
  { tokenAccepts := fun _ _ => true, call := fun _ _ => none,
    library := fun _ _ => none, keccak := fun _ => default }

def rejectWorld : World :=
  { tokenAccepts := fun _ _ => false, call := fun _ _ => none,
    library := fun _ _ => none, keccak := fun _ => default }

def envAccept : Env := { caller := default, value := default, self := default, ext := acceptWorld }
def envReject : Env := { caller := default, value := default, self := default, ext := rejectWorld }

theorem payOut_ok :
    (PayOutSol.payOut im token₀ to₀ amount₀ :
        Contract TokenTransferTypes.Storage TokenTransferTypes.Error Unit) envAccept default
      = .ok () default [] := rfl

theorem payOut_reverts_when_rejected :
    (PayOutSol.payOut im token₀ to₀ amount₀ :
        Contract TokenTransferTypes.Storage TokenTransferTypes.Error Unit) envReject default
      = .revert TokenTransferTypes.Error.rejected := rfl

-- `tokenTransfer` calls through `TokenCall.transfer`, the same `World.tokenAccepts` hook a
-- `transferFrom` call already uses, so a world that accepts only `transferFrom` still rejects
-- an outgoing `transfer` it was not told to accept.
theorem payOut_checks_transfer_not_transferFrom :
    (PayOutSol.payOut im token₀ to₀ amount₀ :
        Contract TokenTransferTypes.Storage TokenTransferTypes.Error Unit)
      { caller := default, value := default, self := default,
        ext := { tokenAccepts := fun _ c => match c with
                   | .transferFrom .. => true
                   | .transfer .. => false,
                 call := fun _ _ => none, library := fun _ _ => none, keccak := fun _ => default } }
      default
      = .revert TokenTransferTypes.Error.rejected := rfl

end CharterTest.TokenTransferTest
