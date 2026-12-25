/-
  A test of the `implements … via` command (`Charter/Implements.lean`): a small vault `contract`
  bound to a small vault `machine` through a gluing relation, with a fully discharged refinement
  certificate (zero `sorry`, zero custom axioms) — and a negative test proving that a contract
  entrypoint the machine does not account for fails elaboration, so a stripped contract subset
  cannot `implements` a machine by construction (armada-laconic
  `labbook/2026-12-09-charter-full-dsl-and-nitro-scope.md` Ruling 1).
-/
import Charter
open Charter

namespace CharterTest.ImplementsTest

/-! ## The machine side: a one-call vault, `deposit` -/

structure DVaultState where
  balance : Nat
  deriving DecidableEq

instance : Inhabited DVaultState := ⟨⟨0⟩⟩

def DVaultInvariant (_s : DVaultState) : Prop := True

/-- The precondition mirrors exactly when the contract's own checked addition succeeds
(`DVaultSol.deposit`'s `addChecked`), stated over the ghost balance the glue below ties to the
contract's own `UInt256` field: a `machine`'s precondition is never weaker than what makes the
bound contract actually succeed (armada-laconic `labbook/2026-12-09-charter-full-dsl-and-nitro-
scope.md` Ruling 1, the defect `implements … via` closes). -/
def DepositPre (s : DVaultState) (amount : UInt256) : Prop := s.balance + amount.val.val < 2 ^ 256

instance (s : DVaultState) (amount : UInt256) : Decidable (DepositPre s amount) :=
  inferInstanceAs (Decidable (s.balance + amount.val.val < 2 ^ 256))

def DepositEffect (s : DVaultState) (amount : UInt256) (_h : DepositPre s amount) : DVaultState :=
  { balance := s.balance + amount.val.val }

machine DVault
  state DVaultState
  invariant := DVaultInvariant
  init := (⟨0⟩ : DVaultState) establishes trivial
  call deposit (amount : UInt256)
    pre DepositPre
    effect DepositEffect
    preserves trivial
    canHappen ⟨⟨0⟩, (0 : UInt256), Charter.Machine.Reachable.init rfl, by unfold DepositPre; decide⟩

/-! ## The contract side: one external function, `deposit` -/

structure DVaultStorage where
  balance : UInt256

instance : Inhabited DVaultStorage := ⟨⟨default⟩⟩

inductive DVaultError where
  | overflow
  deriving DecidableEq

contract DVaultSol storage DVaultStorage errors DVaultError
  function deposit (amount : UInt256) {
    let b : UInt256 ← read balance
    let b1 : UInt256 ← addChecked b amount overflow
    write balance b1
  }

/-! ## The gluing relation and the binding -/

/-- The contract's `UInt256` balance and the machine's ghost `Nat` balance hold the same number. -/
def DVaultGlue (cs : DVaultStorage) (ms : DVaultState) : Prop := cs.balance.val.val = ms.balance

implements DVaultSol DVault via DVaultGlue

/-! ## The Lean semantics of `deposit`, in the dependent-`if` form -/

theorem DVaultSol_deposit_eq (imm : DVaultSol.Immutables) (amount : UInt256) (env : Env)
    (s : DVaultStorage) :
    DVaultSol.deposit imm amount env s =
      if h : s.balance.val.val + amount.val.val < 2 ^ 256 then
        Result.ok () { balance := ⟨⟨s.balance.val.val + amount.val.val, h⟩⟩ } []
      else
        Result.revert DVaultError.overflow := by
  by_cases h : s.balance.val.val + amount.val.val < 2 ^ 256
  · simp only [DVaultSol.deposit, Contract.getField, Contract.addChecked, Contract.setField, bind,
      dite_eq_left h, List.append_nil]
  · simp only [DVaultSol.deposit, Contract.getField, Contract.addChecked, bind, dite_eq_right h]

/-! ## The refinement certificate: every call `DVaultSol_DVault_Refinement` requires is proved
here, so Lean's own structure-literal elaboration is the check that no call was left out. -/

theorem dvaultCertificate : DVaultSol_DVault_Refinement where
  deposit := by
    intro imm env cs ms hg amount
    rw [DVaultSol_deposit_eq]
    by_cases hc : cs.balance.val.val + amount.val.val < 2 ^ 256
    · have hpre : DepositPre ms amount := by unfold DepositPre; rw [← hg]; exact hc
      rw [dite_eq_left hc]
      refine ⟨fun a s' logs heq => ?_, fun e heq => by injection heq⟩
      injection heq with ha hs hl
      refine ⟨DepositEffect ms amount hpre, ?_, ?_⟩
      · rw [DVault.apply_deposit_equation, dite_eq_left hpre]
      · subst hs
        show (⟨⟨cs.balance.val.val + amount.val.val, hc⟩⟩ : UInt256).val.val
          = ms.balance + amount.val.val
        rw [← hg]
    · have hnpre : ¬ DepositPre ms amount := by unfold DepositPre; rw [← hg]; exact hc
      rw [dite_eq_right hc]
      refine ⟨fun a s' logs heq => by injection heq, fun e heq => ?_⟩
      rw [DVault.apply_deposit_equation, dite_eq_right hnpre]

/-! ## Negative test: an external function the machine does not account for fails elaboration
(armada-laconic `labbook/2026-12-09-charter-full-dsl-and-nitro-scope.md` Ruling 1: a stripped
contract subset is impossible by construction). `StrippedSol` declares two external functions;
`StrippedMachine` declares a call for only one of them. -/

structure StrippedState where
  balance : Nat
  deriving DecidableEq

instance : Inhabited StrippedState := ⟨⟨0⟩⟩

def StrippedInvariant (_s : StrippedState) : Prop := True

def StrippedDepositPre (_s : StrippedState) (_amount : UInt256) : Prop := True

instance (s : StrippedState) (amount : UInt256) : Decidable (StrippedDepositPre s amount) :=
  inferInstanceAs (Decidable True)

def StrippedDepositEffect (s : StrippedState) (amount : UInt256)
    (_h : StrippedDepositPre s amount) : StrippedState := { balance := s.balance + amount.val.val }

machine StrippedMachine
  state StrippedState
  invariant := StrippedInvariant
  init := (⟨0⟩ : StrippedState) establishes trivial
  call deposit (amount : UInt256)
    pre StrippedDepositPre
    effect StrippedDepositEffect
    preserves trivial
    canHappen ⟨⟨0⟩, (0 : UInt256), Charter.Machine.Reachable.init rfl, trivial⟩

structure StrippedStorage where
  balance : UInt256

instance : Inhabited StrippedStorage := ⟨⟨default⟩⟩

inductive StrippedError where
  | overflow
  deriving DecidableEq

contract StrippedSol storage StrippedStorage errors StrippedError
  function deposit (amount : UInt256) {
    let b : UInt256 ← read balance
    let b1 : UInt256 ← addChecked b amount overflow
    write balance b1
  }
  function withdraw (amount : UInt256) {
    let b : UInt256 ← read balance
    let b1 : UInt256 ← subChecked b amount overflow
    write balance b1
  }

def StrippedGlue (cs : StrippedStorage) (ms : StrippedState) : Prop := cs.balance.val.val = ms.balance

/-- error: implements CharterTest.ImplementsTest.StrippedSol CharterTest.ImplementsTest.StrippedMachine: the external function `withdraw` of CharterTest.ImplementsTest.StrippedSol has no matching call `withdraw` in the machine CharterTest.ImplementsTest.StrippedMachine; every external entrypoint of a contract that `implements` a machine must be accounted for by one of its calls -/
#guard_msgs in
implements StrippedSol StrippedMachine via StrippedGlue

end CharterTest.ImplementsTest
