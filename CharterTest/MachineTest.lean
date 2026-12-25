/-
  A test of the `machine` command (`Charter/Machine.lean`): a realistic mini custodian/vault
  machine, mirroring `armada-lean`'s own `ArmadaLean.HubCustodian` shape (deposit, a guarded
  withdraw, and the custody-conservation invariant `balance = totalDeposited - totalWithdrawn`) —
  with no pool-specific or Nitro-specific name anywhere, since `machine` itself states no such
  fact. Zero `sorry`, zero custom axioms: every `preserves` and `canHappen` obligation the command
  generates is discharged inline, by the `machine` declaration itself.
-/
import Charter
open Charter

namespace CharterTest.MachineTest

/-! ## The vault's state, invariant, and its two calls in PE3 form -/

/-- The vault's state: the custody balance, and the running deposit/withdrawal totals
`VaultInvariant` ties it to (`ArmadaLean.HubCustodian.State`'s own shape). -/
structure VaultState where
  balance : Nat
  totalDeposited : Nat
  totalWithdrawn : Nat
  deriving DecidableEq

instance : Inhabited VaultState := ⟨⟨0, 0, 0⟩⟩

/-- Custody conservation: the running withdrawal total never exceeds the running deposit total,
and the balance is their exact difference (`ArmadaLean.HubCustodian.custody_invariant`'s own
statement, as the invariant a `machine` requires before any call rather than a theorem proved
about one after the fact). -/
def VaultInvariant (s : VaultState) : Prop :=
  s.totalWithdrawn ≤ s.totalDeposited ∧ s.balance = s.totalDeposited - s.totalWithdrawn

/-- The genesis vault: empty custody, empty totals. -/
def VaultGenesis : VaultState := { balance := 0, totalDeposited := 0, totalWithdrawn := 0 }

/-- `deposit`: anyone may fund the vault (`ArmadaLean.HubCustodian.State.deposit`'s own
precondition: none). -/
def DepositPre (_s : VaultState) (_amount : UInt256) : Prop := True

instance (s : VaultState) (amount : UInt256) : Decidable (DepositPre s amount) :=
  inferInstanceAs (Decidable True)

/-- The balance and the running deposit total both grow by `amount`. -/
def DepositEffect (s : VaultState) (amount : UInt256) (_h : DepositPre s amount) : VaultState :=
  { s with
    balance := s.balance + amount.val.val, totalDeposited := s.totalDeposited + amount.val.val }

/-- `withdraw`: the amount must be at most the current balance (`Step.withdraw`'s own `hbal`). -/
def WithdrawPre (s : VaultState) (amount : UInt256) : Prop := amount.val.val ≤ s.balance

instance (s : VaultState) (amount : UInt256) : Decidable (WithdrawPre s amount) :=
  inferInstanceAs (Decidable (amount.val.val ≤ s.balance))

/-- The balance and the running withdrawal total both move by `amount`; `WithdrawPre` is the
only place `amount ≤ s.balance` is checked, so the subtraction here never wraps on a legal
call. -/
def WithdrawEffect (s : VaultState) (amount : UInt256) (_h : WithdrawPre s amount) : VaultState :=
  { s with
    balance := s.balance - amount.val.val, totalWithdrawn := s.totalWithdrawn + amount.val.val }

machine Vault
  state VaultState
  invariant := VaultInvariant
  init := VaultGenesis establishes ⟨Nat.le_refl 0, rfl⟩
  call deposit (amount : UInt256)
    pre DepositPre
    effect DepositEffect
    preserves (by unfold Vault.Invariant VaultInvariant at hs; simp only [Vault.Invariant, VaultInvariant, DepositEffect]; omega)
    canHappen ⟨VaultGenesis, (0 : UInt256), Charter.Machine.Reachable.init rfl, True.intro⟩
  call withdraw (amount : UInt256)
    pre WithdrawPre
    effect WithdrawEffect
    preserves (by unfold Vault.Invariant VaultInvariant at hs; unfold WithdrawPre at h; simp only [Vault.Invariant, VaultInvariant, WithdrawEffect]; omega)
    canHappen ⟨VaultGenesis, (0 : UInt256), Charter.Machine.Reachable.init rfl, by unfold WithdrawPre; decide⟩

/-! ## The generated declarations build and type-check with their stated types -/

#check (Vault.Call : Type)
#check (Vault.apply : VaultState → Vault.Call → Option VaultState)
#check (Vault.machine : Charter.Machine VaultState)
#check (Vault.Reachable : VaultState → Prop)
#check (Vault.init_establishes : Vault.Invariant Vault.init)
#check (Vault.invariant_reachable : ∀ s, Vault.Reachable s → Vault.Invariant s)

-- `Vault.apply` is computable: it runs, with no classical choice in the dispatch.
#guard (Vault.apply VaultGenesis (.deposit 5)).map (·.balance) == some 5
#guard (Vault.apply VaultGenesis (.withdraw 1)).isNone

/-- A withdraw of more than the balance fails. -/
example (s : VaultState) (amount : UInt256) (h : s.balance < amount.val.val) :
    Vault.apply s (.withdraw amount) = none := by
  rw [Vault.apply_withdraw_equation, dite_eq_right (by unfold WithdrawPre; omega : ¬ WithdrawPre s amount)]

/-! ## Negative test: a `call` declared before `invariant` fails elaboration (armada-laconic
`labbook/2026-11-20-temper-and-the-dsl.md` §3, stratum 2: "the invariant before any transition").
-/

/-- error: machine Bad: a `call` is declared before `invariant`; the invariant must be declared before any call -/
#guard_msgs in
machine Bad
  state VaultState
  call deposit (amount : UInt256)
    pre DepositPre
    effect DepositEffect
    preserves trivial
    canHappen trivial

end CharterTest.MachineTest
