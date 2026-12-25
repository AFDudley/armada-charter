/-
  A test of `ctx CtxTy` on `machine` (Charter/Machine.lean) threaded through `implements … via`
  (Charter/Implements.lean): an owner-gated counter whose `increment` may only be called by the
  stored owner. The precondition `env.caller = s.owner` genuinely depends on the call's own `Env`
  (the caller identity), something no fixed `(state, args)`-only `pre` can express — exactly the
  gap `ctx Env` closes (armada-laconic `67d4732fac`, "ctx-aware machine/implements DSL"). Zero
  `sorry`, zero custom axioms.
-/
import Charter
open Charter

namespace CharterTest.MachineCtxTest

/-! ## The machine side: `ctx Env`, an owner-gated `increment` -/

structure CounterState where
  owner : Address
  count : Nat
  deriving DecidableEq

instance : Inhabited CounterState := ⟨⟨default, 0⟩⟩

def CounterInvariant (_s : CounterState) : Prop := True

/-- Only the owner may increment, and only when the ghost `Nat` count stays under the contract's
own `UInt256` bound (the precondition mirrors exactly when `CounterSol.increment`'s own
`addChecked` succeeds — a precondition over `(ctxv, s)`, not `s` alone, the one a `machine` with
no `ctx` cannot even state). -/
def IncPre (ctxv : Env) (s : CounterState) : Prop := ctxv.caller = s.owner ∧ s.count + 1 < 2 ^ 256

instance (ctxv : Env) (s : CounterState) : Decidable (IncPre ctxv s) :=
  inferInstanceAs (Decidable (ctxv.caller = s.owner ∧ s.count + 1 < 2 ^ 256))

def IncEffect (ctxv : Env) (s : CounterState) (_h : IncPre ctxv s) : CounterState :=
  { s with count := s.count + 1 }

def world₀ : World :=
  { tokenAccepts := fun _ _ => false, call := fun _ _ => none, library := fun _ _ => none,
    keccak := fun _ => default }

def env₀ : Env := { caller := default, value := default, self := default, ext := world₀ }

machine Counter
  ctx Env
  state CounterState
  invariant := CounterInvariant
  init := (⟨default, 0⟩ : CounterState) establishes trivial
  call increment
    pre IncPre
    effect IncEffect
    preserves trivial
    canHappen ⟨env₀, (⟨default, 0⟩ : CounterState), Charter.Machine.Reachable.init rfl,
      by unfold IncPre; decide⟩

/-! ## The generated declarations thread `Env` as `Counter.apply`'s own leading parameter -/

#check (Counter.apply : Env → CounterState → Counter.Call → Option CounterState)
#check (Counter.machine : Charter.Machine CounterState)
#check (Counter.invariant_reachable : ∀ s, Counter.Reachable s → Counter.Invariant s)

/-- A caller that is not the owner cannot increment. -/
example (ctxv : Env) (s : CounterState) (h : ctxv.caller ≠ s.owner) :
    Counter.apply ctxv s .increment = none := by
  rw [Counter.apply_increment_equation, dite_eq_right (fun hp => h hp.1 : ¬ IncPre ctxv s)]

/-- The owner can always increment (below the overflow bound), and the count grows by one. -/
example (ctxv : Env) (s : CounterState) (h1 : ctxv.caller = s.owner)
    (h2 : s.count + 1 < 2 ^ 256) :
    Counter.apply ctxv s .increment = some { s with count := s.count + 1 } := by
  have hp : IncPre ctxv s := ⟨h1, h2⟩
  rw [Counter.apply_increment_equation, dite_eq_left hp, IncEffect]

/-! ## The contract side: `increment`, gated by `require (caller == owner)` -/

structure CounterStorage where
  owner : Address
  count : UInt256

instance : Inhabited CounterStorage := ⟨⟨default, default⟩⟩

inductive CounterError where
  | notOwner | overflow
  deriving DecidableEq

contract CounterSol storage CounterStorage errors CounterError
  function increment {
    let c : Address ← caller
    let o : Address ← read owner
    require (c == o) notOwner
    let n : UInt256 ← read count
    let n1 : UInt256 ← addChecked n 1 overflow
    write count n1
  }

/-! ## The Lean semantics of `increment`, in the dependent-`if` form -/

/-- `(1 : UInt256)`'s own underlying `Nat` is just `1` (`OfNat`'s `m % 2 ^ n` reduces by `rfl`
for `m < 2 ^ n`): the bridge `simp` needs between `addChecked`'s literal `1` argument and the
plain `Nat` arithmetic `CounterSol_increment_eq` states. -/
theorem uintOne_val : (1 : UInt256).val.val = 1 := rfl

theorem CounterSol_increment_eq (imm : CounterSol.Immutables) (env : Env) (s : CounterStorage) :
    CounterSol.increment imm env s =
      if env.caller = s.owner then
        if h2 : s.count.val.val + 1 < 2 ^ 256 then
          Result.ok () { s with count := ⟨⟨s.count.val.val + 1, h2⟩⟩ } []
        else
          Result.revert CounterError.overflow
      else
        Result.revert CounterError.notOwner := by
  by_cases h1 : env.caller = s.owner
  · by_cases h2 : s.count.val.val + 1 < 2 ^ 256
    · simp [CounterSol.increment, Contract.caller, Contract.getField, Contract.require,
        Contract.addChecked, Contract.setField, bind, h1, h2, uintOne_val]
    · simp [CounterSol.increment, Contract.caller, Contract.getField, Contract.require,
        Contract.addChecked, bind, h1, h2, uintOne_val]
  · simp [CounterSol.increment, Contract.caller, Contract.getField, Contract.require, bind, h1]

/-! ## The gluing relation and the binding: the exact point where `implements` must call
`Counter.apply env ms (…)` rather than `Counter.apply ms (…)`, since `Counter` declares `ctx
Env` -/

def CounterGlue (cs : CounterStorage) (ms : CounterState) : Prop :=
  cs.owner = ms.owner ∧ cs.count.val.val = ms.count

implements CounterSol Counter via CounterGlue

theorem counterCertificate : CounterSol_Counter_Refinement where
  increment := by
    intro imm env s ms hg
    rw [CounterSol_increment_eq]
    obtain ⟨hgo, hgc⟩ := hg
    by_cases h1 : env.caller = s.owner
    · rw [ite_eq_left h1]
      by_cases h2 : s.count.val.val + 1 < 2 ^ 256
      · have hpre : IncPre env ms := ⟨hgo ▸ h1, hgc ▸ h2⟩
        rw [dite_eq_left h2]
        refine ⟨fun a s' logs heq => ?_, fun e heq => by injection heq⟩
        injection heq with ha hs hl
        refine ⟨IncEffect env ms hpre, ?_, ?_⟩
        · rw [Counter.apply_increment_equation, dite_eq_left hpre]
        · subst hs
          refine ⟨hgo, ?_⟩
          show (⟨⟨s.count.val.val + 1, h2⟩⟩ : UInt256).val.val = ms.count + 1
          rw [← hgc]
      · have hnpre : ¬ IncPre env ms := fun ⟨_, hb⟩ => h2 (by omega)
        rw [dite_eq_right h2]
        refine ⟨fun a s' logs heq => by injection heq, fun e heq => ?_⟩
        rw [Counter.apply_increment_equation, dite_eq_right hnpre]
    · have hnpre : ¬ IncPre env ms := fun hp => h1 (hgo ▸ hp.1)
      rw [ite_eq_right h1]
      refine ⟨fun a s' logs heq => by injection heq, fun e heq => ?_⟩
      rw [Counter.apply_increment_equation, dite_eq_right hnpre]

#print axioms counterCertificate

end CharterTest.MachineCtxTest
