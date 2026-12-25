/-
  A test of `ctx (Charter.Env × C.Immutables)` on `machine` (Charter/Machine.lean), threaded
  through `implements … via` (Charter/Implements.lean): an immutable-gated counter whose
  `increment` may only be called by the address fixed at deployment as its own immutable, not a
  mutable storage field. The precondition `ctxv.1.caller = ctxv.2.owner` genuinely depends on both
  the call's own `Env` (the caller identity) AND the deployment's own fixed `Immutables` (the
  owner address no `Env`-only `pre`/`effect` could pin to one concrete value) — exactly the gap
  `ctx (Env × Immutables)` closes. Zero `sorry`, zero custom axioms.
-/
import Charter
open Charter

namespace CharterTest.MachineEnvImmTest

/-! ## The contract side: `increment`, gated by `require (caller == owner)` against the
immutable, not a storage field -/

structure ImmCounterStorage where
  count : UInt256

instance : Inhabited ImmCounterStorage := ⟨⟨default⟩⟩

inductive ImmCounterError where
  | notOwner | overflow
  deriving DecidableEq

contract ImmCounterSol storage ImmCounterStorage errors ImmCounterError
  immutable owner : Address
  function increment {
    let c : Address ← caller
    require (c == owner) notOwner
    let n : UInt256 ← read count
    let n1 : UInt256 ← addChecked n 1 overflow
    write count n1
  }

/-! ## The machine side: `ctx (Env × ImmCounterSol.Immutables)`, an immutable-owner-gated
`increment` -/

structure ImmCounterState where
  count : Nat
  deriving DecidableEq

instance : Inhabited ImmCounterState := ⟨⟨0⟩⟩

def ImmCounterInvariant (_s : ImmCounterState) : Prop := True

/-- Only the fixed immutable owner may increment, and only when the ghost `Nat` count stays
under the contract's own `UInt256` bound. The precondition is over `(ctxv, s)` where `ctxv` pairs
the call's own `Env` with the deployment's own `Immutables` — a precondition over `s` alone, or
even over `(Env, s)` alone, cannot state this: the owner lives in `Immutables`, fixed once at
deployment, not threaded through any call's arguments or mutable state. -/
def ImmIncPre (ctxv : Env × ImmCounterSol.Immutables) (s : ImmCounterState) : Prop :=
  ctxv.1.caller = ctxv.2.owner ∧ s.count + 1 < 2 ^ 256

instance (ctxv : Env × ImmCounterSol.Immutables) (s : ImmCounterState) :
    Decidable (ImmIncPre ctxv s) :=
  inferInstanceAs (Decidable (ctxv.1.caller = ctxv.2.owner ∧ s.count + 1 < 2 ^ 256))

def ImmIncEffect (ctxv : Env × ImmCounterSol.Immutables) (s : ImmCounterState)
    (_h : ImmIncPre ctxv s) : ImmCounterState :=
  { s with count := s.count + 1 }

def world₀ : World :=
  { tokenAccepts := fun _ _ => false, call := fun _ _ => none, library := fun _ _ => none,
    keccak := fun _ => default }

def env₀ : Env := { caller := default, value := default, self := default, ext := world₀ }

def imm₀ : ImmCounterSol.Immutables := ⟨default⟩

machine ImmCounter
  ctx (Env × ImmCounterSol.Immutables)
  state ImmCounterState
  invariant := ImmCounterInvariant
  init := (⟨0⟩ : ImmCounterState) establishes trivial
  call increment
    pre ImmIncPre
    effect ImmIncEffect
    preserves trivial
    canHappen ⟨(env₀, imm₀), (⟨0⟩ : ImmCounterState), Charter.Machine.Reachable.init rfl,
      by unfold ImmIncPre; decide⟩

/-! ## The generated declarations thread `(Env × Immutables)` as `ImmCounter.apply`'s own
leading parameter -/

#check (ImmCounter.apply :
  Env × ImmCounterSol.Immutables → ImmCounterState → ImmCounter.Call → Option ImmCounterState)

/-! ## The Lean semantics of `increment`, in the dependent-`if` form -/

theorem uintOne_val : (1 : UInt256).val.val = 1 := rfl

theorem ImmCounterSol_increment_eq (imm : ImmCounterSol.Immutables) (env : Env)
    (s : ImmCounterStorage) :
    ImmCounterSol.increment imm env s =
      if env.caller = imm.owner then
        if h2 : s.count.val.val + 1 < 2 ^ 256 then
          Result.ok () { count := ⟨⟨s.count.val.val + 1, h2⟩⟩ } []
        else
          Result.revert ImmCounterError.overflow
      else
        Result.revert ImmCounterError.notOwner := by
  by_cases h1 : env.caller = imm.owner
  · by_cases h2 : s.count.val.val + 1 < 2 ^ 256
    · simp [ImmCounterSol.increment, Contract.caller, Contract.getField, Contract.require,
        Contract.addChecked, Contract.setField, bind, h1, h2, uintOne_val]
    · simp [ImmCounterSol.increment, Contract.caller, Contract.getField, Contract.require,
        Contract.addChecked, bind, h1, h2, uintOne_val]
  · simp [ImmCounterSol.increment, Contract.caller, Contract.require, bind, h1]

/-! ## The gluing relation and the binding: the exact point where `implements` must call
`ImmCounter.apply (env, imm) ms (…)` rather than `ImmCounter.apply env ms (…)` or
`ImmCounter.apply ms (…)`, since `ImmCounter` declares `ctx (Env × ImmCounterSol.Immutables)` -/

def ImmCounterGlue (cs : ImmCounterStorage) (ms : ImmCounterState) : Prop :=
  cs.count.val.val = ms.count

implements ImmCounterSol ImmCounter via ImmCounterGlue

theorem immCounterCertificate : ImmCounterSol_ImmCounter_Refinement where
  increment := by
    intro imm env s ms hg
    have hgc : s.count.val.val = ms.count := hg
    rw [ImmCounterSol_increment_eq]
    by_cases h1 : env.caller = imm.owner
    · rw [ite_eq_left h1]
      by_cases h2 : s.count.val.val + 1 < 2 ^ 256
      · have hpre : ImmIncPre (env, imm) ms := ⟨h1, by omega⟩
        rw [dite_eq_left h2]
        refine ⟨fun a s' logs heq => ?_, fun e heq => by injection heq⟩
        injection heq with ha hs hl
        refine ⟨ImmIncEffect (env, imm) ms hpre, ?_, ?_⟩
        · rw [ImmCounter.apply_increment_equation, dite_eq_left hpre]
        · subst hs
          show (⟨⟨s.count.val.val + 1, h2⟩⟩ : UInt256).val.val = ms.count + 1
          rw [← hgc]
      · have hnpre : ¬ ImmIncPre (env, imm) ms := fun ⟨_, hb⟩ => h2 (by omega)
        rw [dite_eq_right h2]
        refine ⟨fun a s' logs heq => by injection heq, fun e heq => ?_⟩
        rw [ImmCounter.apply_increment_equation, dite_eq_right hnpre]
    · have hnpre : ¬ ImmIncPre (env, imm) ms := fun hp => h1 hp.1
      rw [ite_eq_right h1]
      refine ⟨fun a s' logs heq => by injection heq, fun e heq => ?_⟩
      rw [ImmCounter.apply_increment_equation, dite_eq_right hnpre]

#print axioms immCounterCertificate

end CharterTest.MachineEnvImmTest
