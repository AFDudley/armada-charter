/-
  The `machine` command: the closed surface of a proof-carrying state machine (armada-laconic
  `labbook/2026-11-20-temper-and-the-dsl.md` §3, stratum table). A declaration

    machine Name
      state S
      invariant := Inv
      init := i establishes hEstablishes
      call c1 (a : T1) (b : T2)
        pre PreTerm
        effect EffectTerm
        preserves PreservesTerm
        canHappen CanHappenTerm
      ...

  states a state type `S`, an invariant `Name.Invariant : S → Prop` (required before any `call`:
  an elaboration error otherwise), an initial state `Name.init : S` with its invariant obligation
  discharged inline (`establishes`), and one `call` for each transition in PE3 form
  (`docs/pool-executable.md`'s own rule, mirrored generically here): a precondition `pre : S → args
  → Prop` and an effect `effect : (s : S) → args → pre s args → S`, in the dependent-`if` form
  `if h : Pre then some (Effect ... h) else none`. Each call's own invariant-preservation proof
  (`preserves`) and non-vacuity proof (`canHappen`) are supplied inline, so a `machine` declaration
  cannot exist with a silently vacuous obligation: the generated theorem statements are fixed by
  the command, and the command's own commands fail to elaborate without a proof term for each.

  The command generates, under the namespace `Name`: the dispatch inductive `Name.Call`; the
  exhaustive dependent-`if` dispatch `Name.apply`, a computable `def` (so every `pre` needs a
  `Decidable` instance); one equation lemma `Name.apply_<call>_equation`
  for each call (by `rfl`, as `Pool.apply`'s own equations do); `Name.machine : Charter.Machine S`
  and `Name.Reachable`; one preservation obligation `Name.<call>_preserves` and one can-happen
  obligation `Name.<call>_can_happen` for each call; and the composite corollary
  `Name.invariant_reachable`, proved automatically from the per-call obligations by
  `Charter.Machine.invariant`.

  Charter states no fact about any particular system: a `machine` here has no pool-specific or
  Nitro-specific name, and an instance (`CharterTest/MachineTest.lean`) supplies its own `S`,
  `Invariant`, calls and proofs.
-/
import Lean
import Charter.Basic
import Charter.Command

namespace Charter

/-! ## The generic machine (armada-laconic `labbook/2026-10-29-nitro-reachability-ruling.md`,
"Generic state: `Machine` and `System`"; mirrored here with no Mathlib dependency, since Charter
has none). One reactive component: a predicate on initial states and a step relation between
states (Event-B `MACHINE`). -/
structure Machine (S : Type) where
  init : S → Prop
  step : S → S → Prop

/-- The states `M` can reach: some initial state, followed by zero or more steps. A genuine
inductive relation (not a closure built from a separate reflexive-transitive-closure type), so
`induction` works on it directly. -/
inductive Machine.Reachable {S : Type} (M : Machine S) : S → Prop where
  | init {s : S} (h : M.init s) : M.Reachable s
  | step {s s' : S} (h : M.Reachable s) (hstep : M.step s s') : M.Reachable s'

/-- **Invariant induction**, the one proof rule `Machine.Reachable` needs: a property true of
every initial state and preserved by every step is true of every reachable state. -/
theorem Machine.invariant {S : Type} (M : Machine S) {P : S → Prop}
    (h0 : ∀ s, M.init s → P s) (hs : ∀ s s', P s → M.step s s' → P s') :
    ∀ s, M.Reachable s → P s := by
  intro s hr
  induction hr with
  | init h => exact h0 _ h
  | step h hstep ih => exact hs _ _ ih hstep

end Charter

namespace Charter.MachineCommand

open Lean Elab Command Term Meta Charter.Command

/-! ## Syntax -/

declare_syntax_cat charter_machine_decl (behavior := both)
syntax (name := machineCtxD) &"ctx" term:max : charter_machine_decl
syntax (name := machineStateD) &"state" term:max : charter_machine_decl
syntax (name := machineInvariantD) &"invariant" " := " term:max : charter_machine_decl
syntax (name := machineInitD) &"init" " := " term:max &"establishes" term:max :
  charter_machine_decl
syntax (name := machineCallD) &"call" ident charter_binder*
  &"pre" term:max &"effect" term:max &"preserves" term:max &"canHappen" term:max :
  charter_machine_decl

/-- `machine Name decls`. -/
syntax (name := machineCmd) "machine " ident charter_machine_decl* : command

/-! ## Elaboration -/

/-- One declared `call`: its name, its own binders (the fields of the `Call` constructor), and
its four PE3 terms. -/
structure CallInfo where
  name : Ident
  binders : Array (Ident × Term)
  pre : Term
  effect : Term
  preserves : Term
  canHappen : Term

/-- Whether a `machine` binds an external CONTEXT type (`ctx CtxTy`): when it does, every
`pre`/`effect` the author supplies takes the context as its own LEADING parameter (`CtxTy → S →
args → Prop` / `(ctxv : CtxTy) → (s : S) → args → pre ctxv s args → S`), and the generated
dispatch (`apply`, the equation lemmas, `machine`'s own `step`, `preserves`/`canHappen`) all
thread one existentially- or universally-bound `ctxv` through accordingly -- the one departure a
call whose outcome genuinely depends on something outside `(s, args)` needs (armada-sol
`HubCustodianContract.lean`'s `execute`/`rotateGroupKey`/`isValidSignature`: FROST verification
and `onlySelf` both read `Charter.Env`, which a PE3 call with no context parameter cannot see).
When `ctx` is omitted, `ctxTxt := "PUnit"` and every splice below (`ctxParam`/`ctxArg`/
`ctxExists`) is the empty string, so the generated text is BYTE-IDENTICAL to a `machine` with no
`ctx` ever written at all (`CharterTest/MachineTest.lean`'s `Vault`/`Bad`, built before `ctx`
existed, keep compiling unchanged). -/
structure CtxInfo where
  ty : String
  /-- `(ctxv : Ty) ` for a binder position, or `""` when there is no context. -/
  param : String
  /-- `ctxv ` for an argument position, or `""` when there is no context. -/
  arg : String
  /-- `(ctxv : Ty) ` for an `∃`/binder-list position, or `""` when there is no context. -/
  existsBinder : String

/-- The source text of a term, as `Charter.Command.elabCommandText`'s callers already do (so a
generated declaration's type is exactly what the author wrote), with every run of whitespace
(including the original source's own line breaks and indentation) collapsed to one space: a
reprinted term is spliced into a hand-built, column-sensitive tactic script below, where a
carried-over newline from the author's own formatting would silently break parsing. -/
def termText (t : Term) : String :=
  let raw := t.raw.reprint.getD (toString t.raw)
  String.intercalate " " ((raw.splitToList Char.isWhitespace).filter (· ≠ ""))

def CtxInfo.of (ctxTerm : Option Term) : CtxInfo :=
  match ctxTerm with
  | some t =>
    let ty := termText t
    { ty, param := s!"(ctxv : {ty}) ", arg := "ctxv ", existsBinder := s!"(ctxv : {ty}) " }
  | none => { ty := "PUnit", param := "", arg := "", existsBinder := "" }

/-- `(a : T) (b : U) ...`, the Lean binder text of a call's own fields. -/
def binderListText (bs : Array (Ident × Term)) : String :=
  String.join (bs.toList.map fun (x, ty) => s!" ({x.getId} : {termText ty})")

/-- ` a b ...`, the bare argument names of a call's own fields, in order. -/
def argNamesText (bs : Array (Ident × Term)) : String :=
  String.join (bs.toList.map fun (x, _) => s!" {x.getId}")

@[command_elab machineCmd]
def elabMachine : CommandElab := fun stx => do
  let nameId : Ident := ⟨stx[1]⟩
  let ns := nameId.getId
  let decls := stx[2].getArgs
  let mut ctxTerm : Option Term := none
  let mut stateTerm : Option Term := none
  let mut invariantTerm : Option Term := none
  let mut initTerm : Option Term := none
  let mut establishesTerm : Option Term := none
  let mut calls : Array CallInfo := #[]
  let mut sawInvariant := false
  for d in decls do
    if d.getKind == ``machineCtxD then
      if stateTerm.isSome then
        throwErrorAt d "machine {ns}: `ctx` is declared after `state`; `ctx` must come first"
      if ctxTerm.isSome then
        throwErrorAt d "machine {ns}: `ctx` is declared more than once"
      ctxTerm := some ⟨d[1]⟩
    else if d.getKind == ``machineStateD then
      if stateTerm.isSome then
        throwErrorAt d "machine {ns}: `state` is declared more than once"
      stateTerm := some ⟨d[1]⟩
    else if d.getKind == ``machineInvariantD then
      if stateTerm.isNone then
        throwErrorAt d "machine {ns}: `invariant` is declared before `state`"
      if sawInvariant then
        throwErrorAt d "machine {ns}: `invariant` is declared more than once"
      invariantTerm := some ⟨d[2]⟩
      sawInvariant := true
    else if d.getKind == ``machineInitD then
      if !sawInvariant then
        throwErrorAt d "machine {ns}: `init` is declared before `invariant`"
      if initTerm.isSome then
        throwErrorAt d "machine {ns}: `init` is declared more than once"
      initTerm := some ⟨d[2]⟩
      establishesTerm := some ⟨d[4]⟩
    else if d.getKind == ``machineCallD then
      -- The load-bearing order check: stratum 2 (armada-laconic `labbook/2026-11-20-temper-and-
      -- the-dsl.md` §3) requires the invariant before any transition. A `call` declared before
      -- `invariant` is an elaboration error, not a later lint.
      if !sawInvariant then
        throwErrorAt d
          "machine {ns}: a `call` is declared before `invariant`; the invariant must be declared \
          before any call"
      let cname : Ident := ⟨d[1]⟩
      let bs := Charter.Command.binders d[2].getArgs
      calls := calls.push
        { name := cname, binders := bs, pre := ⟨d[4]⟩, effect := ⟨d[6]⟩, preserves := ⟨d[8]⟩,
          canHappen := ⟨d[10]⟩ }
    else
      throwErrorAt d "machine {ns}: unknown declaration"
  let some S := stateTerm | throwErrorAt stx "machine {ns}: missing `state`"
  let some inv := invariantTerm | throwErrorAt stx "machine {ns}: missing `invariant`"
  let some initVal := initTerm | throwErrorAt stx "machine {ns}: missing `init`"
  let some establishes := establishesTerm | throwErrorAt stx "machine {ns}: missing `init`"
  if calls.isEmpty then throwErrorAt stx "machine {ns}: no `call` is declared"
  let sTy := termText S
  -- `ctxInfo`'s three splices (`cp`/`ca`/`ce`) are all `""` without `ctx`, so every template
  -- below is byte-identical to the pre-`ctx` generator (`CtxInfo.of`'s own module comment).
  let ctxInfo := CtxInfo.of ctxTerm
  let cp := ctxInfo.param
  let ca := ctxInfo.arg
  let ce := ctxInfo.existsBinder
  -- The invariant, the initial state and its obligation.
  elabCommandText s!"def {ns}.Invariant : {sTy} → Prop := {termText inv}"
  elabCommandText s!"def {ns}.init : {sTy} := {termText initVal}"
  elabCommandText s!"theorem {ns}.init_establishes : {ns}.Invariant {ns}.init := \
    {termText establishes}"
  -- `Name.Call`: one constructor per declared call, over its own fields only.
  let ctorsText := String.join (calls.toList.map fun c =>
    s!"  | {c.name.getId}{binderListText c.binders}\n")
  elabCommandText s!"inductive {ns}.Call where\n{ctorsText}"
  -- `Name.apply`: the exhaustive dependent-`if` dispatch (PE3), over `ctxv` too when `ctx` is
  -- declared. It is an ordinary computable `def`: every `pre` must have a `Decidable` instance
  -- (an instance supplies one for its own `pre`, e.g. `inferInstanceAs` over the unfolded
  -- proposition), and a `pre` without one is an elaboration error here rather than a silent
  -- classical, noncomputable dispatch.
  let applyArmsText := String.join (calls.toList.map fun c =>
    let args := argNamesText c.binders
    s!"  | .{c.name.getId}{args} => \
      if h : ({termText c.pre}) {ca}s{args} then some (({termText c.effect}) {ca}s{args} h) \
      else none\n")
  elabCommandText s!"def {ns}.apply {cp}(s : {sTy}) : \
    {ns}.Call → Option {sTy}\n{applyArmsText}"
  -- One equation lemma per call, by `rfl`: `Name.apply` is already in the dependent-`if` form.
  for c in calls do
    let args := argNamesText c.binders
    elabCommandText s!"theorem {ns}.apply_{c.name.getId}_equation \
      {cp}(s : {sTy}){binderListText c.binders} : \
      {ns}.apply {ca}s (.{c.name.getId}{args}) = \
      if h : ({termText c.pre}) {ca}s{args} then some (({termText c.effect}) {ca}s{args} h) \
      else none := \
      rfl"
  -- `Name.machine : Charter.Machine S` and `Name.Reachable`. A step existentially quantifies
  -- `ctxv` too (when declared): "some call, under some context, took this step" -- `machine`'s
  -- own `S`/`step` never need to know WHICH context, only that one existed.
  elabCommandText s!"def {ns}.machine : Charter.Machine {sTy} := \
    \{ init := fun s => s = {ns}.init, \
    step := fun s s' => ∃ {ce}(c : {ns}.Call), {ns}.apply {ca}s c = some s' }"
  elabCommandText s!"def {ns}.Reachable (s : {sTy}) : Prop := {ns}.machine.Reachable s"
  -- One invariant-preservation obligation and one can-happen obligation per call, discharged by
  -- the author's own `preserves`/`canHappen` term inline (zero silent vacuities: a `machine`
  -- cannot elaborate without them). `preserves` is universal in `ctxv` (every context preserves
  -- the invariant); `canHappen` is existential in it (some context witnesses non-vacuity).
  for c in calls do
    let args := argNamesText c.binders
    elabCommandText s!"theorem {ns}.{c.name.getId}_preserves {cp}(s : {sTy}) \
      (hs : {ns}.Invariant s){binderListText c.binders} \
      (h : ({termText c.pre}) {ca}s{args}) : \
      {ns}.Invariant (({termText c.effect}) {ca}s{args} h) := {termText c.preserves}"
    elabCommandText s!"theorem {ns}.{c.name.getId}_can_happen : \
      ∃ {ce}(s : {sTy}){binderListText c.binders}, \
      {ns}.Reachable s ∧ ({termText c.pre}) {ca}s{args} := {termText c.canHappen}"
  -- The composite corollary: the invariant holds at every reachable state, by
  -- `Charter.Machine.invariant` over the per-call preservation obligations just discharged.
  let stepCaseText (c : CallInfo) : String :=
    let args := argNamesText c.binders
    "    | " ++ c.name.getId.toString ++ args ++ " =>\n" ++
    "      by_cases hpre : (" ++ termText c.pre ++ ") " ++ ca ++ "sA" ++ args ++ "\n" ++
    "      · rw [" ++ ns.toString ++ ".apply_" ++ c.name.getId.toString ++
      "_equation, dite_eq_left hpre] at hc\n" ++
    "        exact (Option.some.inj hc) ▸ " ++ ns.toString ++ "." ++ c.name.getId.toString ++
      "_preserves " ++ ca ++ "sA hInv" ++ args ++ " hpre\n" ++
    "      · rw [" ++ ns.toString ++ ".apply_" ++ c.name.getId.toString ++
      "_equation, dite_eq_right hpre] at hc\n" ++
    "        simp at hc\n"
  let stepCasesText := String.join (calls.toList.map stepCaseText)
  let ctxDestr := if ctxTerm.isSome then "ctxv, " else ""
  elabCommandText <|
    "theorem " ++ ns.toString ++ ".step_preserves (sA sB : " ++ sTy ++ ") (hInv : " ++
    ns.toString ++ ".Invariant sA) (hstep : " ++ ns.toString ++ ".machine.step sA sB) : " ++
    ns.toString ++ ".Invariant sB := by\n" ++
    "  obtain ⟨" ++ ctxDestr ++ "c, hc⟩ := hstep\n" ++
    "  cases c with\n" ++ stepCasesText
  elabCommandText <|
    "theorem " ++ ns.toString ++ ".invariant_reachable (s : " ++ sTy ++ ") (h : " ++
    ns.toString ++ ".Reachable s) : " ++ ns.toString ++ ".Invariant s :=\n" ++
    "  Charter.Machine.invariant " ++ ns.toString ++ ".machine\n" ++
    "    (fun s0 hinit => by\n" ++
    "      have heq : s0 = " ++ ns.toString ++ ".init := hinit\n" ++
    "      rw [heq]\n" ++
    "      exact " ++ ns.toString ++ ".init_establishes)\n" ++
    "    " ++ ns.toString ++ ".step_preserves\n" ++
    "    s h"

end Charter.MachineCommand
