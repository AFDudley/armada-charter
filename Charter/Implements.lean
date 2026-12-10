/-
  The `implements … via` command: the binding of a `contract` declaration to a `machine` through
  a gluing relation (armada-laconic `labbook/2026-11-20-temper-and-the-dsl.md` §3, "`implements …
  via` | The binding of a contract to a machine through a representation relation (the gluing
  invariant) | one refinement obligation for each call").

    implements C M via G

  reads `C.sol : Charter.Sol.Contract` (`Charter/Command.lean`'s own emitted ABI value) by
  reflection, not from a hand-written list: every `external` function of `C.sol.functions` must
  have a constructor of the same name in `M.Call` (`Charter/Machine.lean`'s generated dispatch
  type), or the command fails to elaborate. This is what makes a stripped or partial contract
  subset impossible by construction (armada-laconic `labbook/2026-12-09-charter-full-dsl-and-
  nitro-scope.md` Ruling 1): the field set of the generated obligation structure is computed from
  the contract's own real external functions, never from anything the author could have typed
  incompletely.

  For each matched call the command generates one field of a structure
  `C_M_Refinement`, whose type is the refinement obligation: for every state related by the glue
  `G`, a successful contract call reaches a state still related by `G` through some step of
  `M.apply` built from the same call arguments, and a reverting contract call matches no step of
  `M.apply` from a `G`-related state (both directions PE4/PE5 ask of the pool, stated here once,
  generically). A value of `C_M_Refinement` — written as an ordinary Lean `structure` instance
  after this command — is the refinement certificate: Lean's own structure-literal elaboration
  already rejects one with a missing field, so the certificate cannot omit a call's proof either.
-/
import Lean
import Charter.Basic
import Charter.Contract
import Charter.Sol
import Charter.Command
import Charter.Machine

namespace Charter.ImplementsCommand

open Lean Elab Command Term Meta

/-- `implements C M via G`. -/
syntax (name := implementsCmd) "implements " ident ident &"via" term:max : command

/-- The elements of a closed `List α` term, read by repeated `whnf` (no code execution: a pure
kernel-level unfolding of `C.sol`, the same trust level a proof already relies on). -/
partial def listElems (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then
    return []
  else if e.isAppOfArity ``List.cons 3 then
    return e.getArg! 1 :: (← listElems (e.getArg! 2))
  else
    throwError "implements: expected a list literal while reading the contract's own ABI value, \
      got{indentExpr e}"

/-- `f.name`, read off a closed `Charter.Sol.Function` value by `whnf` of the named projection
(robust to the field's position in the structure, unlike reading a positional argument). -/
def solFunctionName (f : Expr) : MetaM String := do
  let e ← whnf (← mkAppM ``Charter.Sol.Function.name #[f])
  let .lit (.strVal s) := e | throwError "implements: a function's name did not reduce to a \
    string literal{indentExpr e}"
  pure s

/-- Whether `f : Charter.Sol.Function` is `external` (`Charter/Sol.lean`'s own `Visibility`),
read the same way. -/
def solFunctionIsExternal (f : Expr) : MetaM Bool := do
  let e ← whnf (← mkAppM ``Charter.Sol.Function.vis #[f])
  pure (e.isConstOf ``Charter.Sol.Visibility.external)

/-- The source text of a pretty-printed expression, suitable for splicing into a generated
declaration (as `Charter/Machine.lean`'s `termText` does for syntax the author wrote; here the
expression itself comes from reflection, so it is pretty-printed instead of reprinted). -/
def exprText (e : Expr) : MetaM String := do
  pure (toString (← ppExpr e))

@[command_elab implementsCmd]
def elabImplements : CommandElab := fun stx => do
  let cId : Ident := ⟨stx[1]⟩
  let mId : Ident := ⟨stx[2]⟩
  let gTerm : Term := ⟨stx[4]⟩
  -- `C` and `M` name namespaces, not constants (`machine M` declares no constant literally
  -- named `M`): resolve each through one of its generated children instead, mirroring how
  -- `Charter/Command.lean`'s own `elabContract` resolves its `storage`/`errors` identifiers.
  let C := (← liftCoreM <| realizeGlobalConstNoOverload (mkIdentFrom cId (cId.getId ++ `sol))).getPrefix
  let M := (← liftCoreM <| realizeGlobalConstNoOverload (mkIdentFrom mId (mId.getId ++ `Call))).getPrefix
  let structText ← liftTermElabM do
    -- The contract's own emitted ABI value, read by reflection (never a hand-written list of
    -- entrypoints): every one of its `external` functions must be accounted for below.
    let solFns ← listElems (← mkAppM ``Charter.Sol.Contract.functions #[mkConst (C ++ `sol)])
    let mut externalNames : Array String := #[]
    for f in solFns do
      if ← solFunctionIsExternal f then
        externalNames := externalNames.push (← solFunctionName f)
    if externalNames.isEmpty then
      throwError "implements {C} {M}: {C} declares no external function"
    -- The machine's own dispatch type: one constructor is expected for each external function,
    -- by the same name. A contract entrypoint with none is an elaboration error, not a silent
    -- gap: this is the check that makes a stripped contract subset impossible by construction.
    let callInd ← getConstInfoInduct (M ++ `Call)
    let mut arities : Array (String × Nat) := #[]
    for fname in externalNames do
      let ctorName := (M ++ `Call) ++ Name.mkSimple fname
      unless callInd.ctors.contains ctorName do
        throwError "implements {C} {M}: the external function `{fname}` of {C} has no matching \
          call `{fname}` in the machine {M}; every external entrypoint of a contract that \
          `implements` a machine must be accounted for by one of its calls"
      let ctorInfo ← getConstInfoCtor ctorName
      arities := arities.push (fname, ctorInfo.numFields)
    -- The storage type `σ`, read off one representative external function's own type (`C.f :
    -- C.Immutables → params → Contract σ ε α`, `Charter/Contract.lean`): peel exactly the
    -- immutables parameter and the function's own params to reach `Contract σ ε α` itself, with
    -- no further unfolding needed.
    let (repName, repArity) := arities[0]!
    let repInfo ← getConstInfo (C ++ Name.mkSimple repName)
    let sigmaTxt ← forallBoundedTelescope repInfo.type (some (1 + repArity)) fun _ body => do
      let some sigma := body.getAppArgs[0]? | throwError "implements {C} {M}: {repName}'s result \
        type is not `Charter.Contract σ ε α`{indentExpr body}"
      exprText sigma
    -- The state type `S`, read off `M.Invariant : S → Prop`.
    let invInfo ← getConstInfo (M ++ `Invariant)
    let .forallE _ stateTy _ _ := invInfo.type | throwError "implements {C} {M}: {M}.Invariant is \
      not a function type{indentExpr invInfo.type}"
    let stateTxt ← exprText stateTy
    -- Whether the machine threads a context through its own `apply` (`Charter/Machine.lean`'s
    -- `ctx` clause): read off `M.apply`'s own first explicit parameter type, by reflection (never
    -- hand-declared). Three shapes, all general (no particular contract's name is ever baked in
    -- here -- `C.Immutables` is `implements`'s own `C` parameter, the same identifier `fieldText`
    -- below already reads `imm`'s own type off of):
    --   * no `ctx` at all (`M.apply`'s first parameter is `S`, not `Env`/`Env × Immutables`) --
    --     dispatches exactly as before, with no context argument;
    --   * `ctx Charter.Env` -- dispatched through the SAME `env` the real call ran under, the one
    --     way a call whose outcome genuinely depends on `Charter.Env` (signature verification,
    --     caller-gated access) can be refined at all;
    --   * `ctx (Charter.Env × C.Immutables)` -- dispatched through the SAME `(env, imm)` pair the
    --     real call ran under, the one way a call whose own precondition needs the real
    --     deployment's own immutable (such as an external call target address no `Env`-only
    --     `pre`/`effect` could pin to one concrete address, rather than existentially quantifying
    --     over every possible target) can be refined in BOTH directions at all: the reverse
    --     (revert) direction of a `pre` that existentially quantifies the real call's own target
    --     address is false in general, since the existential witness need not be the one address
    --     the real, fixed-`imm` call actually used.
    let applyInfo ← getConstInfo (M ++ `apply)
    let envImmTy ← mkAppM ``Prod #[mkConst ``Charter.Env, mkConst (C ++ `Immutables)]
    let (hasCtx, hasImm) ← forallBoundedTelescope applyInfo.type (some 1) fun args _ => do
      let ty ← inferType args[0]!
      let isEnvImm ← isDefEq ty envImmTy
      let isEnv ← isDefEq ty (mkConst ``Charter.Env)
      pure (isEnv || isEnvImm, isEnvImm)
    let gTxt := Charter.MachineCommand.termText gTerm
    let cTxt := C.toString
    let mTxt := M.toString
    let fieldText (fname : String) (n : Nat) : String :=
      let ps := String.join ((List.range n).map fun i => s!" p{i}")
      let callArgs := (List.range n).map fun i => s!"p{i}"
      let callText := cTxt ++ "." ++ fname ++ " imm" ++ ps ++ " env s"
      let mcallText := mTxt ++ ".Call." ++ fname ++ " " ++ String.intercalate " " callArgs
      let applyText := if hasImm then mTxt ++ ".apply (env, imm) ms"
        else if hasCtx then mTxt ++ ".apply env ms" else mTxt ++ ".apply ms"
      "  " ++ fname ++ " : ∀ (imm : " ++ cTxt ++ ".Immutables) (env : Charter.Env) " ++
        "(s : " ++ sigmaTxt ++ ") (ms : " ++ stateTxt ++ ") (hg : (" ++ gTxt ++
        ") s ms)" ++ ps ++ ",\n" ++
      "    (∀ a s' logs, " ++ callText ++ " = Charter.Result.ok a s' logs →\n" ++
      "      ∃ ms', " ++ applyText ++ " (" ++ mcallText ++ ") = some ms' ∧ (" ++ gTxt ++
        ") s' ms') ∧\n" ++
      "    (∀ e, " ++ callText ++ " = Charter.Result.revert e →\n" ++
      "      " ++ applyText ++ " (" ++ mcallText ++ ") = none)\n"
    let fieldsText := String.join (arities.toList.map fun (fname, n) => fieldText fname n)
    pure (s!"structure {cId.getId.toString}_{mId.getId.toString}_Refinement where\n{fieldsText}")
  Charter.Command.elabCommandText structText

end Charter.ImplementsCommand
