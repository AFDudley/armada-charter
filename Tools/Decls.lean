/-
  `lake exe decls MODULE NAME...`: the oracle entrypoint of armada-charter
  (`.exophial/config.yaml`, `oracle_entrypoints`). It imports MODULE from the built package
  and reports, for each declaration NAME, whether it exists and whether its axioms include
  `sorryAx`. A spec checks that the declarations of a work item exist and builds, without a
  script that the work item itself writes.

  Output: one JSON object on stdout, with flat keys so that a spec can address one
  declaration by name, and a name that holds dots still resolves (exophial reads a whole
  `stdout_json` field path as a top-level key first):

    {"module": MODULE, "decls.<NAME>.exists": Bool, "decls.<NAME>.sorry": Bool,
     "missing": N, "with_sorry": N}

  Exit 0 when the report ran; the verdict is in the fields. A MODULE that does not import
  ends the program with exit 1 and nothing on stdout.
-/
import Lean

open Lean

/-- `MonadEnv` over a plain state of the environment, enough for `collectAxioms`. -/
abbrev EnvM := StateM Environment

instance : MonadEnv EnvM where
  getEnv := get
  modifyEnv f := modify f

/-- The facts of one declaration: whether it exists, and whether its axioms include
`sorryAx`. -/
def factsOf (env : Environment) (n : Name) : Bool × Bool :=
  if env.contains n then
    let axioms := (collectAxioms (m := EnvM) n).run' env
    (true, axioms.contains ``sorryAx)
  else
    (false, false)

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    IO.eprintln "usage: lake exe decls MODULE NAME..."
    return 1
  | moduleArg :: names =>
    let moduleName := moduleArg.toName
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := moduleName }] {}
    let mut fields : Array (String × Json) := #[("module", Json.str moduleArg)]
    let mut missing := 0
    let mut withSorry := 0
    for nameArg in names do
      let (found, usesSorry) := factsOf env nameArg.toName
      fields := fields.push (s!"decls.{nameArg}.exists", Json.bool found)
      fields := fields.push (s!"decls.{nameArg}.sorry", Json.bool usesSorry)
      if !found then missing := missing + 1
      if usesSorry then withSorry := withSorry + 1
    fields := fields.push ("missing", Json.num missing)
    fields := fields.push ("with_sorry", Json.num withSorry)
    IO.println (Json.mkObj fields.toList).compress
    return 0
