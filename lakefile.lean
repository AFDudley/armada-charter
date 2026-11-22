import Lake
open Lake DSL

-- Charter (README.md): the Lean DSL that states a system as a proof-carrying
-- state machine (`machine`), its Solidity contract (`contract`), and the
-- binding of the two (`implements … via`). Design record: armada-laconic
-- `labbook/2026-11-20-temper-and-the-dsl.md` §3.
package charter

@[default_target]
lean_lib Charter

-- The tests of the DSL's commands; `lake build` builds them with the library.
@[default_target]
lean_lib CharterTest

-- The oracle entrypoint (Tools/Decls.lean): reports whether named declarations exist and
-- whether they use `sorry`.
lean_exe decls where
  root := `Tools.Decls
  supportInterpreter := true
