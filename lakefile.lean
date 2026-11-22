import Lake
open Lake DSL

-- Charter (README.md): the Lean DSL that states a system as a proof-carrying
-- state machine (`machine`), its Solidity contract (`contract`), and the
-- binding of the two (`implements … via`). Design record: armada-laconic
-- `labbook/2026-11-20-temper-and-the-dsl.md` §3.
package charter

@[default_target]
lean_lib Charter
