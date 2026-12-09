# armada-charter

Charter is a Lean 4 DSL that states a system in three declarations
(armada-laconic `labbook/2026-11-20-temper-and-the-dsl.md` §3):

| Declaration | What it is | What it generates |
|---|---|---|
| `machine` | a proof-carrying state machine: a state type, an invariant, and calls in the form `if h : Pre then some (Effect ⟨_, h⟩) else none` | the `Machine` instance, the dispatch `match`, one preservation obligation and one can-happen statement for each call |
| `contract` | an abstract representation of Solidity: storage of library types, functions as programs in the `Contract` monad | the `SolAst` term, the theorem `eval term = program`, and the bytecode statements for each compiler profile |
| `implements … via` | the binding of a contract to a machine through a gluing invariant | one refinement obligation for each call |

Charter has no knowledge of the Armada pool or the Nitro adjudicator. They are instances of the
three declarations. The process is armada-laconic `docs/process.md`. Its one rule is the order
of this repository's work: the whole machine, shallow and running, before any part is deep.

## Why

The armada-nitro contracts were drafted by a model (Opus), and they are not usable. They are not a
source for any statement, any type or any contract here (operator ruling 2026-10-24: the Lean model
is written from the Nitro papers, not from the armada-nitro code; armada-laconic
`labbook/2026-10-26-adjudicator-layout-audit.md` A7 lists the statements whose only source was
that code). The Lean model is the source, and Charter generates the Solidity from it
(armada-laconic `labbook/2026-11-20-temper-and-the-dsl.md` §1). Where a contract calls a
dependency, the dependency is Armada's own deployed code (armada-poc), not armada-nitro's.

## Layout

| Path | Content |
|---|---|
| `Charter.lean` | the root module |
| `Charter/` | one module for each part of the DSL: `Contract.lean` (the `Contract` monad and the constructs), `Sol.lean` (the Solidity syntax tree and its printer), `Command.lean` (the `contract` command), `Machine.lean` (the `machine` command and the generic `Charter.Machine`/`Reachable`), `Implements.lean` (the `implements … via` command) |
| `CharterTest/` | the tests of the commands; `lake build` builds them |
| `Tools/Decls.lean` | the oracle entrypoint `decls` (`scripts/decls.sh`) |
| `glossary.md` | the terms of this repository |

## Build

```
lake build
```

The toolchain is the one in `lean-toolchain`.
