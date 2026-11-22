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

## Layout

| Path | Content |
|---|---|
| `Charter.lean` | the root module |
| `Charter/` | one module for each part of the DSL: `Contract.lean` (the `Contract` monad and the constructs), `Sol.lean` (the Solidity syntax tree and its printer), `Command.lean` (the `contract` command) |
| `CharterTest/` | the tests of the commands; `lake build` builds them |
| `Tools/Decls.lean` | the oracle entrypoint `decls` (`scripts/decls.sh`) |
| `glossary.md` | the terms of this repository |

## Build

```
lake build
```

The toolchain is the one in `lean-toolchain`.
