# Glossary

One word means one concept. The code and the documents of armada-charter use these words and no
synonyms. A new term enters here before it enters a document or the code (armada-laconic
`docs/process.md`, Judgment J0). Each row cites its source.

| term | ace-owl | definition | source |
|---|---|---|---|
| **charter** (n) | `Every charter is a system that contains a chart.` | the Lean 4 DSL of this repository, built as `elab` commands (Lake package `charter`, namespace `Charter`), with the declarations `machine`, `contract` and `implements … via`. | armada-laconic `glossary.md`, "Charter" |
| **chart** (n) | `Every chart is a state-machine.` | a state machine that a `machine` declaration states: its state type, its invariant, and its calls. | armada-laconic `glossary.md`, "Chart" |
| **construct** (n) | `Every construct is a declaration.` | one type or combinator of the contract library (`Charter/Contract.lean`), with its Solidity form, its source lemma, and for each compiler profile its bytecode block pattern and its walk lemma. | armada-laconic `glossary.md`, "Construct" |
| **embedding** (n) | `Every embedding is a field that holds a chart.` | a field of one chart that holds the state of another chart and changes only through the other chart's calls. | armada-laconic `glossary.md`, "Embedding" |
| **gate** (n) | `Every gate is a check.` | one check that runs, with an id, a kind (static, mutation or execution), the stratum it grades and the inputs it reads. A decision that a person or an agent makes is a judgment, not a gate. Not a verb. | armada-laconic `glossary.md`, "Gate" |
| **judgment** (n) | `Every judgment is a decision.` | a decision that a person or an agent makes and that no machine checks again. | armada-laconic `glossary.md`, "Judgment" |
| **state machine** (n) | `Every state-machine is a declaration.` | a state machine declaring a state type, invariant, and calls. | armada-laconic `glossary.md`, "Chart" |
| **field** (n) | `Every field is a declaration.` | a named field of a structure or chart. | armada-laconic `glossary.md`, "Embedding" |
| **check** (n) | `Every check is a procedure.` | an automated verification check. | armada-laconic `glossary.md`, "Gate" |
| **decision** (n) | `Every decision is a value.` | a decision made by a person or an agent. | armada-laconic `glossary.md`, "Judgment" |
| **hold** (v) | — | to contain or carry a state value. | armada-laconic `glossary.md`, "Embedding" |
