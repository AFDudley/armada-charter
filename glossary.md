# Glossary

One word means one concept. The code and the documents of armada-charter use these words and no
synonyms. A new term enters here before it enters a document or the code (armada-laconic
`docs/process.md`, Judgment J0). Each row cites its source.

- **Charter** (n) — the Lean 4 DSL of this repository, built as `elab` commands (Lake package
  `charter`, namespace `Charter`), with the declarations `machine`, `contract` and
  `implements … via` (armada-laconic `glossary.md`, "Charter").
- **Chart** (n) — a state machine that a `machine` declaration states: its state type, its
  invariant, and its calls (armada-laconic `glossary.md`, "Chart").
- **Construct** (n) — one type or combinator of the contract library (`Charter/Contract.lean`),
  with its Solidity form, its source lemma, and for each compiler profile its bytecode block
  pattern and its walk lemma (armada-laconic `glossary.md`, "Construct").
- **Embedding** (n) — a field of one chart that holds the state of another chart and changes only
  through the other chart's calls (armada-laconic `glossary.md`, "Embedding").
- **Gate** (n) — one check that runs, with an id, a kind (static, mutation or execution), the
  stratum it grades and the inputs it reads. A decision that a person or an agent makes is a
  judgment, not a gate. Not a verb (armada-laconic `glossary.md`, "Gate").
- **Judgment** (n) — a decision that a person or an agent makes and that no machine checks again
  (armada-laconic `glossary.md`, "Judgment").
