# Plan

The work of this repository that an instance needs. Each item states one rule. Work is filed as one report per item;
an item is done when its rule holds.

## C. The contract language

C1. A `contract` declaration writes Armada's incremental Merkle insertion (armada-poc
`contracts/privacy-pool/modules/MerkleModule.sol`, `insertLeaves`): a loop over a literal number of iterations, a read
and a write of one element of a storage `FixedArray` by a computed index, and a conditional expression. Each form has
its Lean meaning in `Charter/Contract.lean`, its Solidity form in `Construct.toSolidity`, and a construct lemma, and
the emitted Solidity compiles with the pinned solc build (armada-laconic `labbook/2026-11-24-pool-for-nitro.md`,
item P2).
