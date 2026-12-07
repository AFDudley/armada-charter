# Circom as a Charter Declaration

`armada-charter` should own Circom circuit emission alongside Solidity contract emission, so one authoritative Lean 4 `machine` specification drives both the on-chain verifier/pool contracts and the ZK circuits from the same formal core.

## Why It Belongs in Charter

`armada-charter` currently states a system in three declarations (`machine`, `contract`, `implements … via`) where Lean is the sole source of truth and Solidity is emitted from `SolAst` (`Charter/Sol.lean`). ZK circuits in `armada-circuits` (`Transact`, `TransactOwned`, `MerkleTreeProof`, and the `main_NxM.circom` matrix) sit directly beside the Solidity contracts and enforce the exact same protocol invariants (note commitment, Merkle membership, nullifier derivation, range-checked value conservation, public-input layout).

Maintaining hand-written `.circom` files in a separate repo creates a second unverified core that drifts from both the Lean `machine` and the Solidity verifier's public-input ABI. Emitting Circom from Lean is strictly simpler than emitting Solidity: there is no mutable storage, gas model, reentrancy, or dynamic control flow — only statically unrolled quadratic constraints (`<==`) over `ZMod p` (BN254 scalar field) plus a small set of `circomlib` primitives.

## Fourth Declaration Pair

Extend Charter's three declarations with a symmetric circuit backend:

| Declaration | What it is | What it generates |
|---|---|---|
| `circuit` | a typed R1CS/Circom program over `ZMod p` in a `Circuit` monad: public/private signal declarations, static loops (`N`, `M`, `depth`), quadratic constraints (`<==`), and calls to declared primitive atoms | `CircomAst`, the emitted `.circom` templates and `main_NxM.circom` instantiations, and the constraint relation `Constraints(pub, wit) : Prop` |
| `proves … via` | the binding of a `circuit` to a `machine` transition and public-input layout through a gluing invariant | soundness (`Constraints(pub, wit) → Spec(pub, wit)`) and completeness (`Spec(pub, wit) → ∃ wit, Constraints(pub, wit)`) obligations in the Lean kernel |

## Mandatory CbC Design Check

1. **General classes of illegal state made impossible by construction:**
   - **Under-constrained signals (`<--` without `===`):** `CircomAst` exposes only constrained assignment (`<==`) and explicit witness-hint + constraint pairs whose proof obligation requires establishing the target `Prop` strictly from the emitted quadratic constraints. An unconstrained witness wire cannot discharge soundness.
   - **Field wrap-around / missing range checks:** Proving `Nat` value conservation (`sum valueIn = sum valueOut`) from `ZMod p` equality in the Lean kernel fails to elaborate unless `Num2Bits` range constraints proving `N * 2^b < p` are present in the circuit.
   - **Public-input ABI drift between circuit, Solidity verifier, and SDK:** Both `contract` (Solidity verifier/pool) and `circuit` (Circom `public [...]` signal list and ordering) derive from the same `machine` signature in Lean; mismatched signal order or arity is a compile error.
   - **Hand-maintained `main_NxM.circom` matrix drift:** Parameterized instantiations (`1x2`, `2x1`, ..., `8x4`, owned/unowned) are generated deterministically from one Lean circuit definition.

2. **Superseded artifacts and checks deleted on cutover:**
   - Hand-authored `.circom` sources in `armada-circuits/src/` (`Transact.circom`, `TransactOwned.circom`, `merkle.circom`, and the hand-maintained `src/main/main_*.circom` matrix).
   - Static SHA-256 baseline hash dicts and ad-hoc script checks policing hand-edited `.circom` files against Solidity/SDK signal schemas.

## Explicit Primitive Boundary (`DomainAssumption`)

Start by treating the three `circomlib` cryptographic primitives already used by `armada-circuits` as explicit `domain-assumption` atoms pinned by their Lean specifications:

- `Poseidon(t)` (arity 2, 3, ...)
- `EdDSAPoseidonVerifier`
- `Num2Bits(n)`

Everything composed above those three atoms — master/note public key derivation, commitment hashing, `MerkleTreeProof(depth)`, nullifier derivation, range-bounded value conservation, and `Transact(N, M)` / `TransactOwned(N, M)` public-input wiring — is proved in Lean and emitted by Charter. The three primitive atoms can later be replaced with Lean-verified/emitted definitions without changing any downstream circuit proof.

## Module Layout (Mirroring `Charter/Contract.lean` & `Charter/Sol.lean`)

- `Charter/Circuit.lean` — `Circuit` monad over `ZMod p`, quadratic constraint semantics (`Constraints`), primitive atom signatures, and construct lemmas.
- `Charter/Circom.lean` — `CircomAst` syntax tree, deterministic `.circom` printer, and `main_NxM` matrix emitter.
- `Charter/CircuitCommand.lean` — `circuit` and `proves … via` elaborator commands generating the AST, obligations, and `.circom` output artifacts compiled by pinned `circom`.
