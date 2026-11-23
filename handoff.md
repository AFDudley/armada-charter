# Handoff: armada-charter

State at `integrated` `8586ce5c` (2026-11-23).

## What exists

- `Charter/Contract.lean`: the `Contract` monad (`Env`, `World`, `Result`); the value types (`Address`,
  `UIntN n` with `UInt256`, `UInt128`, `UInt120` as names, `Bytes32`); the storage types (`Mapping`,
  `FixedArray`, `Packed`); `AbiType` with the real ABI encoding (`abiTuple`, dynamic parts and
  offsets; checked against `cast abi-encode` in `CharterTest/Abi.lean`); `Word`, `ToBytes32`, `AsWord`,
  `Static`; and the constructs: field and mapping reads and writes, `require`, `revert`, `emit`, the
  token call, the external call, the static call, the linked library call, `keccak`, the bounded loop,
  the bounded fold, `indexAt`, `caller`, `selfAddress`, checked arithmetic, `mulmod`, `addmod`,
  `decode`, `widen`, `narrow`. `Construct.toSolidity` gives the Solidity form of each. The behaviour of
  the external world (tokens, external and static calls, precompiles, linked libraries, keccak) is the
  hypothesis `World`. Some construct lemmas have `sorry` proofs.
- `Charter/Sol.lean`: the Solidity syntax tree and its printer (interfaces, library stubs, errors,
  events, enums, structs, storage variables, immutables, constructor, functions with mutability), and
  `Contract.signature`, the canonical ABI signature of a function.
- `Charter/Command.lean`: the `contract` command. One declaration gives `C.Immutables`, `C.init` (the
  constructor), one `def C.f` for each function, and `C.sol : Charter.Sol.Contract`. Every storage
  variable, error, struct and enum of the emitted file comes from the Lean types; the file imports
  nothing. Each function's mutability (`pure`, `view`, or none) is inferred from its statements.
- `CharterTest/`: a contract that uses every statement form, the types of the generated definitions,
  a signature pinned to `solc --hashes`, and the ABI encoder pinned to `cast abi-encode`. A default
  target.
- `Tools/Decls.lean` and `scripts/decls.sh`: the oracle entrypoint `decls`.
- The gate: `.exophial/gate/gate.sh` runs `lake build` and `lake build decls` in the Nix flake image.

## The first instance

The pool is `contract PoolSol` in the monorepo, `armada-sol/ArmadaSol/PoolContract.lean`:
- the four calls (`shield`, `transact`, `transactOwned`, `setFeeRatio`) and the constructor, which fixes
  the verifying keys;
- Armada's calldata types mirrored field for field; `ArmadaSol/PoolAbiCheck.lean` pins the
  `transact` and `transactOwned` signatures to armada-poc `ITransactModule.sol` at `db15af17`;
- the Groth16 check of armada-poc `Snark.verify`, written in the contract language over the BN254
  precompiles `0x06`, `0x07`, `0x08`;
- the real Poseidon libraries, linked at deploy;
- `out/PoolSol.sol`, checked against the declaration by `ArmadaSol/Translate/OutCheck.lean`, and
  `ArmadaSol/PoolInvariant.lean` (`ConcreteInv`, one step lemma per call with `sorry`).

The module lists what is not deep yet: the frontier walk, the context checks other than the root, the
unshield checks, the public outputs, duplicate nullifiers in one transaction, and the preimage registry.

## Next steps (stratum 6 of armada-laconic `labbook/2026-11-11-concrete-specification-design.md` §7)

1. The rest of item 4: `Glue` (a decoder from `Bytes32` to armada-lean's `Term`, with the collision
   assumptions as named hypotheses) and the two bytecode theorems for each function (a decoder from
   EVM storage to `Storage`, as `armada-sol/ArmadaSol/Bytecode/FeePool/Decode.lean` does). "The
   equality with `Pool.apply`" belongs to the `machine` command (armada-laconic
   `labbook/2026-11-20-temper-and-the-dsl.md` §3.2).
2. Item 5: deploy `out/PoolSol.sol` on the fixturenet (the laconic-so stack in armada-nitro) with the
   production deploy, linked to the Poseidon contracts that armada-poc `scripts/deploy_privacy_pool.ts`
   deploys, with the verifying keys of armada-circuits, and run one scenario per call with real
   proofs. The armada-nitro contracts are not a source (README, "Why").
3. A constant declaration in the command, so that a modulus such as `PRIME_Q` is named once.
