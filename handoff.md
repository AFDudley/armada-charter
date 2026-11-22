# Handoff: armada-charter

State at `integrated` `de12cdf3` (2026-11-22).

## What exists

- `Charter/Contract.lean`: the `Contract` monad (`Env`, `World`, `Result`), the value types (`Address`,
  `UInt256`, `UInt128`, `UInt120`, `Bytes32`), the storage types (`Mapping`, `FixedArray`, `Packed`),
  `AbiType`, `Word`, `ToBytes32`, and the constructs: field and mapping reads and writes, `require`,
  `revert`, `emit`, the token call, the external call, the linked library call, the bounded loop,
  `caller`, `selfAddress`, checked arithmetic, `decode`, `widen`, `narrow`. `Construct.toSolidity`
  gives the Solidity form of each. Some construct lemmas have `sorry` proofs.
- `Charter/Sol.lean`: the Solidity syntax tree and its printer (interfaces, library stubs, errors,
  events, structs, storage variables, immutables, constructor, functions).
- `Charter/Command.lean`: the `contract` command. One declaration gives `C.Immutables`, one `def C.f`
  for each function, and `C.sol : Charter.Sol.Contract`. Storage, error and struct declarations come
  from the Lean types.
- `CharterTest/ContractCommand.lean`: a contract that uses every statement form, and the types of the
  generated definitions. A default target.
- `Tools/Decls.lean` and `scripts/decls.sh`: the oracle entrypoint `decls`.
- The gate: `.exophial/gate/gate.sh` runs `lake build` and `lake build decls` in the Nix flake image.

## The first instance

The pool is `contract PoolSol` in the monorepo, `armada-sol/ArmadaSol/PoolContract.lean`, with
`out/PoolSol.sol` (checked against the declaration by `ArmadaSol/Translate/OutCheck.lean`) and
`ArmadaSol/PoolInvariant.lean`. It calls the real Poseidon libraries in Armada's form.

## Next steps (stratum 6 of armada-laconic `labbook/2026-11-11-concrete-specification-design.md` §7)

1. The verifier. `PoolSol` still sends a raw call to a `verifier` address; no deployed contract has
   that call shape. Armada verifies in the pool's own context: `PrivacyPool.verify`
   (armada-poc `PrivacyPool.sol:506-542`) reads the key for the shape, builds the public inputs
   `[merkleRoot, boundParamsHash(boundParams), nullifiers…, commitments…]` and calls
   `Snark.verify` (`types/SnarkTypes.sol:25`, precompiles 0x06, 0x07, 0x08). armada-lean
   `docs/departures.md` §1: a key swap voids the pool theorems, so `PoolSol` fixes its keys in the
   constructor and has no setter. Needed in Charter: a constructor body that writes storage; file
   imports, to use armada-poc's `SnarkTypes.sol` and `PoolTypes.sol` as they are; a construct for
   `Snark.verify`. Needed in the pool: Armada's `Transaction` calldata shape (`PoolTypes.sol`),
   with the bound parameters hashed in the contract.
2. The rest of item 4: `Glue` (a decoder from `Bytes32` to armada-lean's `Term`, with the collision
   assumptions as named hypotheses) and the two bytecode theorems for each function (a decoder from
   EVM storage to `Storage`, as `armada-sol/ArmadaSol/Bytecode/FeePool/Decode.lean` does).
3. Item 5: deploy `out/PoolSol.sol` on armada-nitro's fixturenet with the production deploy, linked
   to the Poseidon contracts that armada-poc `scripts/deploy_privacy_pool.ts` deploys, and run one
   scenario per call with real proofs. The armada-nitro contracts are not a source (README, "Why").
