/-
  A realistic Nitro-shaped test contract exercising the five EVM/ABI constructs
  `labbook/2026-12-09-charter-full-dsl-and-nitro-scope.md` names as missing before full Nitro
  parity, each backed by a general (non-Nitro-specific) addition to `Charter/Contract.lean`,
  `Charter/Sol.lean` and `Charter/Command.lean`:

  1. **Nested dynamic struct arrays**: `SingleAssetExit { asset; assetMetadata; allocations :
     List Allocation }` inside `List SingleAssetExit` (armada-nitro
     `lib/exit-format/contracts/ExitFormat.sol`'s own shape, simplified per the task's exact
     field list). Backed by `Charter.abiFieldAt`/`Charter.decodeAbiElems` and real `decode` for
     `ByteArray`/`List α` (`Charter/Contract.lean`); `exitHash` below is `keccak256(abi.encode(..))`
     of such a nested value, using only the existing `encode(...)`/`keccak` DSL forms.
  2. **`abi.decode` on dynamic `bytes`**: `GuaranteeMetadata`, decoded from `VariablePart`-style
     `appData` bytes via the existing `decode` construct (`Charter.Contract.decode`), with an
     explicit revert label and the new `Contract.decode_ok`/`decode_revert` lemmas.
  3. **`IForceMoveApp.stateIsSupported`-shaped external `staticcall`**: `checkSupported` calls
     `target` with a selector-encoded `(FixedPart, RecoveredVariablePart)` via the existing
     `tryStaticcallSelector` (never reverts) and the existing `decode` construct (now able to
     decode a leading `bool` out of a longer return buffer — `wordValue`/`bytes4Value` loosened
     to tolerate trailing bytes, the general fix this needed), checking `ok` before trusting
     `supported`: no `fallback()` dispatch anywhere.
  4. **`SignedVariablePart` → `signedBy` bitmask**: `recoverSignedBy` folds `Charter.Contract.
     isAuthorizedBy` (new: EIP-1271-or-ECDSA authorization, built only from the existing
     `ecrecover`/`hasCode`/`tryStaticCallSelector` world hooks) over `sigs`/`participants`,
     combining bits with the new `pow2`/`bitOr`/`loopIndex` DSL expression forms — a `uint256`
     matching `INitroTypes.RecoveredVariablePart.signedBy`, not legacy `whoSignedWhat`.
  5. **`Option`/sum-type edge parsing**: `optionOfZero` parses a raw ABI scalar into a real
     `Option α` once, at the edge (design record `2026-11-24-pool-for-nitro.md` §2.3/D-b);
     `Option T` erases to `T` in the emitted Solidity (`Command.lean`'s `solType`), so no tagged
     field reaches the contract body. `ChannelMode` is the companion closed sum type (a nullary
     Lean inductive — already a Solidity `enum` via the pre-existing `solType` mechanism).
-/
import Charter

open Charter

namespace CharterTest.NitroParity

namespace NitroParityTypes

/-- `armada-nitro` `ExitFormat.Allocation`, the task's exact field list. -/
structure Allocation where
  destination : Bytes32
  amount : UInt256
  allocationType : UIntN 8
  metadata : ByteArray
  deriving DecidableEq

/-- `armada-nitro` `ExitFormat.SingleAssetExit`, with `assetMetadata` simplified to a plain
`bytes` (the task's exact field list), nesting `List Allocation`. -/
structure SingleAssetExit where
  asset : Address
  assetMetadata : ByteArray
  allocations : List Allocation
  deriving DecidableEq

/-- `INitroTypes.VariablePart`. -/
structure VariablePart where
  outcome : List SingleAssetExit
  appData : ByteArray
  turnNum : UInt256
  isFinal : Bool
  deriving DecidableEq

/-- `INitroTypes.FixedPart`. -/
structure FixedPart where
  participants : List Address
  channelNonce : UInt256
  appDefinition : Address
  challengeDuration : UInt256
  deriving DecidableEq

/-- `INitroTypes.RecoveredVariablePart`: `signedBy` is the bitmask `recoverSignedBy` below
produces, not a signature list. -/
structure RecoveredVariablePart where
  variablePart : VariablePart
  signedBy : UInt256
  deriving DecidableEq

/-- One signature over a state hash, carrying its own EIP-1271 call bytes (`sigBytes`): this
shallow model does not fix one `abi.encodePacked(r, s, v)` convention, so the caller supplies
whatever bytes its own `isValidSignature` implementation expects (design record: `Contract.
isAuthorizedBy`'s own doc comment). -/
structure ChannelSignature where
  v : UIntN 8
  r : Bytes32
  s : Bytes32
  sigBytes : ByteArray
  deriving DecidableEq

/-- The decoded shape of a guarantee's `appData` bytes (task: "`GuaranteeMetadata`/`appData`"),
entirely static (three words) — contrasts with `Allocation`/`SingleAssetExit` above, which are
dynamic, so both `decode` paths (`abiFieldAt false ..`/`abiFieldAt true ..`) are exercised. -/
structure GuaranteeMetadata where
  left : Bytes32
  right : Bytes32
  amount : UInt256
  deriving DecidableEq

/-- A closed sum type (requirement 5's second half): a nullary-constructor Lean inductive, the
pre-existing `solType` mechanism's own route to a Solidity `enum` — no new Charter plumbing. -/
inductive ChannelMode where
  | openMode | challengeMode | finalizedMode
  deriving DecidableEq

instance : AbiType Allocation where
  solidityName := "Allocation"
  dynamic := true
  encode a := abiTuple [AbiType.part a.destination, AbiType.part a.amount,
    AbiType.part a.allocationType, AbiType.part a.metadata]
  decode b := do
    let destination ← (abiFieldAt false 0 b).bind AbiType.decode
    let amount ← (abiFieldAt false 32 b).bind AbiType.decode
    let allocationType ← (abiFieldAt false 64 b).bind AbiType.decode
    let metadata ← (abiFieldAt true 96 b).bind AbiType.decode
    some ⟨destination, amount, allocationType, metadata⟩

instance : AbiType SingleAssetExit where
  solidityName := "SingleAssetExit"
  dynamic := true
  encode se := abiTuple [AbiType.part se.asset, AbiType.part se.assetMetadata,
    AbiType.part se.allocations]
  decode b := do
    let asset ← (abiFieldAt false 0 b).bind AbiType.decode
    let assetMetadata ← (abiFieldAt true 32 b).bind AbiType.decode
    let allocations ← (abiFieldAt true 64 b).bind AbiType.decode
    some ⟨asset, assetMetadata, allocations⟩

instance : AbiType VariablePart where
  solidityName := "VariablePart"
  dynamic := true
  encode vp := abiTuple [AbiType.part vp.outcome, AbiType.part vp.appData,
    AbiType.part vp.turnNum, AbiType.part vp.isFinal]
  decode b := do
    let outcome ← (abiFieldAt true 0 b).bind AbiType.decode
    let appData ← (abiFieldAt true 32 b).bind AbiType.decode
    let turnNum ← (abiFieldAt false 64 b).bind AbiType.decode
    let isFinal ← (abiFieldAt false 96 b).bind AbiType.decode
    some ⟨outcome, appData, turnNum, isFinal⟩

instance : AbiType FixedPart where
  solidityName := "FixedPart"
  dynamic := true
  encode fp := abiTuple [AbiType.part fp.participants, AbiType.part fp.channelNonce,
    AbiType.part fp.appDefinition, AbiType.part fp.challengeDuration]
  decode b := do
    let participants ← (abiFieldAt true 0 b).bind AbiType.decode
    let channelNonce ← (abiFieldAt false 32 b).bind AbiType.decode
    let appDefinition ← (abiFieldAt false 64 b).bind AbiType.decode
    let challengeDuration ← (abiFieldAt false 96 b).bind AbiType.decode
    some ⟨participants, channelNonce, appDefinition, challengeDuration⟩

instance : AbiType RecoveredVariablePart where
  solidityName := "RecoveredVariablePart"
  dynamic := true
  encode rvp := abiTuple [AbiType.part rvp.variablePart, AbiType.part rvp.signedBy]
  decode b := do
    let variablePart ← (abiFieldAt true 0 b).bind AbiType.decode
    let signedBy ← (abiFieldAt false 32 b).bind AbiType.decode
    some ⟨variablePart, signedBy⟩

instance : AbiType ChannelSignature where
  solidityName := "ChannelSignature"
  dynamic := true
  encode cs := abiTuple [AbiType.part cs.v, AbiType.part cs.r, AbiType.part cs.s,
    AbiType.part cs.sigBytes]
  decode b := do
    let v ← (abiFieldAt false 0 b).bind AbiType.decode
    let r ← (abiFieldAt false 32 b).bind AbiType.decode
    let s ← (abiFieldAt false 64 b).bind AbiType.decode
    let sigBytes ← (abiFieldAt true 96 b).bind AbiType.decode
    some ⟨v, r, s, sigBytes⟩

instance : AbiType GuaranteeMetadata where
  solidityName := "GuaranteeMetadata"
  encode g := abiTuple [AbiType.part g.left, AbiType.part g.right, AbiType.part g.amount]
  decode b := do
    let left ← (abiFieldAt false 0 b).bind AbiType.decode
    let right ← (abiFieldAt false 32 b).bind AbiType.decode
    let amount ← (abiFieldAt false 64 b).bind AbiType.decode
    some ⟨left, right, amount⟩

structure Storage where
  mode : ChannelMode
  deriving DecidableEq

instance : Inhabited ChannelMode := ⟨.openMode⟩
instance : Inhabited Storage := ⟨⟨default⟩⟩

inductive Error where
  | malformed | tooMany
  deriving DecidableEq

end NitroParityTypes

open NitroParityTypes in
contract NitroParitySol storage Storage errors Error
  -- 1. Nested dynamic struct arrays: `keccak256(abi.encode(exits))` of a `List SingleAssetExit`.
  function exitHash (exits : List SingleAssetExit) : Bytes32 {
    let h : Bytes32 ← keccak encode(exits)
    return h
  }

  -- 2. `abi.decode` of dynamic `bytes` into a typed struct, with an explicit revert label.
  function decodeGuarantee (raw : ByteArray) : Bytes32 {
    let g : GuaranteeMetadata ← decode raw malformed
    return g.left
  }

  -- 3. `IForceMoveApp.stateIsSupported`-shaped external staticcall: `tryStaticcallSelector`
  -- (never reverts) + `decode` of the leading `bool`, checked only when the call itself
  -- succeeded.
  function checkSupported (target : Address) (sel : Bytes4) (fixedPart : FixedPart)
      (candidate : RecoveredVariablePart) : Bool {
    let (ok : Bool, out : ByteArray) ← tryStaticcallSelector target sel (fixedPart, candidate)
    if ok {
      let supported : Bool ← decode out malformed
      return supported
    } else {
      return false
    }
  }

  -- 4. `SignedVariablePart` → `RecoveredVariablePart.signedBy` bitmask recovery.
  function recoverSignedBy (digest : Bytes32) (participants : List Address)
      (sigs : List ChannelSignature) (isValidSel : Bytes4) (magic : Bytes4) : UInt256 {
    fold signedBy : UInt256 := 0 for sig : ChannelSignature in sigs bound 8 tooMany {
      fold matched : UInt256 := 0 for p : Address in participants bound 8 tooMany {
        let authed : Bool ← isAuthorizedBy digest sig.v sig.r sig.s p isValidSel magic sig.sigBytes
        let bit : UInt256 ← value (authed ? pow2(loopIndex p) : 0)
        let next : UInt256 ← value bitOr(matched, bit)
        yield next
      }
      let combined : UInt256 ← value bitOr(signedBy, matched)
      yield combined
    }
    return signedBy
  }

  -- 5. `Option`/sum-type edge parsing: `appDefinition`-style zero-means-absent address, parsed
  -- once into `Option Address`; the emitted Solidity keeps the plain `address` parameter (no
  -- tagged-untyped payload downstream).
  function isRedirectSet (raw : Address) : Bool {
    let redirect : (Option Address) ← optionOfZero raw
    let present : Bool ← value isSome(redirect)
    return present
  }
  function resolveRedirect (raw : Address) : Address {
    let redirect : (Option Address) ← optionOfZero raw
    let resolved : Address ← value optionGetZero(redirect)
    return resolved
  }

  -- 5 (closed sum type half): a storage-backed enum read, printed as a Solidity `enum`.
  function channelMode : ChannelMode {
    let m : ChannelMode ← read mode
    return m
  }

open NitroParityTypes

/-! ## The emitted Solidity -/

-- Requirement 1: `SingleAssetExit`/`Allocation` are real Solidity structs with a nested dynamic
-- array field, and `exitHash` emits `keccak256(abi.encode(..))`.
#guard (NitroParitySol.sol.print.splitOn "struct SingleAssetExit").length > 1
#guard (NitroParitySol.sol.print.splitOn "Allocation[] allocations").length > 1
#guard (NitroParitySol.sol.print.splitOn "keccak256(abi.encode(exits))").length > 1

-- Requirement 2: `abi.decode` of dynamic `bytes` into the typed struct.
#guard (NitroParitySol.sol.print.splitOn "abi.decode(raw, (GuaranteeMetadata))").length > 1

-- Requirement 3: a plain `staticcall` with no `if (!ok) revert` right after it (the
-- non-reverting pattern), and a leading-field `abi.decode` of its output.
#guard (NitroParitySol.sol.print.splitOn
  "staticcall(abi.encodeWithSelector(sel, fixedPart, candidate));").length > 1
#guard (NitroParitySol.sol.print.splitOn "abi.decode(out, (bool))").length > 1
#guard (NitroParitySol.sol.print.splitOn "function fallback").length == 1

-- Requirement 4: `ecrecover`, the EIP-1271 staticcall, and the bitmask combine, all present.
#guard (NitroParitySol.sol.print.splitOn "ecrecover(digest, sig.v, sig.r, sig.s)").length > 1
#guard (NitroParitySol.sol.print.splitOn "uint256(1) <<").length > 1
#guard (NitroParitySol.sol.print.splitOn " | ").length > 1

-- Requirement 5: `Option Address` erases to a plain `address` parameter (no extra tag field),
-- and the closed sum type prints as a Solidity `enum`.
#guard (NitroParitySol.sol.print.splitOn
  "function isRedirectSet(address raw) external pure returns (bool)").length > 1
#guard (NitroParitySol.sol.print.splitOn
  "enum ChannelMode { openMode, challengeMode, finalizedMode }").length > 1

/-! ## The Lean semantics -/

def im : NitroParitySol.Immutables := {}

def world₀ : World :=
  { tokenAccepts := fun _ _ => false, call := fun _ _ => none, library := fun _ _ => none,
    keccak := fun _ => default }

def env₀ : Env := { caller := default, value := default, self := default, ext := world₀ }

/-! ### 1. Nested dynamic struct arrays round-trip through `encode`/`decode` -/

def allocation₀ : Allocation :=
  ⟨⟨1⟩, 1000, 0, ByteArray.mk #[0xca, 0xfe]⟩

def exit₀ : SingleAssetExit :=
  ⟨Address.ofNat 0xA11CE, ByteArray.mk #[0x01], [allocation₀, allocation₀]⟩

-- A single `Allocation` round-trips through its ABI encoding.
example : AbiType.decode (AbiType.encode allocation₀) = some allocation₀ := by decide +kernel

-- A `SingleAssetExit` with a nested `List Allocation` round-trips.
example : AbiType.decode (AbiType.encode exit₀) = some exit₀ := by decide +kernel

-- A `List SingleAssetExit` — the doubly-nested dynamic array the task names — round-trips.
example : AbiType.decode (AbiType.encode [exit₀]) = some [exit₀] := by decide +kernel

-- `exitHash` computes `keccak256` of exactly the nested value's own ABI encoding.
theorem exitHash_eq :
    (NitroParitySol.exitHash im [exit₀] : Contract Storage Error Bytes32) env₀ default
      = .ok (env₀.ext.keccak (abiTuple [AbiType.part [exit₀]])) default [] := by
  decide +kernel

/-! ### 2. `abi.decode` on dynamic `bytes`, with an explicit revert on malformed input -/

def guarantee₀ : GuaranteeMetadata := ⟨⟨1⟩, ⟨2⟩, 500⟩

theorem decodeGuarantee_ok :
    (NitroParitySol.decodeGuarantee im (AbiType.encode guarantee₀) :
        Contract Storage Error Bytes32) env₀ default
      = .ok guarantee₀.left default [] := by decide +kernel

-- The general `decode` construct lemma (Charter/Contract.lean), applied directly.
example :
    (Contract.decode (α := GuaranteeMetadata) (AbiType.encode guarantee₀) Error.malformed :
        Contract Storage Error GuaranteeMetadata) env₀ default = .ok guarantee₀ default [] :=
  Contract.decode_ok _ _ _ env₀ default (by decide +kernel)

-- Fewer than 96 bytes cannot hold three words: `decode` reverts with the explicit label.
theorem decodeGuarantee_malformed :
    (NitroParitySol.decodeGuarantee im (ByteArray.mk #[1, 2, 3]) :
        Contract Storage Error Bytes32) env₀ default
      = .revert Error.malformed := by decide +kernel

/-! ### 3. The external `staticcall`, checked only on success -/

def target₀ : Address := Address.ofNat 0xF00D
def sel₀ : Bytes4 := 0x12345678
def fixedPart₀ : FixedPart := ⟨[Address.ofNat 1, Address.ofNat 2], 7, target₀, 100⟩
def recovered₀ : RecoveredVariablePart :=
  ⟨⟨[], ByteArray.empty, 0, true⟩, 0⟩

/-- A world that answers `target₀`'s call with `(true, "")`, built from the existing `Bool`
encoder alone (the leading field `decode` reads). -/
def supportedWorld : World :=
  { tokenAccepts := fun _ _ => false,
    call := fun a _ => if a == target₀ then some (AbiType.encode true) else none,
    library := fun _ _ => none, keccak := fun _ => default }

def envSupported : Env := { caller := default, value := default, self := default, ext := supportedWorld }

theorem checkSupported_ok :
    (NitroParitySol.checkSupported im target₀ sel₀ fixedPart₀ recovered₀ :
        Contract Storage Error Bool) envSupported default
      = .ok true default [] := by decide +kernel

-- A target that never answers: `tryStaticcallSelector` itself never reverts, and the function
-- returns `false` without ever reaching `decode` (the `if ok { .. } else { .. }` guard).
theorem checkSupported_no_answer :
    (NitroParitySol.checkSupported im (Address.ofNat 0xDEAD) sel₀ fixedPart₀ recovered₀ :
        Contract Storage Error Bool) envSupported default
      = .ok false default [] := by decide +kernel

/-! ### 4. `signedBy` bitmask recovery -/

def digest₀ : Bytes32 := ⟨42⟩
def participant₀ : Address := Address.ofNat 0xA11CE
def participant₁ : Address := Address.ofNat 0xB0B
def eip1271Sel : Bytes4 := 0x1626ba7e
def eip1271Magic : Bytes4 := 0x1626ba7e

/-- `ecrecover` always recovers `participant₀`: the one signature in `sigs` below authorizes
exactly participant index 0, giving `signedBy = 1` (bit 0 set, bit 1 clear). -/
def recoverWorld : World :=
  { tokenAccepts := fun _ _ => false, call := fun _ _ => none, library := fun _ _ => none,
    keccak := fun _ => default, ecrecover := fun _ _ _ _ => participant₀ }

def envRecover : Env := { caller := default, value := default, self := default, ext := recoverWorld }

def sig₀ : ChannelSignature := ⟨27, ⟨1⟩, ⟨2⟩, ByteArray.empty⟩

theorem recoverSignedBy_bit0 :
    (NitroParitySol.recoverSignedBy im digest₀ [participant₀, participant₁] [sig₀]
        eip1271Sel eip1271Magic : Contract Storage Error UInt256) envRecover default
      = .ok 1 default [] := by decide +kernel

-- The general `isAuthorizedBy` construct lemma: ECDSA match alone decides the result, whatever
-- the EIP-1271 world hooks are.
theorem isAuthorizedBy_ecdsa_match (digest : Bytes32) (v : UIntN 8) (r sig : Bytes32)
    (candidate : Address) (sel magic : Bytes4) (sigBytes : ByteArray) (env : Env) (s : Storage)
    (h : env.ext.ecrecover digest v r sig = candidate) :
    (Contract.isAuthorizedBy digest v r sig candidate sel magic sigBytes :
        Contract Storage Error Bool) env s = .ok true s [] := by
  rw [Contract.isAuthorizedBy_eq, h]; simp

/-! ### 5. `Option` edge parsing -/

theorem isRedirectSet_zero :
    (NitroParitySol.isRedirectSet im (Address.ofNat 0) : Contract Storage Error Bool) env₀ default
      = .ok false default [] := by decide +kernel

theorem isRedirectSet_nonzero :
    (NitroParitySol.isRedirectSet im target₀ : Contract Storage Error Bool) env₀ default
      = .ok true default [] := by decide +kernel

-- `optionGetZero` round-trips the raw value exactly, whether or not it was the zero sentinel.
theorem resolveRedirect_zero :
    (NitroParitySol.resolveRedirect im (Address.ofNat 0) : Contract Storage Error Address)
      env₀ default = .ok (Address.ofNat 0) default [] := by decide +kernel

theorem resolveRedirect_nonzero :
    (NitroParitySol.resolveRedirect im target₀ : Contract Storage Error Address) env₀ default
      = .ok target₀ default [] := by decide +kernel

-- The general round-trip property (Charter/Contract.lean's `optionOfZero_getD_eq`), applied
-- here: `optionOfZero`'s erasure recovers the raw value exactly, whatever it was.
example (raw : Address) :
    (if raw = default then (none : Option Address) else some raw).getD default = raw :=
  Contract.optionOfZero_getD_eq raw

-- The closed sum type: a storage-backed enum read.
theorem channelMode_ok :
    (NitroParitySol.channelMode im : Contract Storage Error ChannelMode) env₀ ⟨.challengeMode⟩
      = .ok .challengeMode ⟨.challengeMode⟩ [] := rfl

end CharterTest.NitroParity
