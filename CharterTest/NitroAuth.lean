/-
  A NitroAuth-like test contract: the EIP-1271/Nitro signer primitives — `hasCode`, `ecrecover`,
  and the non-reverting `tryStaticcallSelector` statement form (Charter/Contract.lean's
  `Contract.hasCode`/`Contract.ecrecover`/`Contract.tryStaticCallSelector`; Charter/Command.lean's
  `hasCode`/`ecrecover` RHS forms and the `let (ok : T, out : T) ← tryStaticcallSelector …`
  statement).
-/
import Charter

open Charter

namespace CharterTest.NitroAuthTest

namespace NitroAuthTypes

structure Storage where
  guardian : Address

inductive Error where
  | callFailed
  deriving DecidableEq

instance : Inhabited Storage := ⟨⟨default⟩⟩

end NitroAuthTypes

open NitroAuthTypes in
contract NitroAuthSol storage Storage errors Error
  function isContract (addr : Address) : Bool {
    let has : Bool ← hasCode addr
    return has
  }
  function recoverSigner (digest : Bytes32) (v : UIntN 8) (r : Bytes32) (s : Bytes32) : Address {
    let signer : Address ← ecrecover digest v r s
    return signer
  }
  function askGuardian (target : Address) (sel : Bytes4) : ByteArray {
    let (ok : Bool, out : ByteArray) ← tryStaticcallSelector target sel ()
    require ok callFailed
    return out
  }

open NitroAuthTypes

/-! ## The emitted Solidity -/

-- `hasCode`: `addr.code.length > 0`, `view`.
#guard (NitroAuthSol.sol.print.splitOn "addr.code.length > 0").length > 1
#guard (NitroAuthSol.sol.print.splitOn
  "function isContract(address addr) external view returns (bool)").length > 1

-- `ecrecover`: the plain Solidity global, `pure`.
#guard (NitroAuthSol.sol.print.splitOn "ecrecover(digest, v, r, s)").length > 1
#guard (NitroAuthSol.sol.print.splitOn
  "function recoverSigner(bytes32 digest, uint8 v, bytes32 r, bytes32 s) external pure returns (address)").length > 1

-- `tryStaticcallSelector`: a `staticcall` with no `if (!ok) revert` right after it — failure is
-- reported as a value, not a revert.
#guard (NitroAuthSol.sol.print.splitOn
  "(bool ok, bytes memory out) = target.staticcall(abi.encodeWithSelector(sel));").length > 1
#guard (NitroAuthSol.sol.print.splitOn
  "function askGuardian(address target, bytes4 sel) external view returns (bytes memory)").length > 1
#guard (NitroAuthSol.sol.print.splitOn
  "staticcall(abi.encodeWithSelector(sel));\n        if (!ok) revert").length == 1

/-! ## The Lean semantics -/

def im : NitroAuthSol.Immutables := {}

def guardianAddr : Address := Address.ofNat 0xA11CE

/-- The world reports contract code only at `guardianAddr`, and `ecrecover` always recovers it
(the signer every call context in this test agrees on). -/
def world₀ : World :=
  { tokenAccepts := fun _ _ => false, call := fun _ _ => none, library := fun _ _ => none,
    keccak := fun _ => default,
    hasCode := fun a => a == guardianAddr,
    ecrecover := fun _ _ _ _ => guardianAddr }

def env₀ : Env := { caller := default, value := default, self := default, ext := world₀ }

-- `hasCode` reports exactly the world's own hook, per address.
theorem isContract_guardian :
    (NitroAuthSol.isContract im guardianAddr : Contract Storage Error Bool) env₀ default
      = .ok true default [] := rfl

theorem isContract_other :
    (NitroAuthSol.isContract im (Address.ofNat 0xB0B) : Contract Storage Error Bool) env₀ default
      = .ok false default [] := rfl

-- `ecrecover` reports exactly the signer the world's hook recovers, for any digest/v/r/s.
theorem recoverSigner_eq (digest : Bytes32) (v : UIntN 8) (r s : Bytes32) :
    (NitroAuthSol.recoverSigner im digest v r s : Contract Storage Error Address) env₀ default
      = .ok guardianAddr default [] := rfl

-- The general construct lemmas (Charter/Contract.lean) agree.
example (addr : Address) (env : Env) (s : Storage) :
    (Contract.hasCode addr : Contract Storage Error Bool) env s = .ok (env.ext.hasCode addr) s [] :=
  Contract.hasCode_ok addr env s

example (digest : Bytes32) (v : UIntN 8) (r sig : Bytes32) (env : Env) (s : Storage) :
    (Contract.ecrecover digest v r sig : Contract Storage Error Address) env s
      = .ok (env.ext.ecrecover digest v r sig) s [] :=
  Contract.ecrecover_ok digest v r sig env s

/-! ## `tryStaticcallSelector`: non-reverting on both outcomes -/

def target₀ : Address := Address.ofNat 0xF00D
def sel₀ : Bytes4 := 0x12345678
def expectedOut : ByteArray := ByteArray.mk #[0xAB]

/-- The world answers only `target₀`'s own call, echoing back `expectedOut` unconditionally once
the target matches (an `Address` comparison reduces by `rfl`; the `data` argument, built by
`abiTuple`/`encodeWithSelector`, must not gate a world used in a `rfl` proof — see
`HubCustodian.lean`'s `hubWorldAccept`). -/
def echoWorld : World :=
  { tokenAccepts := fun _ _ => false,
    call := fun a _ => if a == target₀ then some expectedOut else none,
    library := fun _ _ => none, keccak := fun _ => default }

def envEcho : Env := { caller := default, value := default, self := default, ext := echoWorld }

-- When the target answers, `askGuardian` passes its own `require ok` and returns the output.
theorem askGuardian_ok :
    (NitroAuthSol.askGuardian im target₀ sel₀ : Contract Storage Error ByteArray) envEcho default
      = .ok expectedOut default [] := rfl

-- When the target is silent, the DSL's own `require ok` reverts — a choice this contract makes,
-- not something `tryStaticcallSelector` forces (the next theorem shows the construct itself
-- never reverts).
theorem askGuardian_reverts_when_target_silent :
    (NitroAuthSol.askGuardian im (Address.ofNat 0xDEAD) sel₀ : Contract Storage Error ByteArray)
      envEcho default
      = .revert Error.callFailed := rfl

-- The underlying construct (Charter/Contract.lean's `tryStaticCallSelector`) reports a failed
-- call as `(false, ByteArray.empty)`, with no revert.
theorem tryStaticCallSelector_reports_failure_without_reverting
    (target : Address) (sel : Bytes4) (args : ByteArray) (env : Env) (s : Storage)
    (h : env.ext.call target (Bytes4.toBytes sel ++ args) = none) :
    (Contract.tryStaticCallSelector target sel args : Contract Storage Error (Bool × ByteArray))
      env s = .ok (false, ByteArray.empty) s [] :=
  Contract.tryStaticCallSelector_none target sel args env s h

end CharterTest.NitroAuthTest
