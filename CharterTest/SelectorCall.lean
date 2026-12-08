/-
  A test of selector-prefixed external calls (Charter/Contract.lean's `Contract.callSelector`/
  `Contract.staticCallSelector`, Charter/Command.lean's `callSelector`/`staticcallSelector`
  right-hand sides and the `selector(n)` expression): the standard Solidity inter-contract call
  form `target.call(abi.encodeWithSelector(bytes4(sel), args))` /
  `target.staticcall(abi.encodeWithSelector(bytes4(sel), args))`, with zero `fallback()` tag
  dispatch. The raw, unprefixed `call`/`staticcall` forms (Charter/Command.lean's `callR`/
  `staticR`) keep working unchanged, for a BN254 precompile's own calling convention.
-/
import Charter

open Charter

namespace CharterTest.SelectorCallTest

namespace SelectorCallTypes

structure Storage where
  dummy : UInt256

inductive Error where
  | bad
  deriving DecidableEq

instance : Inhabited Storage := ⟨⟨default⟩⟩

end SelectorCallTypes

open SelectorCallTypes in
contract SelectorSol storage Storage errors Error
  function doTransfer (token : Address) (to : Address) (amount : UInt256) : ByteArray {
    let out : ByteArray ← callSelector token selector(0xa9059cbb) (to, amount) bad
    return out
  }
  function readBalance (token : Address) (who : Address) : ByteArray {
    let out : ByteArray ← staticcallSelector token selector(0x70a08231) (who) bad
    return out
  }
  function precompileAdd (x : UInt256) (y : UInt256) : ByteArray {
    let out : ByteArray ← staticcall addressLit(6) encode(x, y) bad
    return out
  }

open SelectorCallTypes

def im : SelectorSol.Immutables := {}

/-! ## The emitted Solidity -/

-- `callSelector`/`staticcallSelector` emit `abi.encodeWithSelector(bytes4(0x…), args…)`, with
-- the hex-literal selector, not raw ABI-encoded args.
#guard (SelectorSol.sol.print.splitOn "abi.encodeWithSelector(bytes4(0xa9059cbb), to, amount)").length > 1
#guard (SelectorSol.sol.print.splitOn "abi.encodeWithSelector(bytes4(0x70a08231), who)").length > 1
#guard (SelectorSol.sol.print.splitOn ".call(abi.encodeWithSelector(").length > 1
#guard (SelectorSol.sol.print.splitOn ".staticcall(abi.encodeWithSelector(").length > 1

-- The raw precompile `staticcall` keeps its own, unprefixed form (no `abi.encodeWithSelector`,
-- no selector): `x.staticcall(abi.encode(...))` reaching the BN254 precompile at `0x6` directly.
#guard (SelectorSol.sol.print.splitOn "address(6).staticcall(abi.encode(x, y))").length > 1

-- Zero `fallback()` tag dispatch anywhere in the emitted file.
#guard (SelectorSol.sol.print.splitOn "fallback").length == 1

/-! ## The Lean semantics: the exact bytes `World.call` sees -/

def tokenAddr : Address := Address.ofNat 0xBEEF
def to₀ : Address := Address.ofNat 0xAAAA
def amount₀ : UInt256 := 1000
def who₀ : Address := Address.ofNat 0xCCCC

/-- The world echoes back whatever bytes it is called with, so a proof that the result is
`.ok data` is a proof that `data` is exactly what `World.call` received. -/
def echoWorld : World :=
  { tokenAccepts := fun _ _ => false, call := fun _ data => some data,
    library := fun _ _ => none, keccak := fun _ => default }

def env₁ : Env :=
  { caller := default, value := default, self := default, ext := echoWorld }

-- `callSelector` passes `Bytes4.toBytes sel ++ args` — the selector's 4 raw bytes, then the
-- ABI encoding of the arguments — not the args alone.
theorem doTransfer_passes_selector_prefix :
    (SelectorSol.doTransfer im tokenAddr to₀ amount₀ :
        Contract SelectorCallTypes.Storage SelectorCallTypes.Error ByteArray) env₁ default
      = .ok (Bytes4.toBytes (0xa9059cbb : Bytes4) ++ abiTuple [AbiType.part to₀, AbiType.part amount₀])
          default [] := rfl

-- `staticcallSelector` does the same.
theorem readBalance_passes_selector_prefix :
    (SelectorSol.readBalance im tokenAddr who₀ :
        Contract SelectorCallTypes.Storage SelectorCallTypes.Error ByteArray) env₁ default
      = .ok (Bytes4.toBytes (0x70a08231 : Bytes4) ++ abiTuple [AbiType.part who₀]) default [] := rfl

-- The general construct lemmas (Charter/Contract.lean) agree.
example (target : Address) (sel : Bytes4) (args out : ByteArray) (e : Error) (env : Env) (s : Storage)
    (h : env.ext.call target (Bytes4.toBytes sel ++ args) = some out) :
    (Contract.callSelector target sel args e : Contract Storage Error ByteArray) env s
      = .ok out s [] :=
  Contract.callSelector_ok target sel args out e env s h

example (target : Address) (sel : Bytes4) (args out : ByteArray) (e : Error) (env : Env) (s : Storage)
    (h : env.ext.call target (Bytes4.toBytes sel ++ args) = some out) :
    (Contract.staticCallSelector target sel args e : Contract Storage Error ByteArray) env s
      = .ok out s [] :=
  Contract.staticCallSelector_ok target sel args out e env s h

end CharterTest.SelectorCallTest
