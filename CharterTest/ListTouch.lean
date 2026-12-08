/-
  A test of two Charter DSL additions ported from armada-laconic-mono e4d663dcf6
  (Charter/Command.lean's `list[...]` charter_expr and `touch` charter_stmt):

  - `list[x, ...]` builds a genuine Solidity dynamic memory array (`T[] memory xs = new
    T[](n); xs[0] = x; …`) from scalar arguments, needed where a fixed-size array literal does
    not implicitly convert to `T[]` (e.g. an event field declared `List T`).
  - `touch <expr>` is the Solidity `(e);` idiom for an ABI-required but intentionally unused
    parameter: it reads the parameter (so Lean's unused-variable linter is satisfied too)
    without emitting any further code.
-/
import Charter

open Charter

namespace CharterTest.ListTouchTest

namespace ListTouchTypes

structure Storage where
  dummy : UInt256

inductive Error where
  | bad
  deriving DecidableEq

instance : Inhabited Storage := ⟨⟨default⟩⟩

end ListTouchTypes

open ListTouchTypes in
contract ListTouchSol storage Storage errors Error
  event Shield (leaves : List Bytes32)
  function shield (integrator : Address) (a : Bytes32) (b : Bytes32) {
    touch integrator
    let leaves : (List Bytes32) ← list[a, b]
    emit Shield(leaves)
  }

open ListTouchTypes

def im : ListTouchSol.Immutables := {}

/-! ## The emitted Solidity -/

-- `list[a, b]` emits a genuine dynamic array: `new bytes32[](2)` followed by per-element
-- assignment, not a fixed-size literal (which would not implicitly convert to `bytes32[]`).
#guard (ListTouchSol.sol.print.splitOn "new bytes32[](2)").length > 1
#guard (ListTouchSol.sol.print.splitOn "leaves[0] = a;").length > 1
#guard (ListTouchSol.sol.print.splitOn "leaves[1] = b;").length > 1

-- The event signature carries the dynamic array type.
#guard (ListTouchSol.sol.print.splitOn "event Shield(bytes32[] leaves);").length > 1

-- `touch integrator` compiles to a bare expression statement reading the parameter, the
-- standard Solidity idiom for an intentionally-unused ABI parameter.
#guard (ListTouchSol.sol.print.splitOn "integrator;").length > 1

/-! ## The Lean semantics -/

def a₀ : Bytes32 := Bytes32.ofNat 0xA
def b₀ : Bytes32 := Bytes32.ofNat 0xB
def integrator₀ : Address := Address.ofNat 0xC0FFEE

def world₀ : World :=
  { tokenAccepts := fun _ _ => true, call := fun _ _ => none,
    library := fun _ _ => none, keccak := fun _ => default }

def env₀ : Env := { caller := default, value := default, self := default, ext := world₀ }

-- `touch` is semantically a no-op: `shield` emits exactly the `Shield` event over `[a₀, b₀]`
-- regardless of which `integrator` value is passed.
theorem shield_emits_leaves :
    (ListTouchSol.shield im integrator₀ a₀ b₀ :
        Contract ListTouchTypes.Storage ListTouchTypes.Error Unit) env₀ default
      = .ok () default [⟨[], Charter.abiTuple [AbiType.part [a₀, b₀]]⟩] := rfl

theorem shield_ignores_integrator :
    (ListTouchSol.shield im integrator₀ a₀ b₀ :
        Contract ListTouchTypes.Storage ListTouchTypes.Error Unit) env₀ default
      = (ListTouchSol.shield im default a₀ b₀ :
          Contract ListTouchTypes.Storage ListTouchTypes.Error Unit) env₀ default := rfl

end CharterTest.ListTouchTest
