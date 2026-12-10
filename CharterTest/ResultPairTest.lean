/-
  A test of `Expr.strLit`/`Stmt.retMulti` and the `returns (T1, T2)` function-result form
  (Charter/Command.lean's `strE`/`retPairS`/`charter_result`, Charter/Sol.lean's `Expr.strLit`/
  `Stmt.retMulti`/`Function.results`) — the exact ABI shape `IForceMoveApp.stateIsSupported`
  needs (`(bool, string memory)`), matching armada-laconic `16ecadc9b4` ("Charter DSL additions
  — Expr.strLit/Stmt.retMulti and a (T1,T2) `charter_result` category"). Zero `sorry`.
-/
import Charter
open Charter

namespace CharterTest.ResultPairTest

structure Storage where
  flag : Bool

instance : Inhabited Storage := ⟨⟨false⟩⟩

inductive Error where
  | bad
  deriving DecidableEq

/-! ## `checkSupported`: a `(bool, string)` result, the second component a Solidity string
literal chosen by a ternary over the first — exercising `returns (T1, T2)`, `Expr.strLit` and
`Stmt.retMulti` together in one function. -/
contract ResultPairSol storage Storage errors Error
  function checkSupported (ok : Bool) : (Bool, String) {
    return (ok, (ok ? "" : "not supported"))
  }

/-! ## The Lean semantics: a plain `rfl`, no monadic store touched -/

def im : ResultPairSol.Immutables := {}

theorem checkSupported_true (env : Env) (s : Storage) :
    (ResultPairSol.checkSupported im true : Contract Storage Error (Bool × String)) env s
      = .ok (true, "") s [] := rfl

theorem checkSupported_false (env : Env) (s : Storage) :
    (ResultPairSol.checkSupported im false : Contract Storage Error (Bool × String)) env s
      = .ok (false, "not supported") s [] := rfl

/-! ## The emitted Solidity: the `(bool, string memory)` return and the `return (…, …);` form -/

#guard (ResultPairSol.sol.print.splitOn
  "function checkSupported(bool ok) external pure returns (bool, string memory)").length > 1
#guard (ResultPairSol.sol.print.splitOn
  "return (ok, (ok ? \"\" : \"not supported\"));").length > 1

end CharterTest.ResultPairTest
