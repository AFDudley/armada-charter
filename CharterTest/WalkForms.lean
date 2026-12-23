/-
  A test of the literal-count loop, the literal-count fold, the storage-array read and write, and
  the conditional expression (Charter/Command.lean: `forRange`, `foldRange`, `arrRead`,
  `arrWrite`, the `?:` expression). The storage holds one four-element array. `fill` writes it
  with a loop and a conditional expression, `get` reads one element by a computed index and
  reverts when the index is out of range, and `total` folds the sum of the elements. `Walk.sol`
  is the printed Solidity.
-/
import Charter

open Charter

namespace CharterTest.WalkForms

namespace WalkTest

structure Storage where
  arr : FixedArray 4 UInt256

inductive Error where
  | outOfRange
  deriving DecidableEq

instance : Inhabited Storage := ⟨⟨default⟩⟩

end WalkTest

open WalkTest in
contract Walk storage Storage errors Error
  function fill {
    forRange i in 4 {
      arrWrite arr i := (i < 2 ? i : 7) outOfRange
    }
  }
  function get (k : UInt256) : UInt256 {
    let v : UInt256 ← arrRead arr k outOfRange
    return v
  }
  function total : UInt256 {
    foldRange acc : UInt256 := 0 for i in 4 {
      let v : UInt256 ← arrRead arr i outOfRange
      let sum : UInt256 ← addChecked acc v outOfRange
      yield sum
    }
    return acc
  }

open WalkTest

/-- The contract declares no immutables. -/
def im : Walk.Immutables := {}

/-- The call context: the test needs no particular caller, value or external behaviour. -/
def env₀ : Env :=
  { caller := default, value := default, self := default,
    ext := { tokenAccepts := fun _ _ => false, call := fun _ _ => none,
             library := fun _ _ => none, keccak := fun _ => default } }

/-- Whether a result is a success with exactly this return value. -/
def isOkValue {σ ε α : Type} [DecidableEq α] (r : Result σ ε α) (v : α) : Bool :=
  match r with
  | .ok a _ _ => decide (a = v)
  | .revert _ => false

/-- Whether a result is a revert with exactly this error. -/
def isRevertValue {σ ε α : Type} [DecidableEq ε] (r : Result σ ε α) (e : ε) : Bool :=
  match r with
  | .ok .. => false
  | .revert e' => decide (e' = e)

theorem exists_ok_of_isOkValue {σ ε α : Type} [DecidableEq α] {r : Result σ ε α} {v : α}
    (h : isOkValue r v = true) : ∃ s logs, r = .ok v s logs := by
  cases r with
  | ok a s logs =>
    simp only [isOkValue, decide_eq_true_eq] at h
    subst h
    exact ⟨s, logs, rfl⟩
  | revert e => simp [isOkValue] at h

theorem revert_of_isRevertValue {σ ε α : Type} [DecidableEq ε] {r : Result σ ε α} {e : ε}
    (h : isRevertValue r e = true) : r = .revert e := by
  cases r with
  | ok a s logs => simp [isRevertValue] at h
  | revert e' =>
    simp only [isRevertValue, decide_eq_true_eq] at h
    subst h
    rfl

theorem fill_then_get :
    ∃ s logs, ((Walk.fill im >>= fun _ => Walk.get im 3) :
        Contract WalkTest.Storage WalkTest.Error UInt256) env₀ default = .ok 7 s logs :=
  exists_ok_of_isOkValue (by decide +kernel)

theorem fill_then_total :
    ∃ s logs, ((Walk.fill im >>= fun _ => Walk.total im) :
        Contract WalkTest.Storage WalkTest.Error UInt256) env₀ default = .ok 15 s logs :=
  exists_ok_of_isOkValue (by decide +kernel)

theorem get_out_of_range :
    (Walk.get im 4 : Contract WalkTest.Storage WalkTest.Error UInt256) env₀ default
      = .revert WalkTest.Error.outOfRange :=
  revert_of_isRevertValue (by decide +kernel)

#guard (Walk.sol.print.splitOn "for (uint256").length > 1
#guard (Walk.sol.print.splitOn "?").length > 1

end CharterTest.WalkForms
