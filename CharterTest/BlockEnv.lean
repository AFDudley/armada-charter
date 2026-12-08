/-
  A test of `chainId`/`timestamp`/`gasPrice` (Charter/Contract.lean: the `Env` fields and the
  three constructs, `chainId_ok`/`timestamp_ok`/`gasPrice_ok`) and their DSL forms
  (Charter/Command.lean's `chainId`/`timestamp`/`gasPrice` right-hand sides): they print Solidity
  `block.chainid`/`block.timestamp`/`tx.gasprice`, and a function that reads one gives back
  exactly the `Env` field it reads (`current_chainId`, `current_timestamp`, `current_gasPrice`).
-/
import Charter

open Charter

namespace CharterTest.BlockEnvTest

namespace BlockEnvTestTypes

structure Storage where
  dummy : UInt256

inductive Error where
  | bad

instance : Inhabited Storage := ⟨⟨default⟩⟩

end BlockEnvTestTypes

open BlockEnvTestTypes in
contract BlockEnvSol storage Storage errors Error
  function currentChainId : UInt256 {
    let c : UInt256 ← chainId
    return c
  }
  function currentTimestamp : UInt256 {
    let t : UInt256 ← timestamp
    return t
  }
  function currentGasPrice : UInt256 {
    let g : UInt256 ← gasPrice
    return g
  }

open BlockEnvTestTypes

/-- The call context: `chainId`, `timestamp` and `gasPrice` are the only fields this test
varies. -/
def env₁ : Env :=
  { caller := default, value := default, self := default,
    ext := { tokenAccepts := fun _ _ => false, call := fun _ _ => none,
             library := fun _ _ => none, keccak := fun _ => default },
    chainId := 1337, timestamp := 42, gasPrice := 7 }

def im : BlockEnvSol.Immutables := {}

-- The direct construct lemmas (Charter/Contract.lean).
example (env : Env) (s : Storage) :
    (Contract.chainId : Contract Storage Error UInt256) env s = .ok env.chainId s [] :=
  Contract.chainId_ok env s

example (env : Env) (s : Storage) :
    (Contract.timestamp : Contract Storage Error UInt256) env s = .ok env.timestamp s [] :=
  Contract.timestamp_ok env s

example (env : Env) (s : Storage) :
    (Contract.gasPrice : Contract Storage Error UInt256) env s = .ok env.gasPrice s [] :=
  Contract.gasPrice_ok env s

-- A function built from the DSL's `chainId`/`timestamp`/`gasPrice` right-hand sides gives back
-- the `Env` field it reads.
theorem current_chainId :
    (BlockEnvSol.currentChainId im : Contract Storage Error UInt256) env₁ default
      = .ok 1337 default [] := rfl

theorem current_timestamp :
    (BlockEnvSol.currentTimestamp im : Contract Storage Error UInt256) env₁ default
      = .ok 42 default [] := rfl

theorem current_gasPrice :
    (BlockEnvSol.currentGasPrice im : Contract Storage Error UInt256) env₁ default
      = .ok 7 default [] := rfl

#guard (BlockEnvSol.sol.print.splitOn "block.chainid").length > 1
#guard (BlockEnvSol.sol.print.splitOn "block.timestamp").length > 1
#guard (BlockEnvSol.sol.print.splitOn "tx.gasprice").length > 1

end CharterTest.BlockEnvTest
