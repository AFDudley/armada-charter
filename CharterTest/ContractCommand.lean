/-
  A test of the `contract` command (Charter/Command.lean): one contract that uses every statement
  form. The module builds only when the command accepts each form, and the examples at the end fail
  when a generated definition has a different type. The Solidity text is `DemoSol.sol.print`.
-/
import Charter
open Charter

namespace Demo

structure Note where
  npk : Bytes32
  token : Address
  value : UInt120

structure Ratio where
  num : UInt128
  den : UInt128

/-- A point; the command emits its struct, and the precompile's output decodes into it. -/
structure Point where
  x : UInt256
  y : UInt256

instance : AbiType Point where
  solidityName := "Point"
  encode p := abiTuple [AbiType.part p.x, AbiType.part p.y]
  decode b :=
    if b.size = 64 then do
      let x ← AbiType.decode (b.extract 0 32)
      let y ← AbiType.decode (b.extract 32 64)
      some ⟨x, y⟩
    else none

/-- An enum; the command emits it. -/
inductive Kind where
  | a | b

structure Storage where
  count : UInt256
  roots : Mapping UInt256 (Mapping Bytes32 Bool)
  fees : Mapping Address UInt256
  notes : Mapping Bytes32 Note
  ratio : Ratio
  points : Mapping UInt256 Point
  kind : Kind
  pair : FixedArray 2 UInt256

inductive Error where
  | bad | overflow | hasherFailed | tokenRejected | tooMany

end Demo

open Demo in
contract DemoSol storage Storage errors Error
  -- (no imports: every type comes from the Lean types)
  immutable admin : Address
  immutable hasher : Address
  immutable maxN : Nat
  event Counted (c : UInt256)
  function curve (p : Point) (ps : List Point) {
    let x2 : UInt256 ← value mulmod(p.x, p.x, 21888242871839275222246405745257275088696311157297823662689037894645226208583)
    let rhs : UInt256 ← value addmod(x2, 3, 21888242871839275222246405745257275088696311157297823662689037894645226208583)
    let r2 : (FixedArray 2 UInt256) ← read pair
    let a1 : UInt256 ← value elem(r2, 1)
    let first : Point ← indexAt ps 0 tooMany
    fold acc : Point := first for q : Point in ps bound maxN tooMany {
      let out : ByteArray ← staticcall addressLit(6) encode(acc.x, acc.y, q.x, q.y) hasherFailed
      let sum : Point ← decode out hasherFailed
      yield sum
    }
    emit Counted(acc.x)
    emit Counted(rhs)
    emit Counted(a1)
  }
  library PoseidonT3 poseidon (input : FixedArray 2 Bytes32) : Bytes32
  internal function poseidon2 (a : Bytes32) (b : Bytes32) : Bytes32 {
    let h : Bytes32 ← libcall PoseidonT3 poseidon(array(a, b)) hasherFailed
    return h
  }
  library PoseidonT4 poseidon (input : FixedArray 3 Bytes32) : Bytes32
  internal function commitment (npk : Bytes32) (token : Address) (value : UInt120) : Bytes32 {
    let c : Bytes32 ← libcall PoseidonT4 poseidon(array(npk, addressWord(token), uintWord(value))) hasherFailed
    return c
  }
  internal function hash2 (a : Bytes32) (b : Bytes32) : Bytes32 {
    let out : ByteArray ← call hasher encode(a, b) hasherFailed
    let h : Bytes32 ← decode out hasherFailed
    return h
  }
  function digest (r : Bytes32) (xs : List Bytes32) {
    let h : Bytes32 ← keccak encode(r)
    let m : UInt256 ← value (toWord(h) % 21888242871839275222246405745257275088548364400416034343698204186575808495617)
    let words : (List UInt256) ← pack(r, m; xs; m)
    let p : Point ← readAt points [m]
    emit Counted(p.x)
  }
  constructor (origin : Point) {
    writeAt points [0] := origin
  }
  function bump (token : Address) (amount : UInt256) (leaves : List Bytes32) {
    let sender : Address ← caller
    require (sender == admin) bad
    let c : UInt256 ← read count
    let c1 : UInt256 ← addChecked c 1 overflow
    write count c1
    let fee : UInt256 ← readAt fees [token]
    let fee1 : UInt256 ← addChecked fee amount overflow
    writeAt fees [token] := fee1
    let me : Address ← selfAddress
    transferFrom token sender me amount tokenRejected
    for leaf : Bytes32 in leaves bound maxN tooMany {
      let h : Bytes32 ← hash2(leaf, leaf)
      writeAt roots [c1] [h] := true
    }
    if (c1 > 10) {
      revert bad
    }
    emit Counted(c1)
  }
  function setRatio (num : UInt128) (den : UInt128) {
    write ratio make Ratio(num, den)
  }
  function note (npk : Bytes32) (token : Address) (amount : UInt256) {
    let r : Ratio ← read ratio
    let num : UInt256 ← widen r.num
    let scaled : UInt256 ← mulChecked amount num overflow
    let v : UInt120 ← narrow scaled tooMany
    writeAt notes [npk] := make Note(npk, token, v)
  }

example : Type := DemoSol.Immutables
example : DemoSol.Immutables → Bytes32 → Bytes32 → Contract Demo.Storage Demo.Error Bytes32 :=
  DemoSol.hash2
example : DemoSol.Immutables → Address → UInt256 → List Bytes32 →
    Contract Demo.Storage Demo.Error Unit :=
  DemoSol.bump
example : DemoSol.Immutables → UInt128 → UInt128 → Contract Demo.Storage Demo.Error Unit :=
  DemoSol.setRatio
example : Charter.Sol.Contract := DemoSol.sol

-- `solc --hashes` on the printed file gives `74bba1bc: curve((uint256,uint256),(uint256,uint256)[])`.
#guard DemoSol.sol.signature "curve" == some "curve((uint256,uint256),(uint256,uint256)[])"
