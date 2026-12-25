/-
  The `contract` command: the closed surface of the contract library (armada-laconic
  `labbook/2026-11-20-temper-and-the-dsl.md` §3). It accepts only the statement forms below. From
  each form it produces two outputs: the program in the `Contract` monad (`Charter/Contract.lean`)
  and the Solidity statements (`Charter/Sol.lean`). A contract `C` declares:

    contract C storage S errors E
      immutable x : T ...
      event Ev (a : T) ...
      [internal] function f (p : T) ... [: R] { statements }

  and the command generates `C.Immutables` (a structure of the immutables), one `def C.f` for each
  function, of type `C.Immutables → params → Contract S E R`, and `C.sol : Charter.Sol.Contract`.
  The command reads the fields of `S`, the constructors of `E` and the fields of every structure
  that a type names from the environment, so the Solidity declarations come from the same types
  as the Lean program. The word keywords are non-reserved (`&"read"`): a file that imports this
  module can still use `read`, `write` or `emit` as names.
-/
import Lean
import Charter.Contract
import Charter.Sol

namespace Charter.Command

open Lean Elab Command Term Meta

/-! ## Syntax -/

declare_syntax_cat charter_expr (behavior := both)
syntax:max ident : charter_expr
syntax:max num : charter_expr
syntax:max "(" charter_expr ")" : charter_expr
syntax:max "!" charter_expr:max : charter_expr
syntax:50 charter_expr:51 " == " charter_expr:51 : charter_expr
syntax:50 charter_expr:51 " != " charter_expr:51 : charter_expr
syntax:50 charter_expr:51 " < " charter_expr:51 : charter_expr
syntax:50 charter_expr:51 " <= " charter_expr:51 : charter_expr
syntax:50 charter_expr:51 " > " charter_expr:51 : charter_expr
syntax:50 charter_expr:51 " >= " charter_expr:51 : charter_expr
syntax:35 charter_expr:36 " && " charter_expr:35 : charter_expr
syntax:30 charter_expr:31 " || " charter_expr:30 : charter_expr
syntax:70 charter_expr:71 " % " charter_expr:71 : charter_expr
syntax:65 charter_expr:65 " + " charter_expr:66 : charter_expr
syntax:20 (name := condE) charter_expr:21 " ? " charter_expr:21 " : " charter_expr:20 : charter_expr
syntax:max (name := addrLitE) &"addressLit" "(" num ")" : charter_expr
syntax:max (name := elemE) &"elem" "(" charter_expr "," num ")" : charter_expr
syntax:max (name := mulmodE) &"mulmod" "(" charter_expr "," charter_expr "," charter_expr ")" : charter_expr
syntax:max (name := addmodE) &"addmod" "(" charter_expr "," charter_expr "," charter_expr ")" : charter_expr
syntax:max (name := toWordE) &"toWord" "(" charter_expr ")" : charter_expr
syntax:max (name := arrayE) &"array" "(" charter_expr,* ")" : charter_expr
syntax:max (name := encodeE) &"encode" "(" charter_expr,* ")" : charter_expr
syntax:max (name := makeE) &"make" ident "(" charter_expr,* ")" : charter_expr
syntax:max (name := addrWordE) &"addressWord" "(" charter_expr ")" : charter_expr
syntax:max (name := uintWordE) &"uintWord" "(" charter_expr ")" : charter_expr
syntax:max (name := selectorE) &"selector" "(" num ")" : charter_expr
syntax:max (name := b32ToAddrE) &"bytes32ToAddress" "(" charter_expr ")" : charter_expr
syntax:max (name := bytesLenE) &"bytesLen" "(" charter_expr ")" : charter_expr
syntax:max (name := listLenE) &"listLen" "(" charter_expr ")" : charter_expr
syntax:max (name := loopIndexE) &"loopIndex" ident : charter_expr
syntax:max (name := pow2E) &"pow2" "(" charter_expr ")" : charter_expr
syntax:max (name := bitOrE) &"bitOr" "(" charter_expr "," charter_expr ")" : charter_expr
syntax:max (name := isSomeE) &"isSome" "(" ident ")" : charter_expr
syntax:max (name := isNoneE) &"isNone" "(" ident ")" : charter_expr
syntax:max (name := optionGetZeroE) &"optionGetZero" "(" ident ")" : charter_expr
syntax:max (name := strE) str : charter_expr

declare_syntax_cat charter_key
syntax "[" charter_expr "]" : charter_key

declare_syntax_cat charter_rhs (behavior := both)
syntax (name := readR) &"read" ident : charter_rhs
syntax (name := readAtR) &"readAt" ident charter_key+ : charter_rhs
syntax (name := callerR) &"caller" : charter_rhs
syntax (name := selfR) &"selfAddress" : charter_rhs
syntax (name := chainIdR) &"chainId" : charter_rhs
syntax (name := timestampR) &"timestamp" : charter_rhs
syntax (name := gasPriceR) &"gasPrice" : charter_rhs
syntax (name := addR) &"addChecked" charter_expr:max charter_expr:max ident : charter_rhs
syntax (name := subR) &"subChecked" charter_expr:max charter_expr:max ident : charter_rhs
syntax (name := mulR) &"mulChecked" charter_expr:max charter_expr:max ident : charter_rhs
syntax (name := divR) &"divChecked" charter_expr:max charter_expr:max ident : charter_rhs
syntax (name := callR) &"call" charter_expr:max charter_expr:max ident : charter_rhs
syntax (name := staticR) &"staticcall" charter_expr:max charter_expr:max ident : charter_rhs
syntax (name := callSelR) &"callSelector" charter_expr:max charter_expr:max
  "(" charter_expr,* ")" ident : charter_rhs
syntax (name := staticSelR) &"staticcallSelector" charter_expr:max charter_expr:max
  "(" charter_expr,* ")" ident : charter_rhs
syntax (name := indexR) &"indexAt" ident charter_expr:max ident : charter_rhs
syntax (name := arrReadR) &"arrRead" ident charter_expr:max ident : charter_rhs
syntax (name := decodeR) &"decode" charter_expr:max ident : charter_rhs
syntax (name := valueR) &"value" charter_expr:max : charter_rhs
syntax (name := widenR) &"widen" charter_expr:max : charter_rhs
syntax (name := narrowR) &"narrow" charter_expr:max ident : charter_rhs
syntax (name := fnR) ident "(" charter_expr,* ")" : charter_rhs
syntax (name := libR) &"libcall" ident ident "(" charter_expr,* ")" ident : charter_rhs
syntax (name := keccakR) &"keccak" charter_expr:max : charter_rhs
syntax (name := packR) &"pack" "(" charter_expr,* ";" ident,* (";" charter_expr,*)? ")" : charter_rhs
syntax (name := hasCodeR) &"hasCode" charter_expr:max : charter_rhs
syntax (name := ecrecoverR) &"ecrecover" charter_expr:max charter_expr:max charter_expr:max
  charter_expr:max : charter_rhs
syntax (name := listR) &"list" "[" charter_expr,* "]" : charter_rhs
syntax (name := callValueR) &"callValue" charter_expr:max charter_expr:max charter_expr:max ident :
  charter_rhs
syntax (name := msgValueR) &"msgValue" : charter_rhs
syntax (name := staticSelTryR) &"tryStaticcallSelector" charter_expr:max charter_expr:max
  "(" charter_expr,* ")" : charter_rhs
syntax (name := isAuthR) &"isAuthorizedBy" charter_expr:max charter_expr:max charter_expr:max
  charter_expr:max charter_expr:max charter_expr:max charter_expr:max charter_expr:max :
  charter_rhs
syntax (name := optZeroR) &"optionOfZero" charter_expr:max : charter_rhs

declare_syntax_cat charter_stmt (behavior := both)
syntax "let " ident " : " term:max " ← " charter_rhs : charter_stmt
syntax (name := writeS) &"write" ident charter_expr:max : charter_stmt
syntax (name := writeAtS) &"writeAt" ident charter_key+ " := " charter_expr:max : charter_stmt
syntax (name := arrWriteS) &"arrWrite" ident charter_expr:max " := " charter_expr:max ident : charter_stmt
syntax (name := requireS) &"require" charter_expr:max ident : charter_stmt
syntax (name := revertS) &"revert" ident : charter_stmt
syntax (name := touchS) &"touch" charter_expr:max : charter_stmt
syntax (name := emitS) &"emit" ident "(" charter_expr,* ")" : charter_stmt
syntax (name := transferS) &"transferFrom" charter_expr:max charter_expr:max charter_expr:max charter_expr:max ident :
  charter_stmt
syntax (name := tokenTransferS) &"tokenTransfer" charter_expr:max charter_expr:max charter_expr:max ident :
  charter_stmt
syntax (name := forS) "for " ident " : " term:max " in " ident &"bound" charter_expr:max ident
  " {" charter_stmt* "}" : charter_stmt
syntax (name := foldS) "fold " ident " : " term:max " := " charter_expr:max " for " ident " : " term:max
  " in " ident &"bound" charter_expr:max ident " {" charter_stmt* "}" : charter_stmt
syntax (name := forRangeS) &"forRange" ident " in " num " {" charter_stmt* "}" : charter_stmt
syntax (name := foldRangeS) &"foldRange" ident " : " term:max " := " charter_expr:max
  " for " ident " in " num " {" charter_stmt* "}" : charter_stmt
syntax (name := yieldS) &"yield" charter_expr:max : charter_stmt
syntax "if " charter_expr " {" charter_stmt* "}" : charter_stmt
syntax "return " charter_expr:max : charter_stmt
syntax (name := retPairS) "return " "(" charter_expr:max "," charter_expr:max ")" : charter_stmt
syntax (name := callS) ident "(" charter_expr,* ")" : charter_stmt
syntax (name := letPairS) "let " "(" ident " : " term:max "," ident " : " term:max ")" " ← "
  charter_rhs : charter_stmt
syntax (name := ifElseS) "if " charter_expr " {" charter_stmt* "}" "else" "{" charter_stmt* "}" :
  charter_stmt

declare_syntax_cat charter_binder
syntax "(" ident " : " term ")" : charter_binder

declare_syntax_cat charter_event_binder
syntax "(" ident " : " term ")" : charter_event_binder
syntax (name := indexedBinder) "(" &"indexed" ident " : " term ")" : charter_event_binder

declare_syntax_cat charter_result (behavior := both)
syntax (name := resultSingle) term:max : charter_result
syntax (name := resultPair) "(" term:max "," term:max ")" : charter_result

declare_syntax_cat charter_decl (behavior := both)
syntax (name := immD) &"immutable" ident " : " term:max : charter_decl
syntax (name := constD) (&"public")? &"constant" ident " : " term:max " := " num : charter_decl
syntax (name := eventD) &"event" ident charter_event_binder* : charter_decl
syntax (name := fnD) (&"internal")? (&"payable")? &"function" ident charter_binder*
  (" : " charter_result)? " {" charter_stmt* "}" : charter_decl
syntax (name := libD) &"library" (&"view")? ident ident charter_binder+ " : " term:max : charter_decl
syntax (name := ctorD) &"constructor" charter_binder* " {" charter_stmt* "}" : charter_decl
syntax (name := receiveD) &"receive" : charter_decl

/-- `contract C storage S errors E decls`. -/
syntax (name := contractCmd) "contract " ident &"storage" ident &"errors" ident charter_decl* :
  command

/-! ## Solidity types from Lean types -/

/-- The structures and enums that the contract's types name, in the order the command first meets
them: each structure with its Solidity fields, each enum with its member names. The command
declares every one of them in the emitted file. -/
structure TypeTable where
  structs : Array (Name × Array (String × Sol.SolType)) := #[]
  enums : Array (Name × Array String) := #[]

/-- The table, as the command fills it. -/
abbrev StructTable := TypeTable

/-- The Solidity type of a Lean type. A structure that is not a library type becomes a Solidity
struct of the same name, and its fields go into the table. An inductive type whose constructors
have no fields becomes a Solidity enum of the same name, with the constructors as its members. -/
partial def solType (structs : IO.Ref StructTable) (ty : Expr) : MetaM Sol.SolType := do
  let ty ← whnfR (← instantiateMVars ty)
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  match fn.constName? with
  | some ``Charter.UIntN =>
    let some n ← evalNat args[0]! |>.run
      | throwError "contract: the width of a UIntN must be a literal: {args[0]!}"
    return if n == 256 then .uint256 else .uint n
  | some ``Charter.Bytes32 => return .bytes32
  | some ``Charter.Bytes4 => return .bytes4
  | some ``Charter.Address => return .address
  | some ``Bool => return .bool
  -- `SolBool`/`SolBytes` are the domain names of `bool`/`bytes` (`Charter/Contract.lean`): the
  -- same Solidity type as `Bool`/`ByteArray`, never the enum/struct the generic arms below
  -- would otherwise make of them.
  | some ``Charter.SolBool => return .bool
  | some ``Nat => return .uint256
  | some ``ByteArray => return .bytes
  | some ``Charter.SolBytes => return .bytes
  | some ``String => return .string
  | some ``List => return .dynArray (← solType structs args[0]!)
  | some ``Option =>
    -- `Option T` erases to `T`'s own Solidity type: the DSL's `optionOfZero`/`isSome`/`isNone`
    -- parse a zero-sentinel raw value into a real `Option` once, at the edge, but Solidity
    -- never carries a separate representation for the absence (design record
    -- `2026-11-24-pool-for-nitro.md` §2.3/D-b: no tagged-untyped payload downstream).
    solType structs args[0]!
  | some ``Charter.Mapping => return .mapping (← solType structs args[0]!) (← solType structs args[1]!)
  | some ``Charter.FixedArray =>
    let some n ← evalNat args[0]! |>.run
      | throwError "contract: the length of a FixedArray must be a literal: {args[0]!}"
    return .array (← solType structs args[1]!) n
  | some name =>
    let table ← structs.get
    if table.structs.any (·.1 == name) || table.enums.any (·.1 == name) then
      return .named name.getString!
    let env ← getEnv
    if isStructure env name then
      structs.modify fun t => { t with structs := t.structs.push (name, #[]) }
      let fields ← structFields structs name
      structs.modify fun t => { t with structs := t.structs.map fun (n, fs) =>
        if n == name then (n, fields) else (n, fs) }
      return .named name.getString!
    match env.find? name with
    | some (.inductInfo ind) =>
      let nullary ← ind.ctors.allM fun c => do return (← getConstInfoCtor c).numFields == 0
      unless nullary && ind.numParams == 0 do
        throwError "contract: no Solidity type for the Lean type {ty}"
      structs.modify fun t => { t with enums := t.enums.push (name,
        ind.ctors.toArray.map fun c => c.getString!) }
      return .named name.getString!
    | _ => throwError "contract: no Solidity type for the Lean type {ty}"
  | none => throwError "contract: no Solidity type for the Lean type {ty}"
where
  /-- The Solidity fields of a structure. -/
  structFields (structs : IO.Ref StructTable) (name : Name) : MetaM (Array (String × Sol.SolType)) := do
    let fields := getStructureFields (← getEnv) name
    fields.mapM fun f => do
      let proj ← getConstInfo (name ++ f)
      let fieldTy ← forallTelescope proj.type fun _ body => pure body
      return (f.toString, ← solType structs fieldTy)

/-! ## Quoting Solidity values as terms -/

partial def quoteType : Sol.SolType → TermElabM Term
  | .uint256 => `(Charter.Sol.SolType.uint256)
  | .uint bits => `(Charter.Sol.SolType.uint $(Syntax.mkNumLit (toString bits)))
  | .address => `(Charter.Sol.SolType.address)
  | .bool => `(Charter.Sol.SolType.bool)
  | .bytes32 => `(Charter.Sol.SolType.bytes32)
  | .bytes4 => `(Charter.Sol.SolType.bytes4)
  | .bytes => `(Charter.Sol.SolType.bytes)
  | .string => `(Charter.Sol.SolType.string)
  | .mapping k v => do `(Charter.Sol.SolType.mapping $(← quoteType k) $(← quoteType v))
  | .array e n => do `(Charter.Sol.SolType.array $(← quoteType e) $(Syntax.mkNumLit (toString n)))
  | .dynArray e => do `(Charter.Sol.SolType.dynArray $(← quoteType e))
  | .named n => `(Charter.Sol.SolType.named $(Syntax.mkStrLit n))

/-- The zero literal of an ABI scalar type, Solidity-typed (Solidity needs an explicit cast for
a zero compared against `address`/`bytes32`/`bytes4`): the comparison `isSome`/`isNone` build
against an `Option`'s erased payload (`solType`'s `Option` case above). -/
def zeroExprTerm : Sol.SolType → TermElabM Term
  | .address => `(Charter.Sol.Expr.cast .address (Charter.Sol.Expr.lit 0))
  | .bytes32 => `(Charter.Sol.Expr.cast .bytes32 (Charter.Sol.Expr.lit 0))
  | .bytes4 => `(Charter.Sol.Expr.bytes4Lit 0)
  | .uint256 => `(Charter.Sol.Expr.lit 0)
  | .uint _ => `(Charter.Sol.Expr.lit 0)
  | .bool => `(Charter.Sol.Expr.litBool false)
  | t => throwError "contract: Option has no zero sentinel for Solidity type {repr t}"

def quoteParam (name : String) (ty : Sol.SolType) : TermElabM Term := do
  `(({ name := $(Syntax.mkStrLit name), ty := $(← quoteType ty) } : Charter.Sol.Param))

def quoteEventParam (name : String) (ty : Sol.SolType) (indexed : Bool) : TermElabM Term := do
  let idxTerm : Term ← if indexed then `(true) else `(false)
  `(({ name := $(Syntax.mkStrLit name), ty := $(← quoteType ty), indexed := $idxTerm } :
      Charter.Sol.EventParam))

def quoteList (xs : Array Term) : TermElabM Term := `([$xs,*])

/-! ## Translation -/

/-- What a translation needs to know about the contract. -/
structure Ctx where
  cname : Name
  storage : Name
  errors : Name
  immutables : Array Name
  structs : IO.Ref StructTable
  /-- The libraries the contract declares (`library L fn …`); a `libcall` names one of them. -/
  libraries : Array Name
  /-- The constants the contract declares (`constant N : T := n`): `C.N` in Lean. -/
  constants : Array Name := #[]
  /-- The Solidity payload type of each local bound by `optionOfZero`, by its DSL identifier
  (`Option T` erases to `T` — `solType`'s `Option` case): `isSome`/`isNone` look a variable up
  here to build the zero comparison Solidity needs, since Solidity itself keeps no separate
  representation for the absence. -/
  optionTypes : IO.Ref (Array (Name × Sol.SolType))

/-- The Lean name of an error constructor. -/
def Ctx.err (c : Ctx) (e : Ident) : Ident := mkIdent (c.errors ++ e.getId)

/-- The Lean name of a storage field projection. -/
def Ctx.field (c : Ctx) (f : Ident) : Ident := mkIdent (c.storage ++ f.getId)

/-- An identifier of an expression: an immutable reads from the `im` parameter, and a constant is
the definition `C.N`. -/
def Ctx.ident (c : Ctx) (x : Ident) : Term :=
  if c.immutables.contains x.getId then mkIdent (`im ++ x.getId)
  else if c.constants.contains x.getId then mkIdent (c.cname ++ x.getId)
  else x

def strLit (x : Ident) : Term := Syntax.mkStrLit x.getId.toString

/-- One step of a Lean program: an action, with the typed name that binds its result. -/
abbrev Step := Option (Ident × Term) × Term

/-- The program of a list of steps, as a chain of `>>=`. A program with no step is `pure ()`. -/
def foldSteps (steps : Array Step) : TermElabM Term := do
  let some (lastBind, lastAct) := steps.back? | `(pure ())
  let init ← match lastBind with
    | none => pure lastAct
    | some (x, t) => `($lastAct >>= fun ($x : $t) => pure ())
  (steps.pop).foldrM (init := init) fun (bind, act) acc =>
    match bind with
    | none => `($act >>= fun _ => $acc)
    | some (x, t) => `($act >>= fun ($x : $t) => $acc)

/-- A word form such as `value (e)` also parses as a call of a function named `value`; the
parser then gives both as a `choice` node. The word form is the meaning. -/
def unchoice (s : Syntax) : Syntax :=
  if s.getKind == choiceKind then
    (s.getArgs.find? fun a => a.getKind != ``fnR && a.getKind != ``callS).getD s[0]
  else s

/-- The arguments of a separated list. -/
def exprArgs (stx : Syntax) : Array (TSyntax `charter_expr) :=
  stx.getSepArgs.map (⟨·⟩)

set_option maxHeartbeats 4000000 in
/-- An expression: its Lean term and its `Sol.Expr` term. -/
partial def transExpr (c : Ctx) (stx : TSyntax `charter_expr) : TermElabM (Term × Term) := do
  if stx.raw.getKind == ``encodeE then
    let parts ← (exprArgs stx.raw[2]).mapM (transExpr c)
    let lean ← `(Charter.abiTuple [$(← parts.mapM fun (l, _) => `(Charter.AbiType.part $l)),*])
    return (lean, ← `(Charter.Sol.Expr.abiEncode $(← quoteList (parts.map (·.2)))))
  if stx.raw.getKind == ``addrWordE then
    let (l, s) ← transExpr c ⟨stx.raw[2]⟩
    return (← `(Charter.ToBytes32.toBytes32 $l),
      ← `(Charter.Sol.Expr.cast .bytes32
          (Charter.Sol.Expr.cast .uint256 (Charter.Sol.Expr.cast (.uint 160) $s))))
  if stx.raw.getKind == ``addrLitE then
    let n : TSyntax `num := ⟨stx.raw[2]⟩
    return (← `(Charter.Address.ofNat $n),
      ← `(Charter.Sol.Expr.cast .address (Charter.Sol.Expr.lit $n)))
  if stx.raw.getKind == ``elemE then
    let (l, s) ← transExpr c ⟨stx.raw[2]⟩
    let k : TSyntax `num := ⟨stx.raw[4]⟩
    return (← `(Charter.FixedArray.get $l ⟨$k, by decide⟩),
      ← `(Charter.Sol.Expr.index $s (Charter.Sol.Expr.lit $k)))
  if stx.raw.getKind == ``mulmodE || stx.raw.getKind == ``addmodE then
    let (la, sa) ← transExpr c ⟨stx.raw[2]⟩
    let (lb, sb) ← transExpr c ⟨stx.raw[4]⟩
    let (lm, sm) ← transExpr c ⟨stx.raw[6]⟩
    let (leanFn, solFn) := if stx.raw.getKind == ``mulmodE
      then (mkIdent ``Charter.mulmod, "mulmod") else (mkIdent ``Charter.addmod, "addmod")
    return (← `($leanFn $la $lb $lm),
      ← `(Charter.Sol.Expr.call $(Syntax.mkStrLit solFn) [$sa, $sb, $sm]))
  if stx.raw.getKind == ``toWordE then
    let (l, s) ← transExpr c ⟨stx.raw[2]⟩
    return (← `(Charter.Bytes32.toWord $l), ← `(Charter.Sol.Expr.cast .uint256 $s))
  if stx.raw.getKind == ``bytesLenE then
    let (l, s) ← transExpr c ⟨stx.raw[2]⟩
    return (← `((Charter.UIntN.ofNat ($l).size : Charter.UInt256)),
      ← `(Charter.Sol.Expr.member $s "length"))
  let nitroExtra : Option (Term × Term) ← do
    if stx.raw.getKind == ``listLenE then
      let (l, s) ← transExpr c ⟨stx.raw[2]⟩
      pure (some (← `((Charter.UIntN.ofNat (List.length $l) : Charter.UInt256)),
        ← `(Charter.Sol.Expr.member $s "length")))
    else if stx.raw.getKind == ``loopIndexE then
      let xId : Ident := ⟨stx.raw[1]⟩
      let idx := mkIdent (xId.getId.appendAfter "Index")
      pure (some (idx, ← `(Charter.Sol.Expr.ident $(Syntax.mkStrLit s!"{xId.getId}Index"))))
    else if stx.raw.getKind == ``pow2E then
      let (l, s) ← transExpr c ⟨stx.raw[2]⟩
      pure (some (← `((Charter.UIntN.ofNat (2 ^ $l) : Charter.UInt256)),
        ← `(Charter.Sol.Expr.shl $s)))
    else if stx.raw.getKind == ``bitOrE then
      let (la, sa) ← transExpr c ⟨stx.raw[2]⟩
      let (lb, sb) ← transExpr c ⟨stx.raw[4]⟩
      pure (some (← `(Charter.UIntN.lor $la $lb),
        ← `(Charter.Sol.Expr.binOp Charter.Sol.BinOp.bitOr $sa $sb)))
    else if stx.raw.getKind == ``isSomeE || stx.raw.getKind == ``isNoneE then
      let xId : Ident := ⟨stx.raw[2]⟩
      let l := c.ident xId
      let s ← `(Charter.Sol.Expr.ident $(strLit xId))
      let opts ← c.optionTypes.get
      let some (_, sty) := opts.find? (·.1 == xId.getId)
        | throwErrorAt stx "contract: isSome/isNone's argument was not bound by `optionOfZero`"
      let zero ← zeroExprTerm sty
      if stx.raw.getKind == ``isSomeE then
        pure (some (← `(Option.isSome $l),
          ← `(Charter.Sol.Expr.binOp Charter.Sol.BinOp.ne $s $zero)))
      else
        pure (some (← `(!Option.isSome $l),
          ← `(Charter.Sol.Expr.binOp Charter.Sol.BinOp.eq $s $zero)))
    else if stx.raw.getKind == ``optionGetZeroE then
      let xId : Ident := ⟨stx.raw[2]⟩
      pure (some (← `(Option.getD $(c.ident xId) default),
        ← `(Charter.Sol.Expr.ident $(strLit xId))))
    else
      pure none
  if let some r := nitroExtra then
    return r
  if stx.raw.getKind == ``arrayE then
    let parts ← (exprArgs stx.raw[2]).mapM (transExpr c)
    return (← `(Charter.Static.mk [$(parts.map (·.1)),*]),
      ← `(Charter.Sol.Expr.arrayLit $(← quoteList (parts.map (·.2)))))
  if stx.raw.getKind == ``uintWordE then
    let (l, s) ← transExpr c ⟨stx.raw[2]⟩
    return (← `(Charter.ToBytes32.toBytes32 $l),
      ← `(Charter.Sol.Expr.cast .bytes32 (Charter.Sol.Expr.cast .uint256 $s)))
  if stx.raw.getKind == ``selectorE then
    let n : TSyntax `num := ⟨stx.raw[2]⟩
    return (← `(Charter.Bytes4.ofNat $n), ← `(Charter.Sol.Expr.bytes4Lit $n))
  if stx.raw.getKind == ``b32ToAddrE then
    let (l, s) ← transExpr c ⟨stx.raw[2]⟩
    return (← `(Charter.bytes32ToAddress $l),
      ← `(Charter.Sol.Expr.cast .address (Charter.Sol.Expr.cast (.uint 160)
          (Charter.Sol.Expr.cast .uint256 $s))))
  if stx.raw.getKind == ``makeE then
    let s : Ident := ⟨stx.raw[1]⟩
    let parts ← (exprArgs stx.raw[3]).mapM (transExpr c)
    let args := parts.map (·.1)
    return (← `((⟨$args,*⟩ : $s)),
      ← `(Charter.Sol.Expr.structLit $(strLit s) $(← quoteList (parts.map (·.2)))))
  if stx.raw.getKind == ``condE then
    let (lc, sc) ← transExpr c ⟨stx.raw[0]⟩
    let (la, sa) ← transExpr c ⟨stx.raw[2]⟩
    let (lb, sb) ← transExpr c ⟨stx.raw[4]⟩
    return (← `(if $lc then $la else $lb), ← `(Charter.Sol.Expr.cond $sc $sa $sb))
  match stx with
  | `(charter_expr| $x:ident) =>
    return (c.ident x, ← `(Charter.Sol.Expr.ident $(strLit x)))
  | `(charter_expr| $n:num) =>
    return (n, ← `(Charter.Sol.Expr.lit $n))
  | `(charter_expr| $s:str) =>
    let v := s.raw.isStrLit?.getD ""
    return ((Syntax.mkStrLit v : Term), ← `(Charter.Sol.Expr.strLit $(Syntax.mkStrLit v)))
  | `(charter_expr| ($e)) => transExpr c e
  | `(charter_expr| !$e) => do
    let (l, s) ← transExpr c e
    return (← `(!$l), ← `(Charter.Sol.Expr.not $s))
  | `(charter_expr| $a == $b) => binary a b (fun x y => `(decide ($x = $y))) ``Charter.Sol.BinOp.eq
  | `(charter_expr| $a != $b) => binary a b (fun x y => `(!decide ($x = $y))) ``Charter.Sol.BinOp.ne
  | `(charter_expr| $a < $b) => binary a b (fun x y => `(decide ($x < $y))) ``Charter.Sol.BinOp.lt
  | `(charter_expr| $a <= $b) => binary a b (fun x y => `(decide ($x ≤ $y))) ``Charter.Sol.BinOp.le
  | `(charter_expr| $a > $b) => binary a b (fun x y => `(decide ($y < $x))) ``Charter.Sol.BinOp.gt
  | `(charter_expr| $a >= $b) => binary a b (fun x y => `(decide ($y ≤ $x))) ``Charter.Sol.BinOp.ge
  | `(charter_expr| $a && $b) => binary a b (fun x y => `($x && $y)) ``Charter.Sol.BinOp.and
  | `(charter_expr| $a || $b) => binary a b (fun x y => `($x || $y)) ``Charter.Sol.BinOp.or
  | `(charter_expr| $a % $b) => binary a b (fun x y => `($x % $y)) ``Charter.Sol.BinOp.mod
  | `(charter_expr| $a + $b) => binary a b (fun x y => `($x + $y)) ``Charter.Sol.BinOp.add
  | _ => throwErrorAt stx "contract: not an expression form of the contract surface"
where
  binary (a b : TSyntax `charter_expr) (lean : Term → Term → TermElabM Term) (op : Name) :
      TermElabM (Term × Term) := do
    let (la, sa) ← transExpr c a
    let (lb, sb) ← transExpr c b
    return (← lean la lb, ← `(Charter.Sol.Expr.binOp $(mkIdent op) $sa $sb))

/-- The keys of a mapping access. -/
def transKeys (c : Ctx) (keys : Array Syntax) : TermElabM (Array (Term × Term)) :=
  keys.mapM fun k => transExpr c ⟨k[1]⟩

/-- The Solidity expression `f[k₁]…[kₙ]`. -/
def solIndex (f : Ident) (keys : Array (Term × Term)) : TermElabM Term := do
  keys.foldlM (fun acc (_, k) => `(Charter.Sol.Expr.index $acc $k))
    (← `(Charter.Sol.Expr.ident $(strLit f)))

/-- The Solidity type of a type term. -/
def elabSolType (c : Ctx) (ty : Term) : TermElabM Sol.SolType := do
  let e ← elabType ty
  solType c.structs e

/-- The three parts of a checked arithmetic construct: the two operands and the error. -/
def arith (c : Ctx) (rhs : Syntax) : TermElabM ((Term × Term) × (Term × Term) × Ident) := do
  return (← transExpr c ⟨rhs[1]⟩, ← transExpr c ⟨rhs[2]⟩, ⟨rhs[3]⟩)


set_option maxHeartbeats 4000000 in
/-- The right-hand side of `let x : T ← rhs`: its Lean term and its `Sol.Stmt` terms. -/
def transRhs (c : Ctx) (x : Ident) (ty : Term) (rhs₀ : Syntax) :
    TermElabM (Term × Array Term) := do
  let sty ← quoteType (← elabSolType c ty)
  let decl (v : Term) : TermElabM Term := `(Charter.Sol.Stmt.decl $sty $(strLit x) $v)
  let xs : Term ← `(Charter.Sol.Expr.ident $(strLit x))
  let rhs := unchoice rhs₀
  let k := rhs.getKind
  if k == ``readR then
    let f : Ident := ⟨rhs[1]⟩
    return (← `(Charter.Contract.getField $(c.field f)),
      #[← decl (← `(Charter.Sol.Expr.ident $(strLit f)))])
  else if k == ``readAtR then
    let f : Ident := ⟨rhs[1]⟩
    let ks ← transKeys c rhs[2].getArgs
    let rest := ks.extract 1 ks.size
    let body ← rest.foldlM (fun acc (key, _) => `(Charter.Mapping.get $acc $key)) (← `(m))
    return (← `(Charter.Contract.mapRead $(c.field f) $(ks[0]!.1) >>= fun m => pure $body),
      #[← decl (← solIndex f ks)])
  else if k == ``callerR then
    return (← `(Charter.Contract.caller), #[← decl (← `(Charter.Sol.Expr.msgSender))])
  else if k == ``selfR then
    return (← `(Charter.Contract.selfAddress), #[← decl (← `(Charter.Sol.Expr.addressThis))])
  else if k == ``chainIdR then
    return (← `(Charter.Contract.chainId), #[← decl (← `(Charter.Sol.Expr.chainId))])
  else if k == ``timestampR then
    return (← `(Charter.Contract.timestamp), #[← decl (← `(Charter.Sol.Expr.timestamp))])
  else if k == ``gasPriceR then
    return (← `(Charter.Contract.gasPrice), #[← decl (← `(Charter.Sol.Expr.gasPrice))])
  else if k == ``msgValueR then
    return (← `(Charter.Contract.msgValue), #[← decl (← `(Charter.Sol.Expr.msgValue))])
  else if k == ``addR then
    let ((la, sa), (lb, sb), e) ← arith c rhs
    return (← `(Charter.Contract.addChecked $la $lb $(c.err e)),
      #[← decl (← `(Charter.Sol.Expr.lit 0)),
        ← `(Charter.Sol.Stmt.uncheckedAssign $xs (Charter.Sol.Expr.binOp .add $sa $sb)),
        ← `(Charter.Sol.Stmt.requireErr (Charter.Sol.Expr.binOp .ge $xs $sa) $(strLit e))])
  else if k == ``subR then
    let ((la, sa), (lb, sb), e) ← arith c rhs
    return (← `(Charter.Contract.subChecked $la $lb $(c.err e)),
      #[← `(Charter.Sol.Stmt.requireErr (Charter.Sol.Expr.binOp .le $sb $sa) $(strLit e)),
        ← decl (← `(Charter.Sol.Expr.lit 0)),
        ← `(Charter.Sol.Stmt.uncheckedAssign $xs (Charter.Sol.Expr.binOp .sub $sa $sb))])
  else if k == ``mulR then
    let ((la, sa), (lb, sb), e) ← arith c rhs
    return (← `(Charter.Contract.mulChecked $la $lb $(c.err e)),
      #[← `(Charter.Sol.Stmt.requireErr
            (Charter.Sol.Expr.binOp .or (Charter.Sol.Expr.binOp .eq $sa (Charter.Sol.Expr.lit 0))
              (Charter.Sol.Expr.binOp .le $sb
                (Charter.Sol.Expr.binOp .div Charter.Sol.Expr.maxUint256 $sa))) $(strLit e)),
        ← decl (← `(Charter.Sol.Expr.lit 0)),
        ← `(Charter.Sol.Stmt.uncheckedAssign $xs (Charter.Sol.Expr.binOp .mul $sa $sb))])
  else if k == ``divR then
    let ((la, sa), (lb, sb), e) ← arith c rhs
    return (← `(Charter.Contract.divChecked $la $lb $(c.err e)),
      #[← `(Charter.Sol.Stmt.requireErr
            (Charter.Sol.Expr.binOp .ne $sb (Charter.Sol.Expr.lit 0)) $(strLit e)),
        ← decl (← `(Charter.Sol.Expr.binOp .div $sa $sb))])
  else if k == ``callR then
    let ((lt, st), (ld, sd), e) ← arith c rhs
    return (← `(Charter.Contract.extCall $lt $ld $(c.err e)),
      #[← `(Charter.Sol.Stmt.extCall $(strLit x) $st $sd $(strLit e))])
  else if k == ``callValueR then
    let (lt, st) ← transExpr c ⟨rhs[1]⟩
    let (lv, sv) ← transExpr c ⟨rhs[2]⟩
    let (ld, sd) ← transExpr c ⟨rhs[3]⟩
    let e : Ident := ⟨rhs[4]⟩
    return (← `(Charter.Contract.callValue $lt $lv $ld $(c.err e)),
      #[← `(Charter.Sol.Stmt.extCallValue $(strLit x) $st $sv $sd $(strLit e))])
  else if k == ``staticR then
    let ((lt, st), (ld, sd), e) ← arith c rhs
    return (← `(Charter.Contract.extCall $lt $ld $(c.err e)),
      #[← `(Charter.Sol.Stmt.staticCall $(strLit x) $st $sd $(strLit e))])
  else if k == ``callSelR then
    let (lt, st) ← transExpr c ⟨rhs[1]⟩
    let (lsel, ssel) ← transExpr c ⟨rhs[2]⟩
    let parts ← (exprArgs rhs[4]).mapM (transExpr c)
    let e : Ident := ⟨rhs[6]⟩
    let argsData ← `(Charter.abiTuple [$(← parts.mapM fun (l, _) => `(Charter.AbiType.part $l)),*])
    return (← `(Charter.Contract.callSelector $lt $lsel $argsData $(c.err e)),
      #[← `(Charter.Sol.Stmt.extCall $(strLit x) $st
          (Charter.Sol.Expr.encodeWithSelector $ssel $(← quoteList (parts.map (·.2))))
          $(strLit e))])
  else if k == ``staticSelR then
    let (lt, st) ← transExpr c ⟨rhs[1]⟩
    let (lsel, ssel) ← transExpr c ⟨rhs[2]⟩
    let parts ← (exprArgs rhs[4]).mapM (transExpr c)
    let e : Ident := ⟨rhs[6]⟩
    let argsData ← `(Charter.abiTuple [$(← parts.mapM fun (l, _) => `(Charter.AbiType.part $l)),*])
    return (← `(Charter.Contract.staticCallSelector $lt $lsel $argsData $(c.err e)),
      #[← `(Charter.Sol.Stmt.staticCall $(strLit x) $st
          (Charter.Sol.Expr.encodeWithSelector $ssel $(← quoteList (parts.map (·.2))))
          $(strLit e))])
  else if k == ``hasCodeR then
    let (la, sa) ← transExpr c ⟨rhs[1]⟩
    let codeLen ← `(Charter.Sol.Expr.member (Charter.Sol.Expr.member $sa "code") "length")
    return (← `(Charter.Contract.hasCode $la),
      #[← decl (← `(Charter.Sol.Expr.binOp Charter.Sol.BinOp.gt $codeLen (Charter.Sol.Expr.lit 0)))])
  else if k == ``ecrecoverR then
    let (ld, sd) ← transExpr c ⟨rhs[1]⟩
    let (lv, sv) ← transExpr c ⟨rhs[2]⟩
    let (lr, sr) ← transExpr c ⟨rhs[3]⟩
    let (ls, ss) ← transExpr c ⟨rhs[4]⟩
    return (← `(Charter.Contract.ecrecover $ld $lv $lr $ls),
      #[← decl (← `(Charter.Sol.Expr.call "ecrecover" [$sd, $sv, $sr, $ss]))])
  else if k == ``staticSelTryR then
    throwErrorAt rhs
      "contract: tryStaticcallSelector is a statement RHS only valid in `let (ok, out) ← …`"
  else if k == ``indexR then
    let xsId : Ident := ⟨rhs[1]⟩
    let (li, si) ← transExpr c ⟨rhs[2]⟩
    let e : Ident := ⟨rhs[3]⟩
    let xsSol ← `(Charter.Sol.Expr.ident $(strLit xsId))
    return (← `(Charter.Contract.indexAt $(c.ident xsId) $li $(c.err e)),
      #[← `(Charter.Sol.Stmt.requireErr (Charter.Sol.Expr.binOp .lt $si
            (Charter.Sol.Expr.ident $(Syntax.mkStrLit s!"{xsId.getId}.length"))) $(strLit e)),
        ← decl (← `(Charter.Sol.Expr.index $xsSol $si))])
  else if k == ``arrReadR then
    let f : Ident := ⟨rhs[1]⟩
    let (li, si) ← transExpr c ⟨rhs[2]⟩
    let e : Ident := ⟨rhs[3]⟩
    let lenIdent ← `(Charter.Sol.Expr.ident $(Syntax.mkStrLit s!"{f.getId}.length"))
    return (← `(Charter.Contract.arrRead $(c.field f) (Charter.Word.toNat $li) $(c.err e)),
      #[← `(Charter.Sol.Stmt.requireErr (Charter.Sol.Expr.binOp .lt $si $lenIdent) $(strLit e)),
        ← decl (← `(Charter.Sol.Expr.index (Charter.Sol.Expr.ident $(strLit f)) $si))])
  else if k == ``decodeR then
    let (ld, sd) ← transExpr c ⟨rhs[1]⟩
    let e : Ident := ⟨rhs[2]⟩
    return (← `(Charter.Contract.decode (α := $ty) $ld $(c.err e)),
      #[← decl (← `(Charter.Sol.Expr.abiDecode $sd $sty))])
  else if k == ``valueR then
    -- The ascription to the declared type is where a host value meets its domain name
    -- (`let f : SolBool ← value (a == b)`): a coercion is inserted only when the types differ.
    let (lv, sv) ← transExpr c ⟨rhs[1]⟩
    return (← `(pure ($lv : $ty)), #[← decl sv])
  else if k == ``widenR then
    let (lv, sv) ← transExpr c ⟨rhs[1]⟩
    return (← `(pure (Charter.Word.widen $lv)), #[← decl sv])
  else if k == ``narrowR then
    let (lv, sv) ← transExpr c ⟨rhs[1]⟩
    let e : Ident := ⟨rhs[2]⟩
    let bits ← match ← elabSolType c ty with
      | .uint bits => pure bits
      | _ => throwErrorAt ty "contract: narrow gives a word narrower than 256 bits"
    let maxLit := Syntax.mkNumLit (toString (2 ^ bits - 1))
    return (← `(Charter.Contract.narrow (α := $ty) $lv $(c.err e)),
      #[← `(Charter.Sol.Stmt.requireErr
            (Charter.Sol.Expr.binOp .le $sv (Charter.Sol.Expr.lit $maxLit)) $(strLit e)),
        ← decl (← `(Charter.Sol.Expr.cast $sty $sv))])
  else if k == ``libR then
    -- libcall L fn(args) err
    let lib : Ident := ⟨rhs[1]⟩
    let fn : Ident := ⟨rhs[2]⟩
    let e : Ident := ⟨rhs[6]⟩
    unless c.libraries.contains lib.getId do
      throwErrorAt lib "contract: libcall names a library that the contract does not declare"
    let parts ← (exprArgs rhs[4]).mapM (transExpr c)
    let data ← `(Charter.abiTuple [$(← parts.mapM fun (l, _) => `(Charter.AbiType.part $l)),*])
    let key := Syntax.mkStrLit s!"{lib.getId}.{fn.getId}"
    return (← `(Charter.Contract.libCall $key $data $(c.err e) >>= fun out =>
        Charter.Contract.decode (α := $ty) out $(c.err e)),
      #[← decl (← `(Charter.Sol.Expr.call $key $(← quoteList (parts.map (·.2)))))])
  else if k == ``keccakR then
    let (ld, sd) ← transExpr c ⟨rhs[1]⟩
    return (← `(Charter.Contract.keccak $ld),
      #[← decl (← `(Charter.Sol.Expr.call "keccak256" [$sd]))])
  else if k == ``packR then
    -- pack(s₁, …; a₁, …; t₁, …): the words of the first scalars, of each array's elements, and
    -- of the last scalars, in order
    let scalars ← (exprArgs rhs[2]).mapM (transExpr c)
    let arrays : Array Ident := rhs[4].getSepArgs.map (⟨·⟩)
    let trailing ← if rhs[5].isNone then pure #[] else (exprArgs rhs[5][1]).mapM (transExpr c)
    let head ← `(([$(← scalars.mapM fun (l, _) => `(Charter.AsWord.asWord $l)),*] : List Charter.UInt256))
    let tail ← `(([$(← trailing.mapM fun (l, _) => `(Charter.AsWord.asWord $l)),*] : List Charter.UInt256))
    let lean ← arrays.foldlM (fun acc a => `($acc ++ List.map Charter.AsWord.asWord $(c.ident a))) head
    let lean ← `($lean ++ $tail)
    let lenOf (a : Ident) : TermElabM Term :=
      `(Charter.Sol.Expr.ident $(Syntax.mkStrLit s!"{a.getId}.length"))
    let k := Syntax.mkNumLit (toString scalars.size)
    let len ← arrays.foldlM (fun acc a => do `(Charter.Sol.Expr.binOp .add $acc $(← lenOf a)))
      (← `(Charter.Sol.Expr.lit $(Syntax.mkNumLit (toString (scalars.size + trailing.size)))))
    let mut sol : Array Term := #[← decl (← `(Charter.Sol.Expr.newArray .uint256 $len))]
    for h : i in [0:scalars.size] do
      let s := scalars[i].2
      sol := sol.push (← `(Charter.Sol.Stmt.assign
        (Charter.Sol.Expr.index $xs (Charter.Sol.Expr.lit $(Syntax.mkNumLit (toString i))))
        (Charter.Sol.Expr.cast .uint256 $s)))
    let mut off ← `(Charter.Sol.Expr.lit $k)
    for h : j in [0:arrays.size] do
      let a := arrays[j]
      let idx := Syntax.mkStrLit s!"{x.getId}Index{j}"
      sol := sol.push (← `(Charter.Sol.Stmt.forLoop $idx $(← lenOf a)
        [Charter.Sol.Stmt.assign
          (Charter.Sol.Expr.index $xs (Charter.Sol.Expr.binOp .add $off (Charter.Sol.Expr.ident $idx)))
          (Charter.Sol.Expr.cast .uint256
            (Charter.Sol.Expr.index (Charter.Sol.Expr.ident $(strLit a)) (Charter.Sol.Expr.ident $idx)))]))
      off ← `(Charter.Sol.Expr.binOp .add $off $(← lenOf a))
    for h : t in [0:trailing.size] do
      let s := trailing[t].2
      sol := sol.push (← `(Charter.Sol.Stmt.assign
        (Charter.Sol.Expr.index $xs
          (Charter.Sol.Expr.binOp .add $off (Charter.Sol.Expr.lit $(Syntax.mkNumLit (toString t)))))
        (Charter.Sol.Expr.cast .uint256 $s)))
    return (← `(pure $lean), sol)
  else if k == ``listR then
    -- list[x₁, …, xₙ]: a `List T` value of `n` elements of the declared type `T`, as a Solidity
    -- dynamic memory array (`T[] memory xs = new T[](n); xs[0] = x₁; …`): the one construct that
    -- builds a genuinely dynamic array value from scalar arguments, unlike `array(...)` (a
    -- fixed-size `Static`) or `pack(...)` (always `List UInt256`, via `AsWord`).
    let parts ← (exprArgs rhs[2]).mapM (transExpr c)
    let elemSty ← match ← elabSolType c ty with
      | .dynArray e => pure e
      | _ => throwErrorAt rhs "contract: list[...] must bind to a List type"
    let elemSTerm ← quoteType elemSty
    let lean ← `([$(parts.map (·.1)),*])
    let mut sol : Array Term :=
      #[← decl (← `(Charter.Sol.Expr.newArray $elemSTerm
          (Charter.Sol.Expr.lit $(Syntax.mkNumLit (toString parts.size)))))]
    for h : i in [0:parts.size] do
      let s := parts[i].2
      sol := sol.push (← `(Charter.Sol.Stmt.assign
        (Charter.Sol.Expr.index $xs (Charter.Sol.Expr.lit $(Syntax.mkNumLit (toString i)))) $s))
    return (← `(pure $lean), sol)
  else if k == ``isAuthR then
    let (ld, sd) ← transExpr c ⟨rhs[1]⟩
    let (lv, sv) ← transExpr c ⟨rhs[2]⟩
    let (lr, sr) ← transExpr c ⟨rhs[3]⟩
    let (lsg, ssg) ← transExpr c ⟨rhs[4]⟩
    let (lc, sc) ← transExpr c ⟨rhs[5]⟩
    let (lsel, ssel) ← transExpr c ⟨rhs[6]⟩
    let (lmag, smag) ← transExpr c ⟨rhs[7]⟩
    let (lsb, ssb) ← transExpr c ⟨rhs[8]⟩
    let signerTmp := Syntax.mkStrLit s!"{x.getId}Signer"
    let callOkTmp := Syntax.mkStrLit s!"{x.getId}CallOk"
    let outTmp := Syntax.mkStrLit s!"{x.getId}Out"
    let argsSol ← `(Charter.Sol.Expr.encodeWithSelector $ssel [$sd, $ssb])
    let codeLen ← `(Charter.Sol.Expr.member (Charter.Sol.Expr.member $sc "code") "length")
    let magicCheck ← `(Charter.Sol.Expr.binOp Charter.Sol.BinOp.and
          (Charter.Sol.Expr.binOp Charter.Sol.BinOp.and
            (Charter.Sol.Expr.binOp Charter.Sol.BinOp.gt $codeLen (Charter.Sol.Expr.lit 0))
            (Charter.Sol.Expr.ident $callOkTmp))
          (Charter.Sol.Expr.binOp Charter.Sol.BinOp.and
            (Charter.Sol.Expr.binOp Charter.Sol.BinOp.ge
              (Charter.Sol.Expr.member (Charter.Sol.Expr.ident $outTmp) "length")
              (Charter.Sol.Expr.lit 32))
            (Charter.Sol.Expr.binOp Charter.Sol.BinOp.eq
              (Charter.Sol.Expr.abiDecode (Charter.Sol.Expr.ident $outTmp) .bytes4) $smag)))
    return (← `(Charter.Contract.isAuthorizedBy $ld $lv $lr $lsg $lc $lsel $lmag $lsb),
      #[← `(Charter.Sol.Stmt.decl .address $signerTmp
              (Charter.Sol.Expr.call "ecrecover" [$sd, $sv, $sr, $ssg])),
        ← `(Charter.Sol.Stmt.tryStaticCall $callOkTmp $outTmp $sc $argsSol),
        ← decl (← `(Charter.Sol.Expr.binOp Charter.Sol.BinOp.or
              (Charter.Sol.Expr.binOp Charter.Sol.BinOp.eq (Charter.Sol.Expr.ident $signerTmp) $sc)
              $magicCheck))])
  else if k == ``optZeroR then
    let (lv, sv) ← transExpr c ⟨rhs[1]⟩
    let elemSty ← elabSolType c ty
    c.optionTypes.modify (·.push (x.getId, elemSty))
    return (← `(Charter.Contract.optionOfZero $lv), #[← decl sv])
  else if k == ``fnR then
    let fn : Ident := ⟨rhs[0]⟩
    let parts ← (exprArgs rhs[2]).mapM (transExpr c)
    let leanFn := mkIdent (c.cname ++ fn.getId)
    return (← `($leanFn $(mkIdent `im) $(parts.map (·.1))*),
      #[← decl (← `(Charter.Sol.Expr.call $(strLit fn) $(← quoteList (parts.map (·.2)))))])
  else
    throwErrorAt rhs "contract: not a right-hand side of the contract surface"

set_option maxHeartbeats 4000000 in
mutual

/-- One statement: its `do` elements and its `Sol.Stmt` terms. -/
partial def transStmt (c : Ctx) (stx : TSyntax `charter_stmt) :
    TermElabM (Array Step × Array Term) := do
  let s := unchoice stx.raw
  let k := s.getKind
  if k == ``writeS then
    let f : Ident := ⟨s[1]⟩
    let (lv, sv) ← transExpr c ⟨s[2]⟩
    return (#[(none, ← `(Charter.Contract.setField (fun v (s : $(mkIdent c.storage)) =>
        { s with $f:ident := v }) $lv))],
      #[← `(Charter.Sol.Stmt.assign (Charter.Sol.Expr.ident $(strLit f)) $sv)])
  else if k == ``writeAtS then
    let f : Ident := ⟨s[1]⟩
    let ks ← transKeys c s[2].getArgs
    let (lv, sv) ← transExpr c ⟨s[4]⟩
    let setter ← `(fun m (s : $(mkIdent c.storage)) => { s with $f:ident := m })
    let lean ← match ks with
      | #[(k₁, _)] => `(Charter.Contract.mapWrite $(c.field f) $setter $k₁ $lv)
      | #[(k₁, _), (k₂, _)] =>
        `(Charter.Contract.mapRead $(c.field f) $k₁ >>= fun m =>
            Charter.Contract.mapWrite $(c.field f) $setter $k₁ (Charter.Mapping.set m $k₂ $lv))
      | _ => throwErrorAt f "contract: writeAt takes one or two keys"
    return (#[(none, lean)], #[← `(Charter.Sol.Stmt.assign $(← solIndex f ks) $sv)])
  else if k == ``arrWriteS then
    let f : Ident := ⟨s[1]⟩
    let (li, si) ← transExpr c ⟨s[2]⟩
    let (lv, sv) ← transExpr c ⟨s[4]⟩
    let e : Ident := ⟨s[5]⟩
    let setter ← `(fun a (s : $(mkIdent c.storage)) => { s with $f:ident := a })
    let lenIdent ← `(Charter.Sol.Expr.ident $(Syntax.mkStrLit s!"{f.getId}.length"))
    return (#[(none, ← `(Charter.Contract.arrWrite $(c.field f) $setter
        (Charter.Word.toNat $li) $lv $(c.err e)))],
      #[← `(Charter.Sol.Stmt.requireErr (Charter.Sol.Expr.binOp .lt $si $lenIdent) $(strLit e)),
        ← `(Charter.Sol.Stmt.assign
          (Charter.Sol.Expr.index (Charter.Sol.Expr.ident $(strLit f)) $si) $sv)])
  else if k == ``requireS then
    let (lc, sc) ← transExpr c ⟨s[1]⟩
    let e : Ident := ⟨s[2]⟩
    return (#[(none, ← `(Charter.Contract.require $lc $(c.err e)))],
      #[← `(Charter.Sol.Stmt.requireErr $sc $(strLit e))])
  else if k == ``revertS then
    let e : Ident := ⟨s[1]⟩
    return (#[(none, ← `(Charter.Contract.revert $(c.err e)))],
      #[← `(Charter.Sol.Stmt.revertErr $(strLit e))])
  else if k == ``touchS then
    -- touch e: an expression statement that only reads `e`, the standard Solidity idiom
    -- (`(e);`) for a deliberately-unused-but-required value -- a parameter the ABI must keep
    -- but that this pool does not read. References `e` on the Lean side too (discarded through
    -- a trivial bind), so Lean's own unused-variable linter does not flag the binder either.
    let (le, se) ← transExpr c ⟨s[1]⟩
    return (#[(none, ← `(pure $le >>= fun _ => pure ()))], #[← `(Charter.Sol.Stmt.exprStmt $se)])
  else if k == ``emitS then
    let ev : Ident := ⟨s[1]⟩
    let parts ← (exprArgs s[3]).mapM (transExpr c)
    let data ← `(Charter.abiTuple [$(← parts.mapM fun (l, _) => `(Charter.AbiType.part $l)),*])
    return (#[(none, ← `(Charter.Contract.emit ⟨[], $data⟩))],
      #[← `(Charter.Sol.Stmt.emit $(strLit ev) $(← quoteList (parts.map (·.2))))])
  else if k == ``transferS then
    let (lt, st) ← transExpr c ⟨s[1]⟩
    let (ls, ss) ← transExpr c ⟨s[2]⟩
    let (ld, sd) ← transExpr c ⟨s[3]⟩
    let (la, sa) ← transExpr c ⟨s[4]⟩
    let e : Ident := ⟨s[5]⟩
    return (#[(none, ← `(Charter.Contract.tokenCall $lt
        (Charter.TokenCall.transferFrom $ls $ld $la) $(c.err e)))],
      #[← `(Charter.Sol.Stmt.tokenCall "transferFrom" $st [$ss, $sd, $sa] $(strLit e))])
  else if k == ``tokenTransferS then
    let (lt, st) ← transExpr c ⟨s[1]⟩
    let (lto, sto) ← transExpr c ⟨s[2]⟩
    let (la, sa) ← transExpr c ⟨s[3]⟩
    let e : Ident := ⟨s[4]⟩
    return (#[(none, ← `(Charter.Contract.tokenTransfer $lt $lto $la $(c.err e)))],
      #[← `(Charter.Sol.Stmt.tokenCall "transfer" $st [$sto, $sa] $(strLit e))])
  else if k == ``forS then
    -- for x : T in coll bound b e { body }
    let x : Ident := ⟨s[1]⟩
    let ty : Term := ⟨s[3]⟩
    let coll : Ident := ⟨s[5]⟩
    let (lb, sb) ← transExpr c ⟨s[7]⟩
    let e : Ident := ⟨s[8]⟩
    let sty ← quoteType (← elabSolType c ty)
    let (leanBody, solBody) ← transBlock c (s[10].getArgs.map (⟨·⟩))
    let idx := mkIdent (x.getId.appendAfter "Index")
    let bodyTerm ← foldSteps leanBody
    let lean ← `(Charter.Contract.forBounded (List.length $coll) $lb $(c.err e) fun $idx =>
        match GetElem?.getElem? $coll $idx with
        | some ($x : $ty) => $bodyTerm
        | none => pure ())
    let len ← `(Charter.Sol.Expr.ident $(Syntax.mkStrLit s!"{coll.getId}.length"))
    let elem ← `(Charter.Sol.Stmt.decl $sty $(strLit x)
      (Charter.Sol.Expr.index (Charter.Sol.Expr.ident $(strLit coll))
        (Charter.Sol.Expr.ident $(strLit idx))))
    return (#[(none, lean)],
      #[← `(Charter.Sol.Stmt.requireErr (Charter.Sol.Expr.binOp .le $len $sb) $(strLit e)),
        ← `(Charter.Sol.Stmt.forLoop $(strLit idx) $len ($elem :: $(← quoteList solBody)))])
  else if k == ``foldS then
    -- fold acc : T := init for x : X in coll bound b e { body; yield v }
    let acc : Ident := ⟨s[1]⟩
    let accTy : Term := ⟨s[3]⟩
    let (linit, sinit) ← transExpr c ⟨s[5]⟩
    let x : Ident := ⟨s[7]⟩
    let ty : Term := ⟨s[9]⟩
    let coll : Ident := ⟨s[11]⟩
    let (lb, sb) ← transExpr c ⟨s[13]⟩
    let e : Ident := ⟨s[14]⟩
    let stmts := s[16].getArgs
    let some last := stmts.back? | throwErrorAt s "contract: a fold body ends with `yield e`"
    unless (unchoice last).getKind == ``yieldS do
      throwErrorAt last "contract: a fold body ends with `yield e`"
    let (ly, sy) ← transExpr c ⟨(unchoice last)[1]⟩
    let inner := stmts.pop
    let (leanBody, solBody) ← if inner.isEmpty then pure (#[], #[])
      else transBlock c (inner.map (⟨·⟩))
    let bodyTerm ← foldSteps (leanBody.push (none, ← `(pure $ly)))
    let accSty ← quoteType (← elabSolType c accTy)
    let sty ← quoteType (← elabSolType c ty)
    let idx := mkIdent (x.getId.appendAfter "Index")
    let lean ← `(Charter.Contract.foldBounded (List.length $coll) $lb $(c.err e) $linit
        fun $idx ($acc : $accTy) =>
          match GetElem?.getElem? $coll $idx with
          | some ($x : $ty) => $bodyTerm
          | none => pure $acc)
    let len ← `(Charter.Sol.Expr.ident $(Syntax.mkStrLit s!"{coll.getId}.length"))
    let elem ← `(Charter.Sol.Stmt.decl $sty $(strLit x)
      (Charter.Sol.Expr.index (Charter.Sol.Expr.ident $(strLit coll))
        (Charter.Sol.Expr.ident $(strLit idx))))
    let update ← `(Charter.Sol.Stmt.assign (Charter.Sol.Expr.ident $(strLit acc)) $sy)
    return (#[(some (acc, accTy), lean)],
      #[← `(Charter.Sol.Stmt.decl $accSty $(strLit acc) $sinit),
        ← `(Charter.Sol.Stmt.requireErr (Charter.Sol.Expr.binOp .le $len $sb) $(strLit e)),
        ← `(Charter.Sol.Stmt.forLoop $(strLit idx) $len
            ($elem :: ($(← quoteList solBody) ++ [$update])))])
  else if k == ``forRangeS then
    -- forRange i in n { body }: a loop of the literal count n, with i : UInt256 in the body.
    let x : Ident := ⟨s[1]⟩
    let nTok : TSyntax `num := ⟨s[3]⟩
    let (leanBody, solBody) ← transBlock c (s[5].getArgs.map (⟨·⟩))
    let bodyTerm ← foldSteps leanBody
    let idx := mkIdent (x.getId.appendAfter "Index")
    let lean ← `(Charter.Contract.forRange $nTok fun $idx =>
        match Charter.Word.ofNat? (α := Charter.UInt256) $idx with
        | some ($x : Charter.UInt256) => $bodyTerm
        | none => pure ())
    let nSol ← `(Charter.Sol.Expr.lit $nTok)
    let sty ← quoteType .uint256
    let elem ← `(Charter.Sol.Stmt.decl $sty $(strLit x) (Charter.Sol.Expr.ident $(strLit idx)))
    return (#[(none, lean)],
      #[← `(Charter.Sol.Stmt.forLoop $(strLit idx) $nSol ($elem :: $(← quoteList solBody)))])
  else if k == ``foldRangeS then
    -- foldRange acc : T := init for i in n { body; yield v }: a fold of the literal count n,
    -- with i : UInt256 in the body.
    let acc : Ident := ⟨s[1]⟩
    let accTy : Term := ⟨s[3]⟩
    let (linit, sinit) ← transExpr c ⟨s[5]⟩
    let x : Ident := ⟨s[7]⟩
    let nTok : TSyntax `num := ⟨s[9]⟩
    let stmts := s[11].getArgs
    let some last := stmts.back? | throwErrorAt s "contract: a foldRange body ends with `yield e`"
    unless (unchoice last).getKind == ``yieldS do
      throwErrorAt last "contract: a foldRange body ends with `yield e`"
    let (ly, sy) ← transExpr c ⟨(unchoice last)[1]⟩
    let inner := stmts.pop
    let (leanBody, solBody) ← if inner.isEmpty then pure (#[], #[])
      else transBlock c (inner.map (⟨·⟩))
    let bodyTerm ← foldSteps (leanBody.push (none, ← `(pure $ly)))
    let accSty ← quoteType (← elabSolType c accTy)
    let sty ← quoteType .uint256
    let idx := mkIdent (x.getId.appendAfter "Index")
    let lean ← `(Charter.Contract.foldRange $nTok $linit
        fun $idx ($acc : $accTy) =>
          match Charter.Word.ofNat? (α := Charter.UInt256) $idx with
          | some ($x : Charter.UInt256) => $bodyTerm
          | none => pure $acc)
    let nSol ← `(Charter.Sol.Expr.lit $nTok)
    let elem ← `(Charter.Sol.Stmt.decl $sty $(strLit x) (Charter.Sol.Expr.ident $(strLit idx)))
    let update ← `(Charter.Sol.Stmt.assign (Charter.Sol.Expr.ident $(strLit acc)) $sy)
    return (#[(some (acc, accTy), lean)],
      #[← `(Charter.Sol.Stmt.decl $accSty $(strLit acc) $sinit),
        ← `(Charter.Sol.Stmt.forLoop $(strLit idx) $nSol
            ($elem :: ($(← quoteList solBody) ++ [$update])))])
  else if k == ``callS then
    let fn : Ident := ⟨s[0]⟩
    let parts ← (exprArgs s[2]).mapM (transExpr c)
    let leanFn := mkIdent (c.cname ++ fn.getId)
    return (#[(none, ← `($leanFn:ident $(mkIdent `im) $(parts.map (·.1))*))],
      #[← `(Charter.Sol.Stmt.exprStmt
        (Charter.Sol.Expr.call $(strLit fn) $(← quoteList (parts.map (·.2)))))])
  else if k == ``letPairS then
    let okId : Ident := ⟨s[2]⟩
    let okTy : Term := ⟨s[4]⟩
    let outId : Ident := ⟨s[6]⟩
    let outTy : Term := ⟨s[8]⟩
    let rhs := unchoice s[11]
    unless rhs.getKind == ``staticSelTryR do
      throwErrorAt rhs "contract: a `let (…, …) ←` statement only supports `tryStaticcallSelector`"
    let (lt, st) ← transExpr c ⟨rhs[1]⟩
    let (lsel, ssel) ← transExpr c ⟨rhs[2]⟩
    let parts ← (exprArgs rhs[4]).mapM (transExpr c)
    let argsData ← `(Charter.abiTuple [$(← parts.mapM fun (l, _) => `(Charter.AbiType.part $l)),*])
    let tmp := mkIdent (okId.getId.appendAfter "AndOut")
    return (#[
        (some (tmp, ← `(Bool × ByteArray)),
          ← `(Charter.Contract.tryStaticCallSelector $lt $lsel $argsData)),
        (some (okId, okTy), ← `(pure ($tmp.1 : $okTy))),
        (some (outId, outTy), ← `(pure ($tmp.2 : $outTy)))],
      #[← `(Charter.Sol.Stmt.tryStaticCall $(strLit okId) $(strLit outId) $st
          (Charter.Sol.Expr.encodeWithSelector $ssel $(← quoteList (parts.map (·.2)))))])
  else if k == ``retPairS then
    let (l1, s1) ← transExpr c ⟨s[2]⟩
    let (l2, s2) ← transExpr c ⟨s[4]⟩
    return (#[(none, ← `(pure ($l1, $l2)))],
      #[← `(Charter.Sol.Stmt.retMulti [$s1, $s2])])
  else if k == ``ifElseS then
    let (lc, sc) ← transExpr c ⟨s[1]⟩
    let (leanT, solT) ← transBlock c (s[3].getArgs.map (⟨·⟩))
    let (leanE, solE) ← transBlock c (s[7].getArgs.map (⟨·⟩))
    let tTerm ← foldSteps leanT
    let eTerm ← foldSteps leanE
    return (#[(none, ← `(if $lc then $tTerm else $eTerm))],
      #[← `(Charter.Sol.Stmt.ifThenElse $sc $(← quoteList solT) $(← quoteList solE))])
  else
    match stx with
    | `(charter_stmt| let $x : $ty ← $rhs) => do
      let (lean, sol) ← transRhs c x ty rhs
      return (#[(some (x, ty), lean)], sol)
    | `(charter_stmt| if $cond { $body* }) => do
      let (lc, sc) ← transExpr c cond
      let (leanBody, solBody) ← transBlock c body
      let bodyTerm ← foldSteps leanBody
      return (#[(none, ← `(if $lc then $bodyTerm else pure ()))],
        #[← `(Charter.Sol.Stmt.ifThen $sc $(← quoteList solBody))])
    | `(charter_stmt| return $v) => do
      let (lv, sv) ← transExpr c v
      return (#[(none, ← `(pure $lv))], #[← `(Charter.Sol.Stmt.ret $sv)])
    | _ => throwErrorAt stx "contract: not a statement form of the contract surface"

/-- A block: the Lean steps and the `Sol.Stmt` terms of its statements, in order. -/
partial def transBlock (c : Ctx) (body : Array (TSyntax `charter_stmt)) :
    TermElabM (Array Step × Array Term) := do
  let mut lean := #[]
  let mut sol := #[]
  for st in body do
    let (l, so) ← transStmt c st
    lean := lean ++ l
    sol := sol ++ so
  if lean.isEmpty then lean := #[(none, ← `(pure ()))]
  return (lean, sol)

end

/-! ## Mutability -/

/-- The Solidity mutability that a statement needs: 0 for `pure`, 1 for `view`, 2 for a state
change. A write, an event, a token call (including `tokenTransfer`), `callValue` and an external
call (`call`, `callSelector`) change state; a storage read, `caller`, `selfAddress`, `chainId`,
`timestamp`, `gasPrice`, `msgValue`, `hasCode`, a non-reverting `tryStaticcallSelector`, a static
call (`staticcall`, `staticcallSelector`) and a reference to an immutable read it; a library call
is `pure` unless the library declared that function `view` (a declared library's stub is `public
pure`/`public view` to match); `ecrecover` is `pure`; an internal call needs what the callee needs
(`known`, the functions declared before it), and an unknown callee changes state. -/
partial def mutLevel (imms : Array Name) (known : Array (Name × Nat))
    (libViews : Array (String × Bool)) (s₀ : Syntax) : Nat :=
  let s := unchoice s₀
  let k := s.getKind
  let here : Nat :=
    if k == ``writeS || k == ``writeAtS || k == ``emitS || k == ``transferS
        || k == ``tokenTransferS || k == ``callR || k == ``callSelR || k == ``arrWriteS
        || k == ``callValueR then 2
    else if k == ``readR || k == ``readAtR || k == ``callerR || k == ``selfR || k == ``arrReadR
        || k == ``chainIdR || k == ``timestampR || k == ``gasPriceR || k == ``msgValueR
        || k == ``hasCodeR || k == ``staticSelTryR || k == ``isAuthR then 1
    else if k == ``fnR || k == ``callS then
      ((known.find? (·.1 == s[0].getId)).map (·.2)).getD 2
    else if s.isIdent && imms.contains s.getId then 1
    else if k == ``staticR || k == ``staticSelR then 1
    else if k == ``libR then
      if (libViews.find? fun (name, _) => name == s!"{s[1].getId}.{s[2].getId}").map (·.2)
          |>.getD false
      then 1 else 0
    else 0
  s.getArgs.foldl (fun acc a => max acc (mutLevel imms known libViews a)) here

/-! ## The command -/

/-- Elaborate a command written as text. The command uses it for the `Immutables` structure,
whose fields come from the declarations. -/
def elabCommandText (text : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command text with
  | .ok stx => elabCommand stx
  | .error msg => throwError "contract: generated command does not parse: {msg}\n{text}"

/-- The binders of a function or an event. -/
def binders (bs : Array Syntax) : Array (Ident × Term) :=
  bs.map fun b => (⟨b[1]⟩, ⟨b[3]⟩)

/-- The binders of an event: its name, its type, and whether it is `indexed`. -/
def eventBinders (bs : Array Syntax) : Array (Ident × Term × Bool) :=
  bs.map fun b =>
    if b.getArgs.size == 6 then (⟨b[2]⟩, ⟨b[4]⟩, true) else (⟨b[1]⟩, ⟨b[3]⟩, false)

@[command_elab contractCmd]
def elabContract : CommandElab := fun stx => do
  let cName : Ident := ⟨stx[1]⟩
  let st : Ident := ⟨stx[3]⟩
  let err : Ident := ⟨stx[5]⟩
  let decls := stx[6].getArgs
  let ns := cName.getId
  let storage ← liftCoreM <| realizeGlobalConstNoOverload st
  let errors ← liftCoreM <| realizeGlobalConstNoOverload err
  let imms : Array (Ident × Term) := decls.filterMap fun d =>
    if d.getKind == ``immD then some (⟨d[1]⟩, ⟨d[3]⟩) else none
  -- The immutables structure.
  let fieldText := String.join (imms.toList.map fun (x, ty) =>
    s!"  {x.getId} : {ty.raw.reprint.getD (toString ty.raw)}\n")
  elabCommandText s!"structure {ns ++ `Immutables} where\n{fieldText}"
  -- The constants: one Lean definition each.
  let consts : Array (Ident × Term × TSyntax `num × Bool) := decls.filterMap fun d =>
    if d.getKind == ``constD then some (⟨d[2]⟩, ⟨d[4]⟩, ⟨d[6]⟩, !d[0].isNone) else none
  for (x, ty, n, _) in consts do
    elabCommand (← `(def $(mkIdent (ns ++ x.getId)) : $ty := $n))
  let structs ← IO.mkRef ({} : StructTable)
  let optionTypes ← IO.mkRef (#[] : Array (Name × Sol.SolType))
  let libNames : Array Name := decls.filterMap fun d =>
    if d.getKind == ``libD then some d[2].getId else none
  let libViews : Array (String × Bool) := decls.filterMap fun d =>
    if d.getKind == ``libD then some (s!"{d[2].getId}.{d[3].getId}", !d[1].isNone) else none
  let ctx : Ctx := { cname := ns, storage, errors, immutables := imms.map (·.1.getId), structs,
                     libraries := libNames, constants := consts.map (·.1.getId), optionTypes }
  let mut solFns : Array Term := #[]
  let mut known : Array (Name × Nat) := #[]
  let mut solEvents : Array Term := #[]
  let mut libGroups : Array (String × Array Term) := #[]
  let mut ctorParamsExtra : Array Term := #[]
  let mut ctorBodyExtra : Array Term := #[]
  let mut hasReceiveFlag : Bool := false
  for d in decls do
    if d.getKind == ``eventD then
      let ev : Ident := ⟨d[1]⟩
      let params ← liftTermElabM <| (eventBinders d[2].getArgs).mapM fun (x, ty, indexed) => do
        quoteEventParam x.getId.toString (← elabSolType ctx ty) indexed
      let paramList ← liftTermElabM <| quoteList params
      solEvents := solEvents.push (← liftTermElabM
        `(({ name := $(strLit ev), params := $paramList } : Charter.Sol.EventDecl)))
    else if d.getKind == ``ctorD then
      -- constructor binders { body }: the program `C.init` and the Solidity constructor body
      let bs := binders d[1].getArgs
      let body : Array (TSyntax `charter_stmt) := d[3].getArgs.map (⟨·⟩)
      let (leanBody, solBody) ← liftTermElabM <| transBlock ctx body
      let bodyTerm ← liftTermElabM <| foldSteps leanBody
      let leanBinders ← bs.mapM fun (x, ty) => `(Lean.Parser.Term.bracketedBinderF| ($x : $ty))
      let immTy := mkIdent (ns ++ `Immutables)
      elabCommand (← `(def $(mkIdent (ns ++ `init)) ($(mkIdent `im) : $immTy) $leanBinders* :
          Charter.Contract $(mkIdent storage) $(mkIdent errors) Unit := $bodyTerm))
      ctorParamsExtra := ctorParamsExtra ++ (← liftTermElabM <| bs.mapM fun (x, ty) => do
        quoteParam x.getId.toString (← elabSolType ctx ty))
      ctorBodyExtra := ctorBodyExtra ++ solBody
    else if d.getKind == ``libD then
      -- library (view)? L fn (p1 : T1) ... : R; two decls of the same L merge into one
      -- `library` block (`Sol.LibraryDecl.functions`), in declaration order.
      let isView := !d[1].isNone
      let lib : Ident := ⟨d[2]⟩
      let fn : Ident := ⟨d[3]⟩
      let bs := binders d[4].getArgs
      let fnTerm ← liftTermElabM do
        let params ← bs.mapM fun (px, pty) => do quoteParam px.getId.toString (← elabSolType ctx pty)
        let paramList ← quoteList params
        let rty ← quoteType (← elabSolType ctx ⟨d[6]⟩)
        let viewTerm : Term ← if isView then `(true) else `(false)
        `(({ function := $(strLit fn), params := $paramList, result := $rty, view := $viewTerm } :
            Charter.Sol.LibraryFn))
      let name := lib.getId.toString
      match libGroups.findIdx? (·.1 == name) with
      | some i => libGroups := libGroups.set! i (name, libGroups[i]!.2.push fnTerm)
      | none => libGroups := libGroups.push (name, #[fnTerm])
    else if d.getKind == ``fnD then
      -- (internal)? (payable)? function f binders [: R] { body }
      let internal := !d[0].isNone
      let payable := !d[1].isNone
      unless !(internal && payable) do
        throwErrorAt d "contract: a function is at most one of `internal` and `payable`"
      let fn : Ident := ⟨d[3]⟩
      let bs := binders d[4].getArgs
      let retNode : Option Syntax := if d[5].isNone then none else some (
        let n := d[5][1]
        if n.getKind == choiceKind then
          (n.getArgs.find? (·.getKind == ``resultPair)).getD n[0]
        else n)
      let retTerms : Array Term ← match retNode with
        | none => pure #[]
        | some rn =>
          if rn.getKind == ``resultSingle then pure #[(⟨rn[0]⟩ : Term)]
          else if rn.getKind == ``resultPair then pure #[(⟨rn[1]⟩ : Term), (⟨rn[3]⟩ : Term)]
          else throwErrorAt rn "contract: unknown function result form"
      let body : Array (TSyntax `charter_stmt) := d[7].getArgs.map (⟨·⟩)
      let retTy ← match retTerms with
        | #[] => `(Unit)
        | #[r] => pure r
        | #[r1, r2] => `($r1 × $r2)
        | _ => throwErrorAt stx "contract: a function result is one type or a pair"
      let (leanBody, solBody) ← liftTermElabM <| transBlock ctx body
      let bodyTerm ← liftTermElabM <| foldSteps leanBody
      let leanBinders ← bs.mapM fun (x, ty) => `(Lean.Parser.Term.bracketedBinderF| ($x : $ty))
      let immTy := mkIdent (ns ++ `Immutables)
      elabCommand (← `(def $(mkIdent (ns ++ fn.getId)) ($(mkIdent `im) : $immTy) $leanBinders* :
          Charter.Contract $(mkIdent storage) $(mkIdent errors) $retTy := $bodyTerm))
      let solFn ← liftTermElabM do
        let params ← bs.mapM fun (x, ty) => do quoteParam x.getId.toString (← elabSolType ctx ty)
        let retSolTerms ← retTerms.mapM fun r => do quoteType (← elabSolType ctx r)
        let retSol ← quoteList retSolTerms
        let vis ← if internal then `(Charter.Sol.Visibility.internal)
          else `(Charter.Sol.Visibility.external)
        let bodyList ← quoteList solBody
        let paramList ← quoteList params
        let level := body.foldl (fun acc st =>
          max acc (mutLevel (imms.map (·.1.getId)) known libViews st.raw)) 0
        let mutLit := Syntax.mkStrLit
          (if payable then "" else if level == 0 then "pure" else if level == 1 then "view" else "")
        let payableTerm : Term ← if payable then `(true) else `(false)
        `(({ name := $(strLit fn), vis := $vis, params := $paramList, body := $bodyList,
             results := $retSol, mutability := $mutLit, payable := $payableTerm } :
            Charter.Sol.Function))
      solFns := solFns.push solFn
      known := known.push (fn.getId,
        body.foldl (fun acc st => max acc (mutLevel (imms.map (·.1.getId)) known libViews st.raw)) 0)
    else if d.getKind == ``receiveD then
      hasReceiveFlag := true
  -- The storage variables, the immutables, the constructor, the errors and the structs.
  let solDef ← liftTermElabM do
    let env ← getEnv
    let storageVars ← (getStructureFields env storage).mapM fun f => do
      let proj ← getConstInfo (storage ++ f)
      let ty ← forallTelescope proj.type fun _ body => pure body
      let sty ← quoteType (← solType structs ty)
      `(({ name := $(Syntax.mkStrLit f.toString), ty := $sty } : Charter.Sol.StateVar))
    let immVars ← imms.mapM fun (x, ty) => do
      let sty ← quoteType (← elabSolType ctx ty)
      `(({ name := $(strLit x), ty := $sty, immutable := true } : Charter.Sol.StateVar))
    let constVars ← consts.mapM fun (x, ty, n, pub) => do
      let sty ← quoteType (← elabSolType ctx ty)
      let pubTerm : Term ← if pub then `(true) else `(false)
      `(({ name := $(strLit x), ty := $sty, value := some $n, isPublic := $pubTerm } :
          Charter.Sol.StateVar))
    let ctorParams ← imms.mapM fun (x, ty) => do
      quoteParam (x.getId.toString ++ "_") (← elabSolType ctx ty)
    let ctorAssigns ← imms.mapM fun (x, _) =>
      `(Charter.Sol.Stmt.assign (Charter.Sol.Expr.ident $(strLit x))
        (Charter.Sol.Expr.ident $(Syntax.mkStrLit (x.getId.toString ++ "_"))))
    let some (.inductInfo ind) := env.find? errors
      | throwError "contract: {errors} is not an inductive type"
    let errDecls ← ind.ctors.toArray.mapM fun ctor =>
      `(({ name := $(Syntax.mkStrLit ctor.getString!) } : Charter.Sol.ErrorDecl))
    let table ← structs.get
    let structDecls ← table.structs.mapM fun (n, fs) => do
      let fields ← fs.mapM fun (f, t) => quoteParam f t
      `(({ name := $(Syntax.mkStrLit n.getString!), fields := $(← quoteList fields) } :
          Charter.Sol.StructDecl))
    let enumDecls ← table.enums.mapM fun (n, ms) => do
      `(({ name := $(Syntax.mkStrLit n.getString!),
           members := $(← quoteList (ms.map fun m => (Syntax.mkStrLit m : Term))) } :
          Charter.Sol.EnumDecl))
    let iface ← `(({ name := "IERC20", functions :=
      [("transferFrom", [{ name := "from", ty := .address }, { name := "to", ty := .address },
          { name := "amount", ty := .uint256 }]),
       ("transfer", [{ name := "to", ty := .address }, { name := "amount", ty := .uint256 }])] } :
      Charter.Sol.InterfaceDecl))
    let nameLit := Syntax.mkStrLit ns.getString!
    let errList ← quoteList errDecls
    let eventList ← quoteList solEvents
    let structList ← quoteList structDecls
    let varList ← quoteList (constVars ++ storageVars ++ immVars)
    let ctorParamList ← quoteList (ctorParams ++ ctorParamsExtra)
    let ctorBodyList ← quoteList (ctorAssigns ++ ctorBodyExtra)
    let enumList ← quoteList enumDecls
    let libDecls ← libGroups.mapM fun (name, fns) => do
      `(({ name := $(Syntax.mkStrLit name), functions := $(← quoteList fns) } :
          Charter.Sol.LibraryDecl))
    let libList ← quoteList libDecls
    let fnList ← quoteList solFns
    let hasReceiveTerm : Term ← if hasReceiveFlag then `(true) else `(false)
    `(({ name := $nameLit
         license := "UNLICENSED"
         enums := $enumList
         interfaces := [$iface]
         libraries := $libList
         errors := $errList
         events := $eventList
         structs := $structList
         stateVars := $varList
         ctorParams := $ctorParamList
         ctorBody := $ctorBodyList
         functions := $fnList
         hasReceive := $hasReceiveTerm } : Charter.Sol.Contract))
  elabCommand (← `(def $(mkIdent (ns ++ `sol)) : Charter.Sol.Contract := $solDef))

end Charter.Command
