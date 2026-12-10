/-
  The Solidity syntax tree that the `contract` command emits, and its printer. The tree has one
  form for each construct of `Charter/Contract.lean` (`Construct.toSolidity` gives the same
  forms as text) and the declarations a contract file needs: custom errors, events, structs,
  storage variables, immutables, a constructor, and external and internal functions.
  Design record: armada-laconic `labbook/2026-11-20-temper-and-the-dsl.md` §3 (`contract`
  generates the `SolAst` term). The printer writes every binary operation in parentheses, so
  printing needs no precedence table. The compiler profile is solc 0.8.31.
-/

namespace Charter.Sol

/-- A Solidity type. -/
inductive SolType where
  | uint256
  /-- `uintN` for a width other than 256. -/
  | uint (bits : Nat)
  | address
  | bool
  | bytes32
  | bytes4
  | bytes
  | string
  /-- `mapping(key => value)`. -/
  | mapping (key value : SolType)
  /-- `T[n]`. -/
  | array (elem : SolType) (n : Nat)
  /-- `T[]`. -/
  | dynArray (elem : SolType)
  /-- A struct of this contract, by name. -/
  | named (name : String)
  deriving Repr, BEq, Inhabited

/-- A binary operator. Arithmetic is the plain operator; the checked constructs emit their own
checks around an `unchecked` block. -/
inductive BinOp where
  | add | sub | mul | div | mod
  | lt | le | gt | ge | eq | ne
  | and | or | bitOr
  deriving Repr, BEq

/-- An expression. -/
inductive Expr where
  | lit (n : Nat)
  | litBool (b : Bool)
  | ident (name : String)
  /-- `e.field`. -/
  | member (e : Expr) (field : String)
  /-- `e[k]`. -/
  | index (e k : Expr)
  | msgSender
  /-- `msg.value`. -/
  | msgValue
  | addressThis
  /-- `block.chainid`. -/
  | chainId
  /-- `block.timestamp`. -/
  | timestamp
  /-- `tx.gasprice`. -/
  | gasPrice
  | binOp (op : BinOp) (l r : Expr)
  | not (e : Expr)
  /-- `type(uint256).max`. -/
  | maxUint256
  /-- `abi.encode(args)`. -/
  | abiEncode (args : List Expr)
  /-- `abi.decode(data, (ty))`. -/
  | abiDecode (data : Expr) (ty : SolType)
  /-- A call of an internal function. -/
  | call (fn : String) (args : List Expr)
  /-- `S(args)`: a struct value. -/
  | structLit (name : String) (args : List Expr)
  /-- `T(e)`: a conversion to a narrower or wider integer type. -/
  | cast (ty : SolType) (e : Expr)
  /-- `[a, b]`: a fixed-size array value. -/
  | arrayLit (elems : List Expr)
  /-- `new T[](n)`: a memory array of `n` elements. -/
  | newArray (elem : SolType) (n : Expr)
  /-- `(c ? a : b)`: a conditional expression. -/
  | cond (c a b : Expr)
  /-- `bytes4(0x…)`: a selector literal, printed in hex. -/
  | bytes4Lit (n : Nat)
  /-- `abi.encodeWithSelector(sel, args)`: a selector-prefixed call's calldata. -/
  | encodeWithSelector (sel : Expr) (args : List Expr)
  /-- `(uint256(1) << e)`: the bit `e` alone, set (used to build a bitmask). -/
  | shl (e : Expr)
  /-- A string literal, Solidity-quoted on print (`Command.lean`'s `strE`). -/
  | strLit (s : String)
  deriving Repr, Inhabited

/-- A statement. -/
inductive Stmt where
  /-- `T x = e;`. -/
  | decl (ty : SolType) (name : String) (value : Expr)
  /-- `lhs = e;`. -/
  | assign (lhs value : Expr)
  /-- `unchecked { lhs = e; }`. -/
  | uncheckedAssign (lhs value : Expr)
  /-- `if (!(cond)) revert E();`: the `require` construct. -/
  | requireErr (cond : Expr) (err : String)
  /-- `revert E();`. -/
  | revertErr (err : String)
  /-- `emit Ev(args);`. -/
  | emit (event : String) (args : List Expr)
  /-- `if (cond) { body }`. -/
  | ifThen (cond : Expr) (body : List Stmt)
  /-- `for (uint256 i = 0; i < n; ++i) { body }`. -/
  | forLoop (index : String) (n : Expr) (body : List Stmt)
  /-- `SafeERC20.fn(IERC20(token), args);` with a revert on failure. -/
  | tokenCall (fn : String) (token : Expr) (args : List Expr) (err : String)
  /-- `(bool ok, bytes memory out) = target.call(data); if (!ok) revert E();`. -/
  | extCall (out : String) (target data : Expr) (err : String)
  /-- `(bool ok, bytes memory out) = target.staticcall(data); if (!ok) revert E();`. -/
  | staticCall (out : String) (target data : Expr) (err : String)
  /-- `if (cond) { then } else { else }`. -/
  | ifThenElse (cond : Expr) (thenBody elseBody : List Stmt)
  /-- `(bool ok, bytes memory out) = target.call{value: val}(data); if (!ok) revert E();`. -/
  | extCallValue (out : String) (target val data : Expr) (err : String)
  /-- `(bool ok, bytes memory out) = target.staticcall(data);`, with no revert on failure: the
  non-reverting `tryStaticcallSelector` form. -/
  | tryStaticCall (ok out : String) (target data : Expr)
  /-- An expression statement, such as a call of an internal function. -/
  | exprStmt (e : Expr)
  /-- `return e;`. -/
  | ret (e : Expr)
  /-- `return (e₁, e₂, …);`: a function with more than one declared result. -/
  | retMulti (es : List Expr)
  deriving Repr, Inhabited

/-- A named, typed parameter or field. -/
structure Param where
  name : String
  ty : SolType
  deriving Repr

/-- A custom error with no arguments. -/
structure ErrorDecl where
  name : String
  deriving Repr

/-- One parameter of an event; `indexed` when it is also a log topic. -/
structure EventParam where
  name : String
  ty : SolType
  indexed : Bool := false
  deriving Repr

/-- An event. -/
structure EventDecl where
  name : String
  params : List EventParam
  deriving Repr

/-- A struct. -/
structure StructDecl where
  name : String
  fields : List Param
  deriving Repr

/-- An enum, by its member names in order. -/
structure EnumDecl where
  name : String
  members : List String
  deriving Repr

/-- A storage variable; an immutable when `immutable` is true; a constant with value `value`
when that is given, printed `public` when `isPublic` is set (otherwise `internal`). -/
structure StateVar where
  name : String
  ty : SolType
  immutable : Bool := false
  value : Option Nat := none
  isPublic : Bool := false
  deriving Repr

/-- Whether a function is `external` or `internal`. -/
inductive Visibility where
  | external | internal
  deriving Repr, BEq

/-- A function. -/
structure Function where
  name : String
  vis : Visibility
  params : List Param
  results : List SolType := []
  /-- `pure`, `view`, or empty for a function that changes state. -/
  mutability : String := ""
  /-- Whether an `external` function accepts Ether (Solidity `payable`). -/
  payable : Bool := false
  body : List Stmt
  deriving Repr

/-- An interface whose functions each return one `bool`, the shape a token call needs. -/
structure InterfaceDecl where
  name : String
  functions : List (String × List Param)
  deriving Repr

/-- One function of a linked library: its name, its parameters and its result; `view` when the
real library function only reads state (solc gives a linked `view` library call that same
mutability, not `pure`). -/
structure LibraryFn where
  function : String
  params : List Param
  result : SolType
  view : Bool := false
  deriving Repr

/-- A linked library: one or more functions sharing a Solidity `library` block. The file holds a
stub whose body reverts, as armada-poc `contracts/privacy-pool/types/PoseidonLibs.sol` does; the
deploy links the real library in its place. Two `library` declarations of the same name merge
into one `LibraryDecl` (`Command.lean`'s `elabContract`), so the printer never needs to deduplicate
a name across the list. -/
structure LibraryDecl where
  name : String
  functions : List LibraryFn
  deriving Repr

/-- A source file: the interfaces it calls through, then one contract. -/
structure Contract where
  name : String
  license : String
  interfaces : List InterfaceDecl := []
  libraries : List LibraryDecl := []
  errors : List ErrorDecl := []
  events : List EventDecl := []
  enums : List EnumDecl := []
  structs : List StructDecl := []
  stateVars : List StateVar := []
  ctorParams : List Param := []
  ctorBody : List Stmt := []
  functions : List Function := []
  /-- Whether the contract declares `receive() external payable {}`. -/
  hasReceive : Bool := false
  deriving Repr

/-! ## The printer -/

def SolType.print : SolType → String
  | .uint256 => "uint256"
  | .uint bits => s!"uint{bits}"
  | .address => "address"
  | .bool => "bool"
  | .bytes32 => "bytes32"
  | .bytes4 => "bytes4"
  | .bytes => "bytes"
  | .string => "string"
  | .mapping k v => s!"mapping({k.print} => {v.print})"
  | .array e n => s!"{e.print}[{n}]"
  | .dynArray e => s!"{e.print}[]"
  | .named n => n

/-- Whether a value of the type needs a data location (`memory`) as a local or a parameter:
every reference type except an enum (Solidity's enums are value types, like `uint`/`bool`,
needing no location) — `enumNames` is the emitting contract's own enum names, since a bare
`SolType.named` does not otherwise say whether it names a struct or an enum. -/
def SolType.isReference (enumNames : List String) : SolType → Bool
  | .bytes | .string | .array .. | .dynArray _ => true
  | .named n => !enumNames.contains n
  | _ => false

/-- The type with its data location, for a local or a parameter. -/
def SolType.printLocal (enumNames : List String) (t : SolType) : String :=
  if t.isReference enumNames then s!"{t.print} memory" else t.print

def BinOp.print : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!="
  | .and => "&&" | .or => "||" | .bitOr => "|"

/-- The hex digits of `n`, zero-padded on the left to at least `digits` long (lowercase, no `0x`
prefix): the literal form Solidity needs for a fixed-size value such as a selector or a
`bytes32`/`bytes4` constant. -/
def hexPad (n digits : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (digits - s.length) '0') ++ s

/-- A Solidity double-quoted string literal of `s` (only `"` and `\` need escaping: every
character Charter ever constructs one from is itself an ASCII literal written in Lean source,
never untrusted/arbitrary bytes). -/
def quoteSolString (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c = '"' then "\\\"" else if c = '\\' then "\\\\" else String.singleton c) ++ "\""

partial def Expr.print : Expr → String
  | .lit n => toString n
  | .litBool b => if b then "true" else "false"
  | .ident n => n
  | .member e f => s!"{e.print}.{f}"
  | .index e k => s!"{e.print}[{k.print}]"
  | .msgSender => "msg.sender"
  | .msgValue => "msg.value"
  | .addressThis => "address(this)"
  | .chainId => "block.chainid"
  | .timestamp => "block.timestamp"
  | .gasPrice => "tx.gasprice"
  | .binOp op l r => s!"({l.print} {op.print} {r.print})"
  | .not e => s!"!({e.print})"
  | .maxUint256 => "type(uint256).max"
  | .abiEncode args => s!"abi.encode({", ".intercalate (args.map Expr.print)})"
  | .abiDecode d t => s!"abi.decode({d.print}, ({t.print}))"
  | .call fn args => s!"{fn}({", ".intercalate (args.map Expr.print)})"
  | .structLit n args => s!"{n}({", ".intercalate (args.map Expr.print)})"
  | .cast t e => s!"{t.print}({e.print})"
  | .arrayLit es => s!"[{", ".intercalate (es.map Expr.print)}]"
  | .newArray t n => s!"new {t.print}[]({n.print})"
  | .cond c a b => s!"({c.print} ? {a.print} : {b.print})"
  | .bytes4Lit n => s!"bytes4(0x{hexPad n 8})"
  | .encodeWithSelector sel args =>
    s!"abi.encodeWithSelector({", ".intercalate (sel.print :: args.map Expr.print)})"
  | .shl e => s!"(uint256(1) << {e.print})"
  | .strLit s => quoteSolString s

partial def Stmt.print (enumNames : List String) (ind : String) : Stmt → String
  | .decl t n v => s!"{ind}{t.printLocal enumNames} {n} = {v.print};\n"
  | .assign l v => s!"{ind}{l.print} = {v.print};\n"
  | .uncheckedAssign l v => s!"{ind}unchecked \{ {l.print} = {v.print}; }\n"
  | .requireErr c e => s!"{ind}if (!({c.print})) revert {e}();\n"
  | .revertErr e => s!"{ind}revert {e}();\n"
  | .emit ev args => s!"{ind}emit {ev}({", ".intercalate (args.map Expr.print)});\n"
  | .ifThen c body =>
    s!"{ind}if ({c.print}) \{\n"
      ++ String.join (body.map (Stmt.print enumNames (ind ++ "    "))) ++ s!"{ind}}\n"
  | .forLoop i n body =>
    s!"{ind}for (uint256 {i} = 0; {i} < {n.print}; ++{i}) \{\n"
      ++ String.join (body.map (Stmt.print enumNames (ind ++ "    "))) ++ s!"{ind}}\n"
  | .tokenCall fn tok args e =>
    s!"{ind}if (!IERC20({tok.print}).{fn}({", ".intercalate (args.map Expr.print)})) revert {e}();\n"
  | .extCall out tgt d e =>
    s!"{ind}(bool {out}Ok, bytes memory {out}) = {tgt.print}.call({d.print});\n"
      ++ s!"{ind}if (!{out}Ok) revert {e}();\n"
  | .staticCall out tgt d e =>
    s!"{ind}(bool {out}Ok, bytes memory {out}) = {tgt.print}.staticcall({d.print});\n"
      ++ s!"{ind}if (!{out}Ok) revert {e}();\n"
  | .ifThenElse c t e =>
    s!"{ind}if ({c.print}) \{\n" ++ String.join (t.map (Stmt.print enumNames (ind ++ "    ")))
      ++ s!"{ind}} else \{\n" ++ String.join (e.map (Stmt.print enumNames (ind ++ "    ")))
      ++ s!"{ind}}\n"
  | .extCallValue out tgt v d e =>
    s!"{ind}(bool {out}Ok, bytes memory {out}) = {tgt.print}.call\{value: {v.print}}({d.print});\n"
      ++ s!"{ind}if (!{out}Ok) revert {e}();\n"
  | .tryStaticCall ok out tgt d =>
    s!"{ind}(bool {ok}, bytes memory {out}) = {tgt.print}.staticcall({d.print});\n"
  | .exprStmt e => s!"{ind}{e.print};\n"
  | .ret e => s!"{ind}return {e.print};\n"
  | .retMulti es => s!"{ind}return ({", ".intercalate (es.map Expr.print)});\n"

def Param.print (enumNames : List String) (p : Param) : String :=
  s!"{p.ty.printLocal enumNames} {p.name}"

def Function.print (enumNames : List String) (f : Function) : String :=
  let vis := if f.vis == .external then "external" else "internal"
  let payableStr := if f.payable then " payable" else ""
  let ret := match f.results with
    | [] => ""
    | [t] => s!" returns ({t.printLocal enumNames})"
    | ts => s!" returns ({", ".intercalate (ts.map (SolType.printLocal enumNames))})"
  let modifier := if f.mutability.isEmpty then "" else " " ++ f.mutability
  s!"    function {f.name}({", ".intercalate (f.params.map (Param.print enumNames))}) {vis}{payableStr}{modifier}{ret} \{\n"
    ++ String.join (f.body.map (Stmt.print enumNames "        ")) ++ "    }\n"

def StateVar.print (v : StateVar) : String :=
  match v.value with
  | some n =>
    let vis := if v.isPublic then "public" else "internal"
    match v.ty with
    | .bytes32 => s!"    {v.ty.print} {vis} constant {v.name} = 0x{hexPad n 64};\n"
    | .bytes4 => s!"    {v.ty.print} {vis} constant {v.name} = bytes4(0x{hexPad n 8});\n"
    | _ => s!"    {v.ty.print} {vis} constant {v.name} = {n};\n"
  | none =>
    if v.immutable then s!"    {v.ty.print} internal immutable {v.name};\n"
    else s!"    {v.ty.print} internal {v.name};\n"

/-- The source text of the contract file. -/
def Contract.print (c : Contract) : String :=
  let enumNames := c.enums.map (·.name)
  let ifaces := String.join (c.interfaces.map fun i =>
    s!"interface {i.name} \{\n" ++ String.join (i.functions.map fun (fn, ps) =>
      s!"    function {fn}({", ".intercalate (ps.map (Param.print enumNames))}) external returns (bool);\n")
      ++ "}\n\n")
  let libFn (name : String) (f : LibraryFn) : String :=
    let mutKind := if f.view then "view" else "pure"
    -- A `view` stub also reads `block.timestamp` so solc does not suggest restricting it to
    -- `pure` (the real, linked implementation does read chain state; the stub's own revert body
    -- otherwise touches nothing, which solc would flag).
    let viewTouch := if f.view then "        block.timestamp;\n" else ""
    let silence := String.join (f.params.map fun p => s!"        ({p.name});\n")
    s!"    function {f.function}({", ".intercalate (f.params.map (Param.print enumNames))}) public {mutKind} returns ({f.result.printLocal enumNames}) \{\n"
      ++ silence ++ viewTouch ++ s!"        revert(\"{name}: library not linked\");\n    }\n"
  let libs := String.join (c.libraries.map fun l =>
    s!"library {l.name} \{\n" ++ String.join (l.functions.map (libFn l.name)) ++ "}\n\n")
  let errors := String.join (c.errors.map fun e => s!"    error {e.name}();\n")
  let events := String.join (c.events.map fun e =>
    s!"    event {e.name}({", ".intercalate (e.params.map fun p =>
      s!"{p.ty.print}{if p.indexed then " indexed" else ""} {p.name}")});\n")
  let enums := String.join (c.enums.map fun e =>
    s!"    enum {e.name} \{ {", ".intercalate e.members} }\n")
  let structs := String.join (c.structs.map fun s =>
    s!"    struct {s.name} \{\n" ++ String.join (s.fields.map fun p => s!"        {p.ty.print} {p.name};\n")
      ++ "    }\n")
  let vars := String.join (c.stateVars.map StateVar.print)
  let ctor := s!"    constructor({", ".intercalate (c.ctorParams.map (Param.print enumNames))}) \{\n"
    ++ String.join (c.ctorBody.map (Stmt.print enumNames "        ")) ++ "    }\n"
  let receive := if c.hasReceive then "    receive() external payable {}\n" else ""
  let fns := String.join (c.functions.map fun f => "\n" ++ Function.print enumNames f)
  s!"// SPDX-License-Identifier: {c.license}\npragma solidity 0.8.31;\n\n{ifaces}{libs}"
    ++ s!"contract {c.name} \{\n{errors}{events}{enums}{structs}{vars}\n{ctor}{receive}{fns}}\n"

/-! ## ABI signatures -/

/-- The canonical ABI type of a Solidity type of the contract (the Solidity ABI specification,
"Function Selector"): a struct is the tuple of its fields' types and an enum is `uint8`. A
mapping has no ABI type. -/
partial def Contract.canonical (c : Contract) : SolType → String
  | .uint256 => "uint256"
  | .uint bits => s!"uint{bits}"
  | .address => "address"
  | .bool => "bool"
  | .bytes32 => "bytes32"
  | .bytes4 => "bytes4"
  | .bytes => "bytes"
  | .string => "string"
  | .mapping .. => "mapping"
  | .array e n => s!"{c.canonical e}[{n}]"
  | .dynArray e => s!"{c.canonical e}[]"
  | .named n =>
    if c.enums.any (·.name == n) then "uint8"
    else match c.structs.find? (·.name == n) with
      | some s => "(" ++ ",".intercalate (s.fields.map fun p => c.canonical p.ty) ++ ")"
      | none => n

/-- The canonical signature `f(T₁,…)` of a function, whose keccak gives its selector; `none` when
the contract has no function of that name. Two contracts with the same signature for a function
have the same selector for it. -/
def Contract.signature (c : Contract) (fn : String) : Option String :=
  (c.functions.find? (·.name == fn)).map fun f =>
    s!"{fn}({",".intercalate (f.params.map fun p => c.canonical p.ty)})"

end Charter.Sol
