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
  | and | or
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
  /-- An expression statement, such as a call of an internal function. -/
  | exprStmt (e : Expr)
  /-- `return e;`. -/
  | ret (e : Expr)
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

/-- An event. -/
structure EventDecl where
  name : String
  params : List Param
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
when that is given. -/
structure StateVar where
  name : String
  ty : SolType
  immutable : Bool := false
  value : Option Nat := none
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
  result : Option SolType := none
  /-- `pure`, `view`, or empty for a function that changes state. -/
  mutability : String := ""
  body : List Stmt
  deriving Repr

/-- An interface whose functions each return one `bool`, the shape a token call needs. -/
structure InterfaceDecl where
  name : String
  functions : List (String × List Param)
  deriving Repr

/-- One function of a linked library: its name, one parameter and one result. -/
structure LibraryFn where
  function : String
  param : SolType
  result : SolType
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

/-- Whether a value of the type needs a data location (`memory`) as a local or a parameter. -/
def SolType.isReference : SolType → Bool
  | .bytes | .string | .array .. | .dynArray _ | .named _ => true
  | _ => false

/-- The type with its data location, for a local or a parameter. -/
def SolType.printLocal (t : SolType) : String :=
  if t.isReference then s!"{t.print} memory" else t.print

def BinOp.print : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!="
  | .and => "&&" | .or => "||"

partial def Expr.print : Expr → String
  | .lit n => toString n
  | .litBool b => if b then "true" else "false"
  | .ident n => n
  | .member e f => s!"{e.print}.{f}"
  | .index e k => s!"{e.print}[{k.print}]"
  | .msgSender => "msg.sender"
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
where
  /-- The hex digits of `n`, zero-padded on the left to at least `digits` long (lowercase, no
  `0x` prefix): the literal form Solidity needs for a fixed-size value such as a selector. -/
  hexPad (n digits : Nat) : String :=
    let s := String.ofList (Nat.toDigits 16 n)
    String.ofList (List.replicate (digits - s.length) '0') ++ s

partial def Stmt.print (ind : String) : Stmt → String
  | .decl t n v => s!"{ind}{t.printLocal} {n} = {v.print};\n"
  | .assign l v => s!"{ind}{l.print} = {v.print};\n"
  | .uncheckedAssign l v => s!"{ind}unchecked \{ {l.print} = {v.print}; }\n"
  | .requireErr c e => s!"{ind}if (!({c.print})) revert {e}();\n"
  | .revertErr e => s!"{ind}revert {e}();\n"
  | .emit ev args => s!"{ind}emit {ev}({", ".intercalate (args.map Expr.print)});\n"
  | .ifThen c body =>
    s!"{ind}if ({c.print}) \{\n" ++ String.join (body.map (Stmt.print (ind ++ "    "))) ++ s!"{ind}}\n"
  | .forLoop i n body =>
    s!"{ind}for (uint256 {i} = 0; {i} < {n.print}; ++{i}) \{\n"
      ++ String.join (body.map (Stmt.print (ind ++ "    "))) ++ s!"{ind}}\n"
  | .tokenCall fn tok args e =>
    s!"{ind}if (!IERC20({tok.print}).{fn}({", ".intercalate (args.map Expr.print)})) revert {e}();\n"
  | .extCall out tgt d e =>
    s!"{ind}(bool {out}Ok, bytes memory {out}) = {tgt.print}.call({d.print});\n"
      ++ s!"{ind}if (!{out}Ok) revert {e}();\n"
  | .staticCall out tgt d e =>
    s!"{ind}(bool {out}Ok, bytes memory {out}) = {tgt.print}.staticcall({d.print});\n"
      ++ s!"{ind}if (!{out}Ok) revert {e}();\n"
  | .exprStmt e => s!"{ind}{e.print};\n"
  | .ret e => s!"{ind}return {e.print};\n"

def Param.print (p : Param) : String := s!"{p.ty.printLocal} {p.name}"

def Function.print (f : Function) : String :=
  let vis := if f.vis == .external then "external" else "internal"
  let ret := match f.result with
    | some t => s!" returns ({t.printLocal})"
    | none => ""
  let modifier := if f.mutability.isEmpty then "" else " " ++ f.mutability
  s!"    function {f.name}({", ".intercalate (f.params.map Param.print)}) {vis}{modifier}{ret} \{\n"
    ++ String.join (f.body.map (Stmt.print "        ")) ++ "    }\n"

def StateVar.print (v : StateVar) : String :=
  match v.value with
  | some n => s!"    {v.ty.print} internal constant {v.name} = {n};\n"
  | none =>
    if v.immutable then s!"    {v.ty.print} internal immutable {v.name};\n"
    else s!"    {v.ty.print} internal {v.name};\n"

/-- The source text of the contract file. -/
def Contract.print (c : Contract) : String :=
  let ifaces := String.join (c.interfaces.map fun i =>
    s!"interface {i.name} \{\n" ++ String.join (i.functions.map fun (fn, ps) =>
      s!"    function {fn}({", ".intercalate (ps.map Param.print)}) external returns (bool);\n")
      ++ "}\n\n")
  let libFn (name : String) (f : LibraryFn) : String :=
    s!"    function {f.function}({f.param.printLocal} input) public pure returns ({f.result.printLocal}) \{\n"
      ++ s!"        (input);\n        revert(\"{name}: library not linked\");\n    }\n"
  let libs := String.join (c.libraries.map fun l =>
    s!"library {l.name} \{\n" ++ String.join (l.functions.map (libFn l.name)) ++ "}\n\n")
  let errors := String.join (c.errors.map fun e => s!"    error {e.name}();\n")
  let events := String.join (c.events.map fun e =>
    s!"    event {e.name}({", ".intercalate (e.params.map fun p => s!"{p.ty.print} {p.name}")});\n")
  let enums := String.join (c.enums.map fun e =>
    s!"    enum {e.name} \{ {", ".intercalate e.members} }\n")
  let structs := String.join (c.structs.map fun s =>
    s!"    struct {s.name} \{\n" ++ String.join (s.fields.map fun p => s!"        {p.ty.print} {p.name};\n")
      ++ "    }\n")
  let vars := String.join (c.stateVars.map StateVar.print)
  let ctor := s!"    constructor({", ".intercalate (c.ctorParams.map Param.print)}) \{\n"
    ++ String.join (c.ctorBody.map (Stmt.print "        ")) ++ "    }\n"
  let fns := String.join (c.functions.map fun f => "\n" ++ f.print)
  s!"// SPDX-License-Identifier: {c.license}\npragma solidity 0.8.31;\n\n{ifaces}{libs}"
    ++ s!"contract {c.name} \{\n{errors}{events}{enums}{structs}{vars}\n{ctor}{fns}}\n"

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
