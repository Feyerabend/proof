import Enkel.Proof.Language

/-!
# Reading enkel/0

    var n;
    procedure square[x]; return x * x;
    begin
      n is 1;
      while n <= 5 do begin call square[n]; print rval; n is n + 1 end
    end.

The text becomes tokens, the tokens a tree with names, and the tree the program of
`Enkel/Proof/Language.lean`, where each name has been looked up. The grammar and the messages are those of the book, except that a name
can have only the letters `a` to `z` and `A` to `Z`. There are no proofs about this reader: `tests.py`
compares it with the one in the book.
-/

namespace Proof.Enkel.Read

/-- A line and a column, both from 1. -/
structure Pos where
  line : Nat
  col  : Nat
  deriving Inhabited

abbrev Result := Except (Pos × String)

def fail (p : Pos) (s : String) : Result α := .error (p, s)

/-! ## Words and symbols -/

inductive Kind
  | name | number | word | none
  deriving BEq, Inhabited

/-- `word` is a keyword or a symbol, and `none` the end of the file. -/
structure Token where
  kind : Kind
  text : String
  pos  : Pos
  deriving Inhabited

def keywords : List String :=
  ["const", "array", "var", "procedure", "call", "begin", "end", "if", "then", "else", "while", "do",
   "return", "print", "emit", "is", "and", "or", "xor"]

def symbols : List Char := ".,;:[]()=#<>+-*/%".toList

/-- The rest after the comment that begins at `start`, and where it is. -/
def comment (start p : Pos) : List Char → Result (List Char × Pos)
  | [] => fail start "comment is never closed"
  | '}' :: cs => .ok (cs, { p with col := p.col + 1 })
  | '\n' :: cs => comment start ⟨p.line + 1, 1⟩ cs
  | _ :: cs => comment start { p with col := p.col + 1 } cs

partial def scan (p : Pos) (ts : Array Token) : List Char → Result (Array Token)
  | [] =>
    -- What is missing at the end is missing after the last token.
    let p := match ts.back? with
      | some t => { t.pos with col := t.pos.col + t.text.length }
      | none => p
    .ok (ts.push ⟨.none, "", p⟩)
  | '\n' :: cs => scan ⟨p.line + 1, 1⟩ ts cs
  | '{' :: cs => do
    let (cs, p) ← comment p { p with col := p.col + 1 } cs
    scan p ts cs
  | c :: cs =>
    let take (k : Kind) (w : List Char) (cs : List Char) :=
      scan { p with col := p.col + w.length } (ts.push ⟨k, String.ofList w, p⟩) cs
    if c.isWhitespace then scan { p with col := p.col + 1 } ts cs
    else if c.isAlpha || c == '_' then
      let (w, cs) := (c :: cs).span fun c => c.isAlphanum || c == '_'
      take (if keywords.contains (String.ofList w) then .word else .name) w cs
    else if c.isDigit then
      let (w, cs) := (c :: cs).span Char.isDigit
      take .number w cs
    else match c, cs with
      | '<', '=' :: cs | '>', '=' :: cs => take .word [c, '='] cs
      | _, _ => if symbols.contains c then take .word [c] cs else fail p s!"unexpected character '{c}'"

/-! ## The tree with names -/

inductive Tree
  | num (p : Pos) (n : Nat)
  | name (p : Pos) (x : String)
  | elt (p : Pos) (x : String) (i : Tree)
  | neg (a : Tree)
  | bin (o : BinOp) (a b : Tree)
  | rel (o : Rel) (a b : Tree)
  deriving Inhabited

inductive Command
  | skip
  | assign (x e : Tree)
  | call (p : Pos) (f : String) (args : List Tree)
  | block (cs : List Command)
  | ite (c : Tree) (s : Command) (t : Option Command)
  | loop (c : Tree) (s : Command)
  | doLoop (s : Command) (c : Tree)
  | give (e : Option Tree)
  | print (e : Tree)
  | emit (e : Tree)
  deriving Inhabited

structure Procedure where
  name   : Token
  params : List Token
  consts : List (Token × Nat)
  locals : List Token
  body   : Command
  deriving Inhabited

structure Block where
  consts : List (Token × Nat)
  arrays : List (Token × Nat)
  vars   : List Token
  procs  : List Procedure
  body   : Command
  deriving Inhabited

/-! ## Reading tokens -/

abbrev R := StateT (List Token) Result

instance [Inhabited α] : Inhabited (R α) := ⟨pure default⟩

def peek : R Token := do return (← get).headD default

def found (t : Token) : String := if t.kind == .none then "the end of the file" else s!"'{t.text}'"

def next : R Token := modifyGet fun ts => (ts.headD default, ts.tail)

/-- Is one of these words next? -/
def at? (ws : List String) : R Bool := do
  let t ← peek
  return t.kind == .word && ws.contains t.text

def want (what : String) (ok : Token → Bool) : R Token := do
  let t ← peek
  if ok t then next else fail t.pos s!"expected {what}, found {found t}"

def word (w : String) : R Unit := discard <| want s!"'{w}'" fun t => t.kind == .word && t.text == w
def name : R Token := want "a name" (·.kind == .name)

/-- Take the word if it is next. -/
def word? (w : String) : R Bool := do
  if ← at? [w] then discard next; return true else return false

def number : R Nat := do
  let t ← want "a number" (·.kind == .number)
  let n := t.text.toNat!
  if n > 2 ^ 31 - 1 then fail t.pos s!"number too large: {t.text}"
  return n

/-- One or more, with commas between. -/
partial def list [Inhabited α] (one : R α) : R (List α) := do
  let a ← one
  if ← word? "," then return a :: (← list one) else return [a]

def mulOps : List (String × BinOp) := [("*", .mul), ("/", .div), ("%", .mod), ("and", .and)]
def addOps : List (String × BinOp) := [("+", .add), ("-", .sub), ("or", .or), ("xor", .xor)]
def relOps : List (String × Rel) :=
  [("=", .eq), ("#", .ne), ("<", .lt), ("<=", .le), (">", .gt), (">=", .ge)]

/-- The operator that comes next, if it is one of these. -/
def oper (ops : List (String × α)) : R (Option α) := do
  if ← at? (ops.map (·.1)) then return ops.lookup (← next).text else return none

/-- Operators that group to the left. -/
partial def left (part : R Tree) (ops : List (String × BinOp)) : R Tree := do go (← part)
where go (a : Tree) : R Tree := do
  match ← oper ops with
  | some o => go (.bin o a (← part))
  | none => return a

mutual
partial def expression : R Tree := left (left factor mulOps) addOps

partial def factor : R Tree := do
  let t ← peek
  if t.kind == .name then place
  else if t.kind == .number then return .num t.pos (← number)
  else if ← word? "(" then let e ← expression; word ")"; return e
  else if ← word? "-" then return .neg (← factor)
  else fail t.pos s!"expected a value, found {found t}"

partial def place : R Tree := do
  let x ← name
  if ← word? "." then
    let t ← peek
    if t.kind == .name then return .elt x.pos x.text (.name t.pos (← next).text)
    else if t.kind == .number then return .elt x.pos x.text (.num t.pos (← number))
    else if ← word? "(" then let e ← expression; word ")"; return .elt x.pos x.text e
    else fail t.pos s!"expected an index, found {found t}"
  else return .name x.pos x.text
end

def condition : R Tree := do
  let a ← expression
  match ← oper relOps with
  | some o => return .rel o a (← expression)
  | none => return a

mutual
partial def command : R Command := do
  if (← peek).kind == .name then
    let x ← place
    word "is"
    return .assign x (← expression)
  else if ← word? "call" then
    let f ← name
    word "["
    let args ← if ← at? ["]"] then pure [] else list expression
    word "]"
    return .call f.pos f.text args
  else if ← word? "begin" then
    let cs ← commands
    word "end"
    return .block cs
  else if ← word? "if" then
    let c ← condition
    word "then"
    let s ← command
    if ← word? "else" then return .ite c s (some (← command)) else return .ite c s none
  else if ← word? "while" then
    let c ← condition
    word "do"
    return .loop c (← command)
  else if ← word? "do" then
    let s ← command
    word "while"
    return .doLoop s (← condition)
  else if ← word? "return" then
    if (← at? [";", "end", "else", "while", "."]) || (← peek).kind == .none then return .give none
    else return .give (some (← expression))
  else if ← word? "print" then return .print (← expression)
  else if ← word? "emit" then return .emit (← expression)
  else return .skip

partial def commands : R (List Command) := do
  let c ← command
  if ← word? ";" then return c :: (← commands) else return [c]
end

def constant : R (Token × Nat) := do
  let x ← name
  word "="
  return (x, ← number)

def array : R (Token × Nat) := do
  let x ← name
  word ":"
  let p := (← peek).pos
  let n ← number
  if n < 1 then fail p "an array needs at least one element"
  return (x, n)

/-- What comes after `w`, if it is there: a list and a semicolon. -/
def declared [Inhabited α] (w : String) (one : R α) : R (List α) := do
  if ← word? w then
    let xs ← list one
    word ";"
    return xs
  else return []

mutual
partial def block (top : Bool) : R Block := do
  let consts ← declared "const" constant
  if !top && (← at? ["array"]) then
    fail (← peek).pos "arrays can only be declared at the top of the program"
  let arrays ← declared "array" array
  let vars ← declared "var" name
  if !top && (← at? ["procedure"]) then
    fail (← peek).pos "procedures cannot be declared inside procedures"
  let procs ← procedures
  return { consts, arrays, vars, procs, body := ← command }

partial def procedures : R (List Procedure) := do
  if ← word? "procedure" then
    let f ← name
    word "["
    let params ← if (← peek).kind == .name then list name else pure []
    word "]"
    word ";"
    let b ← block false
    word ";"
    return { name := f, params, consts := b.consts, locals := b.vars, body := b.body } :: (← procedures)
  else return []
end

/-! ## Looking up the names -/

inductive Meaning
  | const (n : Nat)
  | mem (a : Nat)
  | arr (a size : Nat)
  | loc (k : Nat)

abbrev Table := Std.TreeMap String Meaning

structure Names where
  globals : Table
  procs   : List Procedure
  /-- The names in the procedure. -/
  scope   : Table := {}

def add (t : Table) (x : Token) (m : Meaning) : Result Table :=
  if t.contains x.text then fail x.pos s!"'{x.text}' is declared twice" else .ok (t.insert x.text m)

def Names.find (s : Names) (p : Pos) (x : String) : Result Meaning :=
  match s.scope[x]? <|> s.globals[x]? with
  | some m => .ok m
  | none =>
    if s.procs.any (·.name.text == x) then fail p s!"'{x}' is a procedure, not a value"
    else fail p s!"'{x}' is not declared"

def isArray (x : String) : String := s!"'{x}' is an array: say which element, as in {x}.0"

mutual
def Names.exp (s : Names) : Tree → Result Exp
  | .num _ n => return .num n
  | .name p x => do
    match ← s.find p x with
    | .const n => return .num n
    | .mem a => return .mem a
    | .loc k => return .loc k
    | .arr .. => fail p (isArray x)
  | .elt p x i => do
    match ← s.element p x i with
    | .inl a => return .mem a
    | .inr (a, i) => return .elt a i
  | .neg a => do return .neg (← s.exp a)
  | .bin o a b => do return .bin o (← s.exp a) (← s.exp b)
  | .rel o a b => do return .rel o (← s.exp a) (← s.exp b)

/-- The address of element `i` of `x`, or where `x` begins and the index. -/
def Names.element (s : Names) (p : Pos) (x : String) (i : Tree) : Result (Nat ⊕ Nat × Exp) := do
  let .arr a size ← s.find p x | fail p s!"'{x}' is not an array"
  match i with
  | .num q n =>
    if n < size then return .inl (a + n) else fail q s!"'{x}' has elements 0 to {size - 1}, not {n}"
  | i => return .inr (a, ← s.exp i)
end

def Names.assign (s : Names) (e : Tree) : Tree → Result Stmt
  | .name p x => do
    match ← s.find p x with
    | .const _ => fail p s!"'{x}' is a constant and cannot be changed"
    | .mem a => return .setMem a (← s.exp e)
    | .loc k => return .setLoc k (← s.exp e)
    | .arr .. => fail p (isArray x)
  | .elt p x i => do
    match ← s.element p x i with
    | .inl a => return .setMem a (← s.exp e)
    | .inr (a, i) => return .setElt a i (← s.exp e)
  | _ => return .skip

mutual
def Names.stmt (s : Names) : Command → Result Stmt
  | .skip => return .skip
  | .assign x e => s.assign e x
  | .call p f args => do
    let some j := s.procs.findIdx? (·.name.text == f) | fail p s!"there is no procedure '{f}'"
    let n := (s.procs[j]?.map (·.params.length)).getD 0
    if args.length ≠ n then
      fail p s!"'{f}' takes {n} argument{if n = 1 then "" else "s"}, given {args.length}"
    return .call j (← args.mapM s.exp)
  | .block cs => s.stmts cs
  | .ite c a none => do return .when (← s.exp c) (← s.stmt a)
  | .ite c a (some b) => do return .ite (← s.exp c) (← s.stmt a) (← s.stmt b)
  | .loop c a => do return .loop (← s.exp c) (← s.stmt a)
  | .doLoop a c => do
    let c ← s.exp c
    return .doLoop (← s.stmt a) c
  | .give none => return .ret
  | .give (some e) => do return .give (← s.exp e)
  | .print e => do return .print (← s.exp e)
  | .emit e => do return .emit (← s.exp e)

def Names.stmts (s : Names) : List Command → Result Stmt
  | [] => return .skip
  | [c] => s.stmt c
  | c :: cs => do return .seq (← s.stmt c) (← s.stmts cs)
end

/-- The result of the latest procedure, `rval`, is at address 0, and then come the global variables and
the arrays. `p` is where the program begins. -/
def resolve (p : Pos) (b : Block) : Result Program := do
  let mut g : Table := ({} : Table).insert "rval" (.mem 0)
  let mut a := 1
  for (x, n) in b.consts do g ← add g x (.const n)
  for x in b.vars do
    g ← add g x (.mem a)
    a := a + 1
  for (x, n) in b.arrays do
    g ← add g x (.arr a n)
    a := a + n
  if a > Grow.memorySize then fail p "the arrays and variables do not fit in memory"
  let mut seen : Table := {}
  for q in b.procs do
    seen ← add seen q.name (.const 0)
    if g.contains q.name.text then fail q.name.pos s!"'{q.name.text}' is already a variable"
  let names : Names := { globals := g, procs := b.procs }
  let procs ← b.procs.mapM fun q => do
    let mut t : Table := {}
    for (x, k) in (q.params ++ q.locals).zipIdx do t ← add t x (.loc k)
    for (x, n) in q.consts do t ← add t x (.const n)
    let body ← { names with scope := t }.stmt q.body
    return { params := q.params.length, locals := q.locals.length, body : Proc }
  return { procs, body := ← names.stmt b.body }

def program (text : String) : Result Program := do
  let ts ← scan ⟨1, 1⟩ #[] text.toList
  let whole : R Block := do
    let b ← block true
    word "."
    let _ ← want "'end of file'" (·.kind == .none)
    return b
  let (b, _) ← whole ts.toList
  resolve ((ts.toList.headD default).pos) b

end Proof.Enkel.Read
