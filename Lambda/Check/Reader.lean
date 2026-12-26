import Lambda.Proof.Language

/-!
# Reading lambda/0

    let rec fact n = if n < 2 then 1 else n * fact (n - 1) in
    let twice f x = f (f x) in
    print (twice fact 3)

The text becomes tokens, and the tokens an expression of `Lambda/Proof/Language.lean`. A function of more
than one parameter becomes a function that gives a function, as in the book. The grammar and the messages
are also those of the book, except that a name can have only the letters `a` to `z` and `A` to `Z`. There
are no proofs about this reader: `tests.py` compares it with the one in the book.
-/

namespace Proof.Lambda.Read

/-- `kind` is `name`, `number`, `end`, or the same as `text`. -/
structure Token where
  kind : String
  text : String
  line : Nat
  col  : Nat
  deriving Inhabited

abbrev Result := Except (Token × String)

def fail [Monad m] [MonadExceptOf (Token × String) m] (t : Token) (s : String) : m α := throw (t, s)

/-! ## Words and symbols -/

def keywords : List String := ["let", "rec", "in", "fun", "if", "then", "else", "print"]

/-- A text as the messages show it. -/
def quoted (s : String) : String :=
  let q := if s.contains '\'' && !s.contains '"' then "\"" else "'"
  let one : Char → String
    | '\\' => "\\\\"
    | c => c.toString
  q ++ String.join (s.toList.map one) ++ q

partial def scanLine (line col : Nat) (ts : Array Token) : List Char → Result (Array Token)
  | [] | '#' :: _ => .ok ts
  | c :: cs =>
    let take (kind : String → String) (w cs : List Char) :=
      let w' := String.ofList w
      scanLine line (col + w.length) (ts.push ⟨kind w', w', line, col⟩) cs
    if c.isWhitespace then scanLine line (col + 1) ts cs
    else if c.isAlpha || c == '_' then
      let (w, cs) := (c :: cs).span fun c => c.isAlphanum || c == '_' || c == '\''
      take (fun w => if keywords.contains w then w else "name") w cs
    else if c.isDigit then
      let (w, cs) := (c :: cs).span Char.isDigit
      take (fun _ => "number") w cs
    else match c, cs with
      | '-', '>' :: cs => take id ['-', '>'] cs
      | '<', '>' :: cs => take id ['<', '>'] cs
      | '<', '=' :: cs | '>', '=' :: cs => take id [c, '='] cs
      | _, _ =>
        if "=<>+-*/%();".contains c then take id [c] cs
        else fail ⟨"", "", line, col⟩ s!"unexpected character {quoted c.toString}"

/-- The tokens, and last one of the kind `end`. -/
def scan (text : String) : Result (List Token) := do
  let mut ts := #[]
  for (l, i) in (text.splitOn "\n").zipIdx do ts ← scanLine (i + 1) 1 ts l.toList
  let stop : Token := match ts.back? with
    | some t => ⟨"end", "", t.line, t.col + t.text.length⟩
    | none => ⟨"end", "", 1, 1⟩
  return (ts.push stop).toList

/-! ## Reading tokens -/

structure Reading where
  tokens : List Token
  /-- Where the names are used, in the order of the text. -/
  uses   : Array Token := #[]

abbrev R := StateT Reading Result

instance [Inhabited α] : Inhabited (R α) := ⟨pure default⟩

def peek : R Token := do return (← get).tokens.headD default

/-- Is one of these next? -/
def at? (kinds : List String) : R Bool := do return kinds.contains (← peek).kind

def Token.found (t : Token) : String := if t.kind == "end" then "the end of the program" else quoted t.text

def take (kind : String) : R Token := do
  let t ← peek
  if t.kind != kind then
    fail t s!"expected {if kind == "name" then "a name" else quoted kind}, found {t.found}"
  modify fun s => { s with tokens := s.tokens.tail }
  return t

def skip (kind : String) : R Unit := discard <| take kind

/-- Take it if it is next. -/
def take? (kind : String) : R Bool := do
  if ← at? [kind] then skip kind; return true else return false

partial def names : R (List String) := do
  if ← at? ["name"] then return (← take "name").text :: (← names) else return []

mutual
partial def sequence : R Exp := do
  let a ← expr
  if ← take? ";" then return .seq a (← sequence) else return a

partial def expr : R Exp := do
  if ← take? "let" then
    let recursive ← take? "rec"
    let name ← take "name"
    let params ← names
    skip "="
    let value := params.foldr .fn (← expr)
    if recursive then
      let .fn x b := value | fail name "only a function can be 'let rec'"
      skip "in"
      return .letRec name.text x b (← sequence)
    skip "in"
    return .letIn name.text value (← sequence)
  else if ← take? "fun" then
    let x := (← take "name").text
    let params ← names
    skip "->"
    return .fn x (params.foldr .fn (← sequence))
  else if ← take? "if" then
    let c ← expr
    skip "then"
    let a ← expr
    skip "else"
    return .ite c a (← expr)
  else if ← take? "print" then return .print (← expr)
  else comparison

partial def comparison : R Exp := do
  let a ← sum
  let rels : List (String × Enkel.Rel) := [("<", .lt), (">", .gt), ("=", .eq), ("<>", .ne), ("<=", .le), (">=", .ge)]
  match rels.lookup (← peek).kind with
  | some o => skip (← peek).kind; return .op (.rel o) a (← sum)
  | none => return a

partial def sum : R Exp := do go (← product)
where go (a : Exp) : R Exp := do
  if ← take? "+" then go (.op (.bin .add) a (← product))
  else if ← take? "-" then go (.op (.bin .sub) a (← product))
  else return a

partial def product : R Exp := do go (← unary)
where go (a : Exp) : R Exp := do
  if ← take? "*" then go (.op (.bin .mul) a (← unary))
  else if ← take? "/" then go (.op (.bin .div) a (← unary))
  else if ← take? "%" then go (.op (.bin .mod) a (← unary))
  else return a

partial def unary : R Exp := do
  if ← take? "-" then return .neg (← unary) else go (← atom)
where go (f : Exp) : R Exp := do
  if ← at? ["number", "name", "("] then go (.app f (← atom)) else return f

partial def atom : R Exp := do
  let t ← peek
  if ← take? "number" then
    if t.text.toNat! > 2 ^ 31 - 1 then fail t s!"number too large: {t.text}"
    return .num t.text.toNat!
  else if ← take? "name" then
    modify fun s => { s with uses := s.uses.push t }
    return .var t.text
  else if ← take? "(" then
    let e ← sequence
    skip ")"
    return e
  else fail t s!"expected a value, found {t.found}"
end

/-! ## Names that are not defined -/

/-- How many times an expression uses a name. -/
def _root_.Proof.Lambda.Exp.uses : Exp → Nat
  | .num _ => 0
  | .var _ => 1
  | .neg e | .print e | .fn _ e => e.uses
  | .op _ a b | .app a b | .letIn _ a b | .letRec _ _ a b | .seq a b => a.uses + b.uses
  | .ite c a b => c.uses + a.uses + b.uses

/-- Finds a name that is not in `Γ`, in the order in which the compiler of the book does. The first use of a
name in `e` is number `i`. In a function, the compiler takes the first missing name in the alphabet, and
shows where that name stands first. -/
def defined (uses : Array Token) (Γ : List String) (i : Nat) : Exp → Result Unit
  | .num _ => .ok ()
  | .var x => unless Γ.contains x do missing x 1
  | .neg e | .print e => defined uses Γ i e
  | .fn x b => function Γ (.fn x b)
  | .op _ a b | .app a b | .seq a b => do defined uses Γ i a; defined uses Γ (i + a.uses) b
  | .letIn x a b => do defined uses Γ i a; defined uses (x :: Γ) (i + a.uses) b
  | .letRec f x b e => do function (f :: Γ) (.fn x b); defined uses (f :: Γ) (i + b.uses) e
  | .ite c a b => do
    defined uses Γ i c
    defined uses Γ (i + c.uses) a
    defined uses Γ (i + c.uses + a.uses) b
where
  missing (x : String) (n : Nat) : Result Unit :=
    fail (((uses.extract i (i + n)).find? (·.text == x)).getD default) s!"'{x}' is not defined"
  function (Γ : List String) (f : Exp) : Result Unit :=
    match f.free.find? (!Γ.contains ·) with
    | some x => missing x f.uses
    | none => .ok ()

/-- The program that a text says, or what is wrong with it and where. -/
def program (text : String) : Result Exp := do
  let read : R Exp := do
    let e ← sequence
    skip "end"
    return e
  let (e, s) ← read.run { tokens := ← scan text }
  defined s.uses [] 0 e
  return e

end Proof.Lambda.Read
