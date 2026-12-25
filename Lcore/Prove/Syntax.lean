/-! The language of `lcoreprove`, as it is written: tokens, terms, steps and commands. -/

namespace Prove

inductive Kind
  | pi (implicit : Bool)
  | sig
  deriving BEq, Inhabited, Repr

/-- The left side of an arm: a constructor with names for its arguments, or a pair of names. An
implicit argument is named only in braces. -/
structure Pattern where
  con : String
  vars : List (String × Bool)
  line : Nat
  deriving Inhabited

mutual

inductive Syn
  | name (x : String)
  | num (n : Nat)
  | hole
  | app (f a : Syn) (implicit : Bool)
  | lam (x : String) (implicit : Bool) (A : Option Syn) (b : Syn)
  | bind (k : Kind) (x : String) (A B : Syn)
  /-- `Type_l` -/
  | type (l : Syn)
  | ann (t A : Syn)
  | pair (a b : Syn)
  | eq (a b : Syn)
  | cases (hyp : Option String) (e : Syn) (arms : List (Pattern × Syn))
  | by (steps : List (Nat × Step))

/-- A step of a proof. Each of them is kept with its line. -/
inductive Step
  | compute
  | arith
  | rewrite (back : Bool) (t : Syn) (at' : Option String)
  | cases (hyp : Option String) (e : Syn) (arms : List (Pattern × List (Nat × Step)))
  | intro (xs : List String)
  | have (x : String) (A : Option Syn) (t : Syn)
  | exact (t : Syn)
  | absurd (t : Syn)

end

instance : Inhabited Syn := ⟨.hole⟩
instance : Inhabited Step := ⟨.compute⟩

structure Binder where
  name : String
  implicit : Bool
  type : Syn
  deriving Inhabited

inductive Command
  | define (isTheorem : Bool) (name : String) (params : List Binder) (type body : Syn)
  | data (name : String) (params : List Binder) (type : Option Syn) (cons : List (String × Syn))
  deriving Inhabited

namespace Parse

inductive Tok
  | word (s : String)
  | num (n : Nat)
  | sym (s : String)
  deriving BEq, Inhabited

def isStart (c : Char) : Bool := c.isAlpha && c.toNat < 128 || c == '_'
def isWord (c : Char) : Bool := isStart c || c.isDigit || c == '\''

partial def tokens (line : Nat) : List Char → Except String (List (Nat × Tok))
  | [] => .ok []
  | '\n' :: cs => tokens (line + 1) cs
  | '-' :: '-' :: cs => tokens line (cs.dropWhile (· != '\n'))
  | '-' :: '>' :: cs => add "→" cs
  | '=' :: '>' :: cs => add "=>" cs
  | ':' :: '=' :: cs => add ":=" cs
  | '<' :: '=' :: cs | '≤' :: cs => add "<=" cs
  | '<' :: '-' :: cs | '←' :: cs => add "<-" cs
  | 'λ' :: cs => add "\\" cs
  | c :: cs =>
    if c.isWhitespace then tokens line cs
    else if isStart c then
      let (w, rest) := (c :: cs).span isWord
      ((line, .word (String.ofList w)) :: ·) <$> tokens line rest
    else if c.isDigit then
      let (w, rest) := (c :: cs).span Char.isDigit
      ((line, .num (String.ofList w).toNat!) :: ·) <$> tokens line rest
    else if c == 'Π' || c == 'Σ' then ((line, .word (String.singleton c)) :: ·) <$> tokens line cs
    else if "(){},:.\\→|=+*;".contains c then add (String.singleton c) cs
    else .error s!"line {line}: unexpected character '{c}'"
where add (s : String) (cs : List Char) := ((line, .sym s) :: ·) <$> tokens line cs

abbrev P := StateT (List (Nat × Tok)) (Except String)

def peek : P (Option Tok) := return (← get).head?.map (·.2)
def line : P Nat := return ((← get).head?.map (·.1)).getD 0
def skip : P Unit := modify (·.drop 1)
def fail (s : String) : P α := do
  match (← get).head? with
  | some (l, t) =>
    let t := match t with | .word s | .sym s => s | .num n => toString n
    throw s!"line {l}: {s}, but found '{t}'"
  | none => throw s!"at the end of the file: {s}"
instance : Inhabited (P α) := ⟨fail ""⟩

def isSym (s : String) : P Bool := return (← peek) == some (.sym s)
def isKey (s : String) : P Bool := return (← peek) == some (.word s)
/-- Skip the symbol if it is next. -/
def sym? (s : String) : P Bool := do if ← isSym s then skip; return true else return false
def key? (s : String) : P Bool := do if ← isKey s then skip; return true else return false
def sym (s : String) : P Unit := do unless ← sym? s do fail s!"expected '{s}'"
def key (s : String) : P Unit := do unless ← key? s do fail s!"expected '{s}'"

def keywords : List String :=
  ["def", "theorem", "data", "where", "match", "with", "end", "if", "then", "else", "by", "at", "import",
   "Π", "Σ"]

def ident (what : String) : P String := do
  match ← peek with
  | some (.word w) => if keywords.contains w then fail s!"expected {what}" else skip; return w
  | _ => fail s!"expected {what}"

def optional (p : P α) : P (Option α) := do
  let s ← get
  try return some (← p) catch _ => set s; return none

partial def idents : P (List String) := do
  match ← peek with
  | some (.word w) => if keywords.contains w then return [] else skip; return w :: (← idents)
  | _ => return []

def binary (f : String) (a b : Syn) : Syn := .app (.app (.name f) a false) b false

mutual

partial def expr : P Syn := do
  match ← peek with
  | some (.sym "\\") => skip; lambda
  | some (.word "Π") => skip; quantifier (.pi false)
  | some (.word "Σ") => skip; quantifier .sig
  | some (.word "match") =>
    skip
    let (h, e) ← subject
    return .cases h e (← arms expr)
  | some (.word "if") =>
    skip
    let l ← line
    let c ← expr; key "then"; let a ← expr; key "else"; let b ← expr
    return .cases none c [(⟨"true", [], l⟩, a), (⟨"false", [], l⟩, b)]
  | some (.word "by") => skip; return .by (← steps)
  | _ =>
    if let some bs ← optional (do let bs ← group; let more ← groups; sym "→"; return bs ++ more) then
      let B ← expr
      return bs.foldr (fun b B => .bind (.pi b.implicit) b.name b.type B) B
    let a ← relation
    if ← sym? "→" then return .bind (.pi false) "_" a (← expr)
    return a

/-- `(x y : A)` or `{x y : A}` -/
partial def group : P (List Binder) := do
  let implicit ← if ← sym? "(" then pure false else sym "{"; pure true
  let xs ← idents
  if xs.isEmpty then fail "expected a name"
  sym ":"
  let A ← expr
  sym (if implicit then "}" else ")")
  return xs.map (⟨·, implicit, A⟩)

partial def groups : P (List Binder) := do
  if (← isSym "(") || (← isSym "{") then return (← group) ++ (← groups)
  return []

partial def lambda : P Syn := do
  if ← sym? "." then expr
  else if let some (.word _) ← peek then
    let x ← ident "a parameter"
    return .lam x false none (← lambda)
  else if let some bs ← optional group then
    return bs.foldr (fun b t => .lam b.name b.implicit (some b.type) t) (← lambda)
  else if ← sym? "{" then
    let x ← ident "a parameter"
    sym "}"
    return .lam x true none (← lambda)
  else fail "expected a parameter or '.'"

partial def quantifier (k : Kind) : P Syn := do
  let bs ← group
  sym "."
  let B ← expr
  return bs.foldr (fun b B => .bind (if k matches .pi _ then .pi b.implicit else k) b.name b.type B) B

partial def relation : P Syn := do
  let a ← comparison
  if ← sym? "=" then return .eq a (← comparison)
  return a

partial def comparison : P Syn := do
  let a ← sum
  if ← sym? "<=" then return binary "leq" a (← sum)
  return a

partial def sum : P Syn := do
  let mut a ← product
  while ← sym? "+" do a := binary "add" a (← product)
  return a

partial def product : P Syn := do
  let mut a ← application
  while ← sym? "*" do a := binary "mul" a (← application)
  return a

partial def application : P Syn := do
  let mut f ← atom
  repeat
    if ← sym? "{" then
      let a ← expr
      sym "}"
      f := .app f a true
    else if ← startsAtom then f := .app f (← atom) false
    else break
  return f

partial def startsAtom : P Bool := return match ← peek with
  | some (.word w) => !keywords.contains w
  | some (.num _) | some (.sym "(") => true
  | _ => false

partial def atom : P Syn := do
  match ← peek with
  | some (.num n) =>
    if n > 1000 then fail "a number may be at most 1000"
    skip; return .num n
  | some (.sym "(") =>
    skip
    let t ← expr
    if ← sym? "," then let u ← expr; sym ")"; return .pair t u
    if ← sym? ":" then let A ← expr; sym ")"; return .ann t A
    sym ")"
    return t
  | some (.word w) =>
    if keywords.contains w then fail "expected a term"
    skip
    if w == "_" then return .hole
    if w == "Type" then return .type (.name "lzero")
    if w.startsWith "Type_" then
      let l := (w.drop 5).toString
      if l.isEmpty then return .type (← atom)
      if let some i := l.toNat? then
        return .type (i.repeat (fun l => .app (.name "lsuc") l false) (.name "lzero"))
      return .type (.name l)
    return .name w
  | _ => fail "expected a term"

/-- What `match` and `cases` look at: `e` or `h : e` -/
partial def subject : P (Option String × Syn) := do
  let h ← optional (do let h ← ident "a name"; sym ":"; return h)
  return (h, ← expr)

partial def arms {β} [Inhabited β] (body : P β) : P (List (Pattern × β)) := do
  key "with"
  let mut out := []
  while ← sym? "|" do
    let p ← pattern'
    sym "=>"
    out := (p, ← body) :: out
  key "end"
  return out.reverse

partial def pattern' : P Pattern := do
  let line ← line
  if ← sym? "(" then
    let x ← ident "a name"; sym ","; let y ← ident "a name"; sym ")"
    return ⟨",", [(x, false), (y, false)], line⟩
  let con ← ident "a constructor"
  let mut vars := []
  repeat
    if ← sym? "{" then
      vars := (← ident "a name", true) :: vars
      sym "}"
    else if let some (.word w) ← peek then
      if keywords.contains w then break
      skip
      vars := (w, false) :: vars
    else break
  return ⟨con, vars.reverse, line⟩

partial def steps : P (List (Nat × Step)) := do
  let l ← line
  let s ← step
  if ← sym? "," then return (l, s) :: (← steps)
  return [(l, s)]

partial def step : P Step := do
  match ← peek with
  | some (.word "compute") => skip; return .compute
  | some (.word "arith") => skip; return .arith
  | some (.word "rewrite") =>
    skip
    let back ← sym? "<-"
    let t ← expr
    let place ← if ← key? "at" then some <$> ident "a name" else pure none
    return .rewrite back t place
  | some (.word "cases") | some (.word "induction") =>
    skip
    let (h, e) ← subject
    return .cases h e (← arms steps)
  | some (.word "intro") =>
    skip
    let xs ← idents
    if xs.isEmpty then fail "expected a name"
    return .intro xs
  | some (.word "have") =>
    skip
    let x ← ident "a name"
    let A ← if ← sym? ":" then some <$> expr else pure none
    sym ":="
    return .have x A (← expr)
  | some (.word "exact") => skip; return .exact (← expr)
  | some (.word "absurd") => skip; return .absurd (← expr)
  | _ => fail "expected a step"

end

partial def commands : P (List (Nat × Command)) := do
  let l ← line
  let some t ← peek | return []
  let c ← match t with
    | .word "def" | .word "theorem" =>
      skip
      let name ← ident "a name"
      let params ← groups
      sym ":"
      let type ← expr
      let body ← if ← isKey "by" then expr else sym ":="; expr
      pure (Command.define (t == .word "theorem") name params type body)
    | .word "data" =>
      skip
      let name ← ident "a name"
      let params ← groups
      let type ← if ← sym? ":" then some <$> expr else pure none
      key "where"
      let mut cons := []
      while ← sym? "|" do
        let c ← ident "a constructor"
        sym ":"
        cons := (c, ← expr) :: cons
      pure (Command.data name params type cons.reverse)
    | _ => fail "expected 'def', 'theorem' or 'data'"
  return (l, c) :: (← commands)

partial def imports : P (List (Nat × String)) := do
  let l ← line
  if ← key? "import" then return (l, ← ident "the name of a file") :: (← imports)
  return []

/-- A file: the names of the files it needs, and its commands. -/
structure File where
  imports : List (Nat × String)
  commands : List (Nat × Command)

def file (text : String) : Except String File := do
  return (← (return ⟨← imports, ← commands⟩ : P File).run (← tokens 1 text.toList)).1

end Parse
end Prove
