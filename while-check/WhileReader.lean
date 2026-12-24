import Proof.WhileChecker

/-!
# Reading While files

    requires 0 <= n
    ensures 2 * s = n * (n + 1)

    i := 0; s := 0;
    while i < n
      invariant 0 <= i and i <= n and 2 * s = i * (i + 1)
      measure n - i
    do
      i := i + 1; s := s + i
    end

`requires`, `ensures` and `invariant` can be repeated, and all of them count. What is left out is
`true`. The commands are `skip`, `x := e`, `c; d`, `if b then c else d end`, where `else` can be left
out, and `while`. Conditions have `<= < >= > = !=`, `not`, `and`, `or`, `true` and `false`.
Comments go from `--` to the end of the line.
-/

namespace Proof.While.Read

inductive Tok
  | word (s : String)
  | num (n : Nat)
  | sym (s : String)
  deriving BEq

def isStart (c : Char) : Bool := c.isAlpha
def isWord (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The words and symbols of a text, each with its line. -/
partial def tokens (line : Nat) : List Char → Except String (List (Nat × Tok))
  | [] => .ok []
  | '\n' :: cs => tokens (line + 1) cs
  | '-' :: '-' :: cs => tokens line (cs.dropWhile (· != '\n'))
  | ':' :: '=' :: cs => add ":=" cs
  | '<' :: '=' :: cs => add "<=" cs
  | '>' :: '=' :: cs => add ">=" cs
  | '!' :: '=' :: cs => add "!=" cs
  | c :: cs =>
    if c.isWhitespace then tokens line cs
    else if isStart c then
      let (w, rest) := (c :: cs).span isWord
      ((line, .word (String.ofList w)) :: ·) <$> tokens line rest
    else if c.isDigit then
      let (w, rest) := (c :: cs).span Char.isDigit
      if rest.head?.any isStart then .error s!"line {line}: a name cannot begin with a digit"
      else ((line, .num (String.ofList w).toNat!) :: ·) <$> tokens line rest
    else if "();<>=+-*".contains c then add (String.singleton c) cs
    else .error s!"line {line}: unexpected character '{c}'"
where add (s : String) (cs : List Char) := ((line, .sym s) :: ·) <$> tokens line cs

abbrev R := StateT (List (Nat × Tok)) (Except String)

def fail (s : String) : R α := do
  match (← get).head? with
  | some (l, t) =>
    let t := match t with | .word s | .sym s => s | .num n => toString n
    throw s!"line {l}: {s}, but found '{t}'"
  | none => throw s!"at the end of the file: {s}"

instance : Inhabited (R α) := ⟨fail ""⟩

/-- Skip the word or symbol if it is next. -/
def next? (t : Tok) : R Bool := do
  if (← get).head?.any (·.2 == t) then modify (·.drop 1); return true else return false
def key? (s : String) : R Bool := next? (.word s)
def sym? (s : String) : R Bool := next? (.sym s)
def key (s : String) : R Unit := do unless ← key? s do fail s!"expected '{s}'"
def sym (s : String) : R Unit := do unless ← sym? s do fail s!"expected '{s}'"

def keywords : List String :=
  ["requires", "ensures", "invariant", "measure", "skip", "if", "then", "else", "while", "do", "end",
   "not", "and", "or", "true", "false"]

/-- A parenthesis may hold a number or a condition, and which of them is known only afterwards. -/
inductive Value
  | exp (a : Exp Name)
  | cond (p : Cond Name)

instance : Inhabited Value := ⟨.cond .tt⟩

def number (line : Nat) : Value → R (Exp Name)
  | .exp a => return a
  | .cond _ => throw s!"line {line}: expected a number, but found a condition"

def truth (line : Nat) : Value → R (Cond Name)
  | .cond p => return p
  | .exp _ => throw s!"line {line}: expected a condition, but found a number"

def peek : R (Option Tok) := return (← get).head?.map (·.2)
def line : R Nat := return ((← get).head?.map (·.1)).getD 0

def comparisons : List (String × (Exp Name → Exp Name → Cond Name)) :=
  [("<=", .le), ("<", .lt), (">=", fun a b => .le b a), (">", fun a b => .lt b a), ("=", .eq),
   ("!=", fun a b => .not (.eq a b))]

mutual

partial def atom : R Value := do
  let l ← line
  match ← peek with
  | some (.num n) => modify (·.drop 1); return .exp (.lit n)
  | some (.word "true") => modify (·.drop 1); return .cond .tt
  | some (.word "false") => modify (·.drop 1); return .cond (.not .tt)
  | some (.word x) =>
    if keywords.contains x then fail "expected a number or a condition"
    modify (·.drop 1); return .exp (.var x)
  | some (.sym "(") => modify (·.drop 1); let v ← value; sym ")"; return v
  | some (.sym "-") =>
    modify (·.drop 1)
    return .exp <| match ← number l (← atom) with
      | .lit n => .lit (-n)
      | a => .sub (.lit 0) a
  | _ => fail "expected a number or a condition"

partial def product : R Value := do
  let l ← line
  let mut v ← atom
  while ← sym? "*" do v := .exp (.mul (← number l v) (← number l (← atom)))
  return v

partial def sum : R Value := do
  let l ← line
  let mut v ← product
  repeat
    if ← sym? "+" then v := .exp (.add (← number l v) (← number l (← product)))
    else if ← sym? "-" then v := .exp (.sub (← number l v) (← number l (← product)))
    else break
  return v

partial def comparison : R Value := do
  let l ← line
  if ← key? "not" then return .cond (.not (← truth l (← comparison)))
  let v ← sum
  for (s, f) in comparisons do
    if ← sym? s then return .cond (f (← number l v) (← number l (← sum)))
  return v

partial def conjunction : R Value := do
  let l ← line
  let v ← comparison
  if ← key? "and" then return .cond (.and (← truth l v) (← truth l (← conjunction)))
  return v

partial def value : R Value := do
  let l ← line
  let v ← conjunction
  if ← key? "or" then return .cond (.or (← truth l v) (← truth l (← value)))
  return v

end

def exp : R (Exp Name) := do number (← line) (← value)
def cond : R (Cond Name) := do truth (← line) (← value)

/-- All the conditions that come after `s`, together. -/
partial def every (s : String) : R (Cond Name) := do
  unless ← key? s do return .tt
  let p ← cond
  return match ← every s with
    | .tt => p
    | q => .and p q

mutual

partial def command : R Com := do
  if ← key? "skip" then return .skip
  if ← key? "if" then
    let b ← cond
    key "then"
    let c ← commands
    let d ← if ← key? "else" then commands else pure .skip
    key "end"
    return .ite b c d
  if ← key? "while" then
    let b ← cond
    let inv ← every "invariant"
    let dec ← if ← key? "measure" then some <$> exp else pure none
    key "do"
    let c ← commands
    key "end"
    return .loop b inv dec c
  match ← peek with
  | some (.word x) =>
    if keywords.contains x then fail "expected a command"
    modify (·.drop 1)
    sym ":="
    return .assign x (← exp)
  | _ => fail "expected a command"

partial def commands : R Com := do
  let c ← command
  if ← sym? ";" then return .seq c (← commands)
  return c

end

def file (text : String) : Except String Spec := do
  let read : R Spec := do
    let pre ← every "requires"
    let post ← every "ensures"
    let body ← commands
    unless (← get).isEmpty do fail "expected ';' or the end of the file"
    return { pre, body, post }
  return (← read.run (← tokens 1 text.toList)).1

end Proof.While.Read
