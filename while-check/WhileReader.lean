import Proof.Reading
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

The rules are in `WhileGrammar.lean`. `WhileGrammarProof.lean` proves that this reader follows them.
-/

namespace Proof.While.Read

open Proof.Reading

/-! ## Words and symbols -/

inductive Tok
  | word (s : String)
  | num (n : Nat)
  | sym (s : String)
  deriving DecidableEq

def isStart (c : Char) : Bool := c.isAlpha
def isWord (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The number that the digits stand for. -/
def numeral (cs : List Char) : Nat := cs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

def two : List String := [":=", "<=", ">=", "!="]
def one : List Char := "();<>=+-*".toList

/-- One step: the token at the beginning, if it is not a blank or a comment, the line after it and
the rest. -/
def token (l : Nat) : List Char → Except String (Option Tok × Nat × List Char)
  | [] => .ok (none, l, [])
  | '\n' :: cs => .ok (none, l + 1, cs)
  | '-' :: '-' :: cs => .ok (none, l, cs.dropWhile (· != '\n'))
  | c :: cs =>
    if c.isWhitespace then .ok (none, l, cs)
    else if isStart c then
      let (w, rest) := (c :: cs).span isWord
      .ok (some (.word (String.ofList w)), l, rest)
    else if c.isDigit then
      let (w, rest) := (c :: cs).span Char.isDigit
      if rest.head?.any isStart then .error s!"line {l}: a name cannot begin with a digit"
      else .ok (some (.num (numeral w)), l, rest)
    else
      let w := String.ofList ((c :: cs).take 2)
      if two.contains w then .ok (some (.sym w), l, cs.drop 1)
      else if one.contains c then .ok (some (.sym (String.singleton c)), l, cs)
      else .error s!"line {l}: unexpected character '{c}'"

/-- The words and symbols of a text, each with its line. `n` limits the number of steps. The number
of characters is enough, since every step takes at least one. -/
def tokens : Nat → Nat → List Char → Except String (Toks Tok)
  | _, _, [] => .ok []
  | 0, l, _ :: _ => .error s!"line {l}: the text is too long"
  | n + 1, l, c :: cs => do
    let (t, l', cs) ← token l (c :: cs)
    let ts ← tokens n l' cs
    return match t with
      | some t => (t, l) :: ts
      | none => ts

/-! ## Reading tokens

The number in a function limits how deep it goes. The number of tokens is enough. -/

abbrev R := Ps Tok

def fail (s : String) : R α := fun ts => .error <|
  match ts.head? with
  | some (t, l) =>
    let t := match t with | .word s | .sym s => s | .num n => toString n
    s!"line {l}: {s}, but found '{t}'"
  | none => s!"at the end of the file: {s}"

/-- The next token, which is not taken. -/
def peek : R (Option Tok) := fun ts => .ok (ts.head?.map (·.1), ts)

/-- Take the word or symbol if it is next. -/
def key? (s : String) : R Bool := tryT (.word s)
def sym? (s : String) : R Bool := tryT (.sym s)
def key (s : String) : R Unit := do if ← key? s then return () else fail s!"expected '{s}'"
def sym (s : String) : R Unit := do if ← sym? s then return () else fail s!"expected '{s}'"

def keywords : List String :=
  ["requires", "ensures", "invariant", "measure", "skip", "if", "then", "else", "while", "do", "end",
   "not", "and", "or", "true", "false"]

/-! ## Numbers and conditions -/

/-- A parenthesis may hold a number or a condition, and which of them is known only afterwards. -/
inductive Value
  | exp (a : Exp Name)
  | cond (p : Cond Name)

def number (l : Nat) : Value → R (Exp Name)
  | .exp a => return a
  | .cond _ => fun _ => .error s!"line {l}: expected a number, but found a condition"

def truth (l : Nat) : Value → R (Cond Name)
  | .cond p => return p
  | .exp _ => fun _ => .error s!"line {l}: expected a condition, but found a number"

def mulOps : List (String × (Exp Name → Exp Name → Exp Name)) := [("*", .mul)]
def addOps : List (String × (Exp Name → Exp Name → Exp Name)) := [("+", .add), ("-", .sub)]
def comparisons : List (String × (Exp Name → Exp Name → Cond Name)) :=
  [("<=", .le), ("<", .lt), (">=", fun a b => .le b a), (">", fun a b => .lt b a), ("=", .eq),
   ("!=", fun a b => .not (.eq a b))]

/-- The operator that comes next, if it is one of these. -/
def oper (ops : List (String × α)) : R (Option α)
  | (.sym s, l) :: ts => match ops.lookup s with
    | some f => .ok (some f, ts)
    | none => .ok (none, (.sym s, l) :: ts)
  | ts => .ok (none, ts)

/-- What a minus sign in front of `a` gives. -/
def minus : Exp Name → Exp Name
  | .lit n => .lit (-n)
  | a => .sub (.lit 0) a

def atom (value : R Value) : Nat → R Value
  | 0 => deep
  | n + 1 => do
    let l ← line
    match ← peek with
    | some (.num k) => let _ ← pop; return .exp (.lit k)
    | some (.word "true") => let _ ← pop; return .cond .tt
    | some (.word "false") => let _ ← pop; return .cond (.not .tt)
    | some (.word x) =>
      if keywords.contains x then fail "expected a number or a condition"
      else let _ ← pop; return .exp (.var x)
    | some (.sym "(") => let _ ← pop; let v ← value; sym ")"; return v
    | some (.sym "-") => let _ ← pop; let v ← atom value n; return .exp (minus (← number l v))
    | _ => fail "expected a number or a condition"

def leftGo (part : R Value) (ops : List (String × (Exp Name → Exp Name → Exp Name))) (l : Nat) :
    Nat → Value → R Value
  | 0, _ => deep
  | n + 1, v => do
    match ← oper ops with
    | some f =>
      let a ← number l v
      let w ← part
      let b ← number l w
      leftGo part ops l n (.exp (f a b))
    | none => return v

/-- Operators that group to the left. -/
def left (part : R Value) (ops : List (String × (Exp Name → Exp Name → Exp Name))) (n : Nat) :
    R Value := do
  let l ← line
  let v ← part
  leftGo part ops l n v

def comparison (sum : R Value) : Nat → R Value
  | 0 => deep
  | n + 1 => do
    let l ← line
    if ← key? "not" then
      let v ← comparison sum n
      return .cond (.not (← truth l v))
    else
      let v ← sum
      match ← oper comparisons with
      | some f =>
        let a ← number l v
        let w ← sum
        return .cond (f a (← number l w))
      | none => return v

/-- `and` or `or`, which group to the right. -/
def chain (part : R Value) (w : String) (f : Cond Name → Cond Name → Cond Name) : Nat → R Value
  | 0 => deep
  | n + 1 => do
    let l ← line
    let v ← part
    if ← key? w then
      let p ← truth l v
      let v ← chain part w f n
      return .cond (f p (← truth l v))
    else return v

def value : Nat → R Value
  | 0 => deep
  | n + 1 =>
    let sum := left (left (atom (value n) (n + 1)) mulOps (n + 1)) addOps (n + 1)
    chain (chain (comparison sum (n + 1)) "and" .and (n + 1)) "or" .or (n + 1)

def exp (n : Nat) : R (Exp Name) := do
  let l ← line
  let v ← value n
  number l v
def cond (n : Nat) : R (Cond Name) := do
  let l ← line
  let v ← value n
  truth l v

/-! ## Programs -/

/-- All the conditions that come after `s`. -/
def every (s : String) (n : Nat) : Nat → R (List (Cond Name))
  | 0 => deep
  | m + 1 => do
    if ← key? s then
      let p ← cond n
      return p :: (← every s n m)
    else return []

/-- Several conditions as one. -/
def all : List (Cond Name) → Cond Name
  | [] => .tt
  | p :: ps => match all ps with
    | .tt => p
    | q => .and p q

def command (commands : R Com) (n : Nat) : R Com := do
  match ← peek with
  | some (.word "skip") => let _ ← pop; return .skip
  | some (.word "if") =>
    let _ ← pop
    let b ← cond n
    key "then"
    let c ← commands
    if ← key? "else" then
      let d ← commands
      key "end"
      return .ite b c d
    else
      key "end"
      return .ite b c .skip
  | some (.word "while") =>
    let _ ← pop
    let b ← cond n
    let ps ← every "invariant" n n
    if ← key? "measure" then
      let e ← exp n
      key "do"
      let c ← commands
      key "end"
      return .loop b (all ps) (some e) c
    else
      key "do"
      let c ← commands
      key "end"
      return .loop b (all ps) none c
  | some (.word x) =>
    if keywords.contains x then fail "expected a command"
    else
      let _ ← pop
      sym ":="
      return .assign x (← exp n)
  | _ => fail "expected a command"

def commands : Nat → R Com
  | 0 => deep
  | n + 1 => do
    let c ← command (commands n) n
    if ← sym? ";" then return .seq c (← commands n)
    else return c

def program (n : Nat) : R Spec := do
  let ps ← every "requires" n n
  let qs ← every "ensures" n n
  let body ← commands n
  match ← peek with
  | none => return { pre := all ps, body, post := all qs }
  | some _ => fail "expected ';' or the end of the file"

def file (text : String) : Except String Spec := do
  let ts ← tokens text.length 1 text.toList
  let (p, _) ← program (ts.length + 1) ts
  return p

end Proof.While.Read
