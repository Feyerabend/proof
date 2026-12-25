import Std.Data.HashSet
import Basal.Proof.Language

/-!
# Reading basal/0

    FOR I = 1 TO 5
      GOSUB SQUARE
    NEXT I
    END
    ! SQUARE
      PRINT I * I
    RETURN

The text becomes tokens, and the tokens the program of `Basal/Proof/Language.lean`, where each variable has
an address and each label a number. In between,
`FOR` and `ON` are written with `WHILE` and `IF`. That is done with the tokens, as in the book, so that the
same programs are allowed. The grammar and the messages are those of the book, except that a name can have
only the letters `a` to `z` and `A` to `Z`. There are no proofs about this reader: `tests.py` compares it
with the one in the book.
-/

namespace Proof.Basal.Read
open Std
open Enkel (Exp Rel BinOp)

/-- `kind` is `name`, `number`, `string`, `newline`, `end of file`, or the same as `text`. -/
structure Token where
  kind : String
  text : String
  line : Nat
  col  : Nat
  deriving Inhabited

abbrev Result := Except (Token × String)

def fail [Monad m] [MonadExceptOf (Token × String) m] (t : Token) (s : String) : m α := throw (t, s)

/-! ## Words and symbols -/

def keywords : List String :=
  ["LET", "PRINT", "IF", "THEN", "ELSE", "ENDIF", "WHILE", "DO", "ENDWHILE", "GOTO", "GOSUB", "RETURN",
   "END", "FOR", "TO", "STEP", "NEXT", "ON"]

/-- A text as the messages show it. -/
def quoted (s : String) : String :=
  let q := if s.contains '\'' && !s.contains '"' then "\"" else "'"
  let one : Char → String
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\t' => "\\t"
    | c => c.toString
  q ++ String.join (s.toList.map one) ++ q

partial def scanLine (line col : Nat) (ts : Array Token) : List Char → Result (Array Token)
  | [] | '#' :: _ => .ok ts
  | '"' :: cs =>
    let (w, rest) := cs.span (· != '"')
    match rest with
    | [] => fail ⟨"\"", "\"", line, col⟩ "string is never closed"
    | _ :: cs => scanLine line (col + w.length + 2) (ts.push ⟨"string", String.ofList w, line, col⟩) cs
  | c :: cs =>
    let take (kind : String → String) (w cs : List Char) :=
      let w' := String.ofList w
      scanLine line (col + w.length) (ts.push ⟨kind w', w', line, col⟩) cs
    if c.isWhitespace then scanLine line (col + 1) ts cs
    else if c.isAlpha then
      let (w, cs) := (c :: cs).span fun c => c.isAlphanum || c == '_'
      take (fun w => if keywords.contains w then w else "name") w cs
    else if c.isDigit then
      let (w, cs) := (c :: cs).span Char.isDigit
      take (fun _ => "number") w cs
    else match c, cs with
      | '<', '>' :: cs => take id ['<', '>'] cs
      | '<', '=' :: cs | '>', '=' :: cs => take id [c, '='] cs
      | _, _ =>
        if "=<>+-*/();,!".contains c then take id [c] cs
        else fail ⟨"", "", line, col⟩ s!"unexpected character {quoted c.toString}"

/-- The lines, each with the token that ends it, and the token that ends the file. -/
def scan (text : String) : Result (List (List Token × Token) × Token) := do
  let lines := text.splitOn "\n"
  let lines := if lines.getLast? == some "" then lines.dropLast else lines
  let ls ← lines.zipIdx.mapM fun (l, i) => do
    return ((← scanLine (i + 1) 1 #[] l.toList).toList, ⟨"newline", "\n", i + 1, l.length + 1⟩)
  return (ls, ⟨"end of file", "", lines.length + 1, 1⟩)

/-! ## `FOR` and `ON` -/

/-- A `FOR` that has no `NEXT` yet. -/
structure Open where
  var  : Token
  step : List Token
  start : Token

def forLine (f newline : Token) (words : List Token) : Result (Open × List Token) := do
  let shape := "expected FOR name = start TO limit"
  let var :: eq :: rest := words | fail f shape
  if words.length < 5 || var.kind != "name" || eq.kind != "=" then fail f shape
  let (start, to) := rest.span (·.kind != "TO")
  if to.isEmpty then fail f "FOR needs TO"
  let (limit, step) := to.tail.span (·.kind != "STEP")
  if start.isEmpty || limit.isEmpty || start.any (·.kind == "STEP") then fail f shape
  let new (k : String) : Token := { f with kind := k, text := k }
  let step ← match step with
    | [] => pure [{ new "number" with text := "1" }]
    | s :: step =>
      let (n, more) := (step.getLastD default, step.dropLast)
      unless n.kind == "number" && more.length ≤ 1 && more.all (·.kind == "-") do
        fail s "STEP must be a number, such as 2 or -1"
      if n.text.toNat! == 0 then fail n "STEP cannot be 0"
      pure step
  let compare := if step.length == 1 then "<=" else ">="
  return (⟨var, step, f⟩, [new "LET", var, new "="] ++ start ++ [newline] ++
    [new "WHILE", var, new compare] ++ limit ++ [new "DO", newline])

def nextLine (n newline : Token) (loop : Open) (words : List Token) : Result (List Token) := do
  let ok := match words with
    | [v] => v.kind == "name" && v.text == loop.var.text
    | _ => false
  unless ok do fail n s!"expected NEXT {loop.var.text}"
  let new (k : String) : Token := { n with kind := k, text := k }
  return [new "LET", loop.var, new "=", loop.var, new "+"] ++ loop.step ++ [newline, new "ENDWHILE", newline]

/-- The labels after `jump`. -/
def targets (jump : Token) : List Token → Result (List Token)
  | [] => .ok []
  | [l] => if l.kind == "name" then .ok [l] else wrong
  | l :: c :: rest => do
    if l.kind != "name" || c.kind != "," then wrong
    return l :: (← targets jump rest)
where wrong {α} : Result α := fail jump "expected labels separated by commas"

def onLine (on newline : Token) (words : List Token) : Result (List Token) := do
  let (value, rest) := words.span fun t => t.kind != "GOTO" && t.kind != "GOSUB"
  let jump :: rest := rest | fail on "expected ON expression GOTO label, ..."
  if value.isEmpty then fail on "expected ON expression GOTO label, ..."
  let labels ← targets jump rest
  if labels.isEmpty then fail jump "expected labels separated by commas"
  let new (k : String) : Token := { on with kind := k, text := k }
  return labels.zipIdx.flatMap fun (l, k) =>
    [new "IF", new "("] ++ value ++ [new ")", new "=", { new "number" with text := toString (k + 1) },
      new "THEN", newline, jump, l, newline, new "ENDIF", newline]

def desugar (lines : List (List Token × Token)) : Result (List Token) := do
  let mut out : Array Token := #[]
  let mut loops : List Open := []
  for (words, newline) in lines do
    match words with
    | t :: words =>
      if t.kind == "FOR" then
        let (loop, ts) ← forLine t newline words
        loops := loop :: loops
        out := out ++ ts
      else if t.kind == "NEXT" then
        let loop :: rest := loops | fail t "NEXT without FOR"
        loops := rest
        out := out ++ (← nextLine t newline loop words)
      else if t.kind == "ON" then out := out ++ (← onLine t newline words)
      else out := (out ++ t :: words).push newline
    | [] => out := out.push newline
  if let loop :: _ := loops then fail loop.start "FOR without NEXT"
  return out.toList

/-! ## Reading tokens -/

structure Reading where
  tokens    : List Token
  /-- The variables and the labels in the order they are mentioned. -/
  variables : HashMap String Nat := {}
  labels    : HashMap String Nat := {}
  defined   : HashSet String := {}
  used      : Array Token := #[]

abbrev R := StateT Reading Result

instance [Inhabited α] : Inhabited (R α) := ⟨pure default⟩

def peek : R Token := do return (← get).tokens.headD default

/-- Is one of these next? -/
def at? (kinds : List String) : R Bool := do return kinds.contains (← peek).kind

def take (kind : String) : R Token := do
  let t ← peek
  if t.kind != kind then
    let what := match kind with
      | "name" => "a name"
      | "number" => "a number"
      | "newline" => "the end of the line"
      | _ => quoted kind
    let found := match t.kind with
      | "newline" => "the end of the line"
      | "end of file" => "the end of the file"
      | _ => quoted t.text
    fail t s!"expected {what}, found {found}"
  modify fun s => { s with tokens := s.tokens.tail }
  return t

def skip (kind : String) : R Unit := discard <| take kind

/-- Take it if it is next. -/
def take? (kind : String) : R Bool := do
  if ← at? [kind] then skip kind; return true else return false

/-- A variable exists from the first time it is mentioned. -/
def address (x : String) : R Nat := do
  let s ← get
  match s.variables[x]? with
  | some a => return a
  | none =>
    let a := s.variables.size
    if a ≥ Grow.memorySize then fail (← peek) "too many variables"
    set { s with variables := s.variables.insert x a }
    return a

/-- The number of a label. -/
def label (x : String) : R Nat := do
  let s ← get
  match s.labels[x]? with
  | some l => return l
  | none =>
    let l := s.labels.size
    set { s with labels := s.labels.insert x l }
    return l

mutual
partial def expression : R Exp := do go (← term)
where go (a : Exp) : R Exp := do
  if ← take? "+" then go (.bin .add a (← term))
  else if ← take? "-" then go (.bin .sub a (← term))
  else return a

partial def term : R Exp := do go (← factor)
where go (a : Exp) : R Exp := do
  if ← take? "*" then go (.bin .mul a (← factor))
  else if ← take? "/" then go (.bin .div a (← factor))
  else return a

partial def factor : R Exp := do
  let t ← peek
  if ← take? "name" then return .mem (← address t.text)
  else if ← take? "number" then
    let n := t.text.toNat!
    if n > 2 ^ 31 - 1 then fail t s!"number too large: {t.text}"
    return .num n
  else if ← take? "(" then let e ← expression; skip ")"; return e
  else if ← take? "-" then return .neg (← factor)
  else if ← take? "+" then factor
  else fail t s!"expected a value, found {quoted t.text}"
end

def comparisons : List (String × Rel) :=
  [("=", .eq), ("<>", .ne), ("<", .lt), ("<=", .le), (">", .gt), (">=", .ge)]

def condition : R Exp := do
  let a ← expression
  let t ← peek
  match comparisons.lookup t.kind with
  | some o => skip t.kind; return .rel o a (← expression)
  | none => fail t s!"expected a comparison such as = or <, found {quoted t.text}"

/-- The bytes of a string. The machine has only 256 characters. -/
def characters (s : String) : List UInt8 := s.toList.map fun c => if c.val < 256 then c.toUInt8 else 63

/-- What comes after `PRINT`. A `;` at the end means that the line goes on. -/
def printed : R Stmt := do
  if ← at? ["newline", "end of file"] then return .text [10]
  let t ← peek
  if ← take? "string" then
    return .text (characters t.text ++ if ← take? ";" then [] else [10])
  let e ← expression
  if ← take? ";" then return .put e else return .print e

mutual
partial def statements (until_ : List String) : R Stmt := do
  if ← at? ("end of file" :: until_) then return .skip
  if ← take? "newline" then statements until_
  else
    let s ← statement
    return .seq s (← statements until_)

partial def statement : R Stmt := do
  let t ← peek
  let s ← match t.kind with
    | "!" =>
      skip "!"
      let x ← take "name"
      if (← get).defined.contains x.text then fail x s!"label '{x.text}' is defined twice"
      modify fun s => { s with defined := s.defined.insert x.text }
      pure (.label (← label x.text))
    | "LET" =>
      skip "LET"
      let x ← take "name"
      skip "="
      let a ← address x.text
      pure (.set a (← expression))
    | "PRINT" => skip "PRINT"; printed
    | "IF" =>
      skip "IF"
      let c ← condition
      skip "THEN"
      skip "newline"
      let s ← statements ["ELSE", "ENDIF"]
      if ← take? "ELSE" then
        let t ← statements ["ENDIF"]
        skip "ENDIF"
        pure (.ite c s t)
      else
        skip "ENDIF"
        pure (.when c s)
    | "WHILE" =>
      skip "WHILE"
      let c ← condition
      skip "DO"
      skip "newline"
      let s ← statements ["ENDWHILE"]
      skip "ENDWHILE"
      pure (.loop c s)
    | "GOTO" | "GOSUB" =>
      skip t.kind
      let x ← take "name"
      modify fun s => { s with used := s.used.push x }
      let l ← label x.text
      pure (if t.kind == "GOTO" then .goto l else .gosub l)
    | "RETURN" => skip "RETURN"; pure .ret
    | "END" => skip "END"; pure .stop
    | _ => fail t s!"expected a statement, found {quoted t.text}"
  unless ← at? ["end of file"] do skip "newline"
  return s
end

def program (text : String) : Result Program := do
  let (lines, last) ← scan text
  let tokens ← desugar lines
  let (body, s) ← (statements []).run { tokens := tokens ++ [last] }
  for x in s.used do
    unless s.defined.contains x.text do fail x s!"there is no label '{x.text}'"
  return { body }

end Proof.Basal.Read
