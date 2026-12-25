import While.Check.Reader
import While.Check.Lcore
import Lcore.Prove.Run
import While.Proof.Compile

/-! `whilecheck FILE.while` checks that a While program keeps its promise. What the arithmetic cannot
show is written as theorems `need1`, `need2` and so on, and looked for in `FILE.prove`, where they can
be proved in the language of `lcoreprove`. It ends with 0 if the program is accepted, and otherwise
with 1.

`whilecheck --lcore FILE.while` writes the theorems with their proofs as terms for lcore instead, for
`lcorecheck` or for the C kernel. `whilecheck --run FILE.while x=1 y=2` runs the program from these
values, and 0 for the other variables. `--machine` does the same with the code of the program on the
stack machine, and `whilecheck --code FILE.while` writes that code. -/

open Proof.While hiding State
open Prove.Run Prove.Write

/-- Definitions for lcore, with the names that each of them introduces. -/
abbrev Lines := List (List String × String)

/-- Read `text` and what it imports, and add the definitions to `lines`. -/
def loaded (place : Place) (text : String) (s : State) (lines : Lines) : IO (State × Lines) := do
  let out ← IO.mkRef lines.reverse
  let s ← load (fun xs line => out.modify ((xs, line) :: ·)) [place.name, ""] place text s
  return (s, (← out.get).reverse)

/-- The functions that the questions are written with. They come from the program, never from a file. -/
def library : IO (State × Lines) := do
  let mut s : State := { st := ← IO.ofExcept Prove.start }
  let mut lines := []
  (s, lines) ← loaded (.library "base") Prove.baseText s lines
  for x in ["logic", "int"] do
    unless s.done.contains (Place.library x).name do
      (s, lines) ← loaded (.library x) ((Prove.library.lookup x).getD "") s lines
  return (s, lines)

/-- Whether `proof` in `defs` answers the question, and the two lines for lcore that say so. The type is
read with `lib`, which only has the library, so nothing in a file can change what it means. It must
be the term that is proved to say what the question says. -/
def judge (lib defs : List (String × Proof.Lcore.Entry)) (taken : List String) (proof says : String)
    (q : Question) : Except String {_ls : Lines // q.Holds} := do
  let question := s!":let {says} = ({← q.type taken} : Type)"
  let answer := s!":let {proof}_shown = ({proof} : {says})"
  let (_, .accepted _, (_, type) :: _) := Proof.Lcore.command lib question
    | throw "internal: the question is not a type"
  let some p := defs.lookup proof | throw "not proved"
  let (_, .accepted d, _) := Proof.Lcore.command [(proof, p), (says, type)] answer
    | throw s!"{proof} says something else"
  let rs := (q.names taken).map (·.1)
  if h : d.type = some (q.term rs) ∧ ∀ r ∈ q.refs, r ∈ rs then
    have ok : Proof.Lcore.Valid [] d.term d.term (some (q.term rs)) := h.1 ▸ d.ok
    return ⟨[([says], question), ([s!"{proof}_shown"], answer)], Question.sem h.2 ok⟩
  throw "internal: the question has been written wrongly"

/-- Take the questions in turn. If all of them are answered, there is a proof that they are true. -/
def judgeAll (one : (q : Question) → Nat → IO (Option {_ls : Lines // q.Holds})) :
    (qs : List Question) → Nat → IO (Option (PLift (∀ q ∈ qs, q.Holds)) × List Lines)
  | [], _ => return (some ⟨by simp⟩, [])
  | q :: qs, i => do
    let first ← one q i
    let (rest, lines) ← judgeAll one qs (i + 1)
    match first, rest with
    | some ⟨ls, h⟩, some ⟨hs⟩ => return (some ⟨by simpa using ⟨h, hs⟩⟩, ls :: lines)
    | some ⟨ls, _⟩, none => return (none, ls :: lines)
    | none, _ => return (none, lines)

/-- Check a program. The answer is a proof that its questions are true, if they were all answered, and
the lines for lcore. -/
def check (say : String → IO Unit) (file : String) (p : Spec) :
    IO (Option (PLift (∀ q ∈ p.questions, q.Holds)) × Lines) := do
  if h : p.questions = [] then return (some ⟨by simp [h]⟩, [])
  let (lib, lines) ← library
  let taken := reserved ++ Prove.Parse.keywords ++ lines.flatMap (·.1)
  let path := System.FilePath.withExtension file "prove"
  let mut (s, all) := (lib, lines)
  let mut note := s!"there is no file {path}"
  if ← path.pathExists then
    note := ""
    try (s, all) ← loaded (.disk (← IO.FS.realPath path)) (← IO.FS.readFile path) lib lines
    catch e => note := toString e
  let names := all.flatMap (·.1)
  let defs := s.defs
  let one (q : Question) (i : Nat) : IO (Option {_ls : Lines // q.Holds}) := do
    let name := s!"need{i}"
    match judge lib.defs defs taken name (fresh names s!"{name}_says") q with
    | .ok ls =>
      say s!"  {name}, {q.why}: proved in {path}"
      return some ls
    | .error e =>
      say s!"  {name}, {q.why}: {e}"
      if let .ok t := q.theorem' taken name then say s!"    {t.replace "\n" "\n    "}"
      return none
  let (ok, shown) ← judgeAll one p.questions 1
  unless ok.isSome || note.isEmpty do say s!"  {note.replace "\n" "\n  "}"
  return (ok, lines ++ shown.flatMap (·.take 1) ++ all.drop lines.length ++ shown.flatMap (·.drop 1))

/-- What `accepted` means: a program that halts keeps its promise, and with a measure for every loop
it halts. -/
def Promise (p : Spec) : Prop := ∀ σ, p.pre.eval σ = true →
  (∀ c σ', Proof.Ev (p.body, σ) (c, σ') → p.post.eval σ' = true) ∧
  (p.body.total = true → ∃ σ', Proof.Ev (p.body, σ) (Com.skip, σ') ∧ p.post.eval σ' = true)

/-- What to say about a program with this proof. -/
def accepted (p : Spec) (_ : Promise p) : String :=
  if p.body.total then "accepted: it halts and keeps its promise"
  else "accepted: if it halts, it keeps its promise"

theorem promise {p : Spec} (h : ∀ q ∈ p.questions, q.Holds) : Promise p := fun _ hp =>
  ⟨fun _ _ e => answered_sound h hp e, fun t => answered_total h t hp⟩

def value (s : String) : Option (Name × Int) :=
  match s.splitOn "=" with
  | [x, n] => n.toInt?.map (x, ·)
  | _ => none

/-- The variables in a program, in order. -/
def variables (p : Spec) : List Name :=
  let rec exp : Exp Name → List Name
    | .lit _ => []
    | .var x => [x]
    | .add a b | .sub a b | .mul a b => exp a ++ exp b
  let rec cond : Cond Name → List Name
    | .tt => []
    | .le a b | .eq a b => exp a ++ exp b
    | .not p => cond p
    | .and p q | .or p q => cond p ++ cond q
  let rec com : Com → List Name
    | .skip => []
    | .assign x a => x :: exp a
    | .seq c d => com c ++ com d
    | .ite b c d => cond b ++ com c ++ com d
    | .loop b _ _ c => cond b ++ com c
  (cond p.pre ++ com p.body ++ cond p.post).eraseDups

/-- The store at the end, if the program halts. -/
def onProgram (p : Spec) (σ : Store) : Option Store := run 1000000 p.body σ

/-- The same, with the code of the program on the stack machine. -/
def onMachine (p : Spec) (σ : Store) : Option Store :=
  (Proof.Stack.run 1000000 (p.body.start σ)).map (·.store)

def instruction : Proof.Stack.Instr → String
  | .push n => s!"push {n}"
  | .load x => s!"load {x}"
  | .store x => s!"store {x}"
  | .op .add => "add"
  | .op .sub => "sub"
  | .op .mul => "mul"
  | .op .le => "le"
  | .op .eq => "eq"
  | .jump j => s!"jump {j}"
  | .jumpz j => s!"jumpz {j}"

def usage := "usage: whilecheck [--lcore | --code] FILE | [--run | --machine] FILE x=1 .."

def runFile (go : Spec → Store → Option Store) (p : Spec) (vs : List (Name × Int)) : IO UInt32 := do
  let σ : Store := fun x => (vs.lookup x).getD 0
  unless p.pre.eval σ do IO.println "what the program requires is not true of these values"; return 1
  match go p σ with
  | none => IO.println "it has not halted after a million steps"; return 1
  | some σ' =>
    for x in variables p do IO.println s!"{x} = {σ' x}"
    unless p.post.eval σ' do IO.println "the promise is broken"; return 1
    return 0

def read (file : String) : IO Spec := do
  match Read.file (← IO.FS.readFile file) with
  | .ok p => return p
  | .error e => throw (.userError s!"{file}: {e}")

def values (go : Spec → Store → Option Store) (f : String) (vs : List String) : IO UInt32 := do
  let some vs := vs.mapM value | IO.eprintln "a value is written x=1"; return 64
  runFile go (← read f) vs

def main (args : List String) : IO UInt32 := do
  try match args with
    | ["--lcore", f] =>
      let (ok, lines) ← check IO.eprintln f (← read f)
      let shown := (lines.map (·.2)).filter fun l => (l.splitOn "_shown = ").length > 1
      (needed lines shown).forM IO.println
      return if ok.isSome then 0 else 1
    | ["--code", f] =>
      for (x, i) in (← read f).body.compile.zipIdx do IO.println s!"{i} {instruction x}"
      return 0
    | "--run" :: f :: vs => values onProgram f vs
    | "--machine" :: f :: vs => values onMachine f vs
    | [f] =>
      if f.startsWith "-" then IO.eprintln usage; return 64
      let p ← read f
      IO.println f
      let (ok, _) ← check IO.println f p
      match ok with
      | some ⟨h⟩ => IO.println s!"  = {accepted p (promise h)}"; return 0
      | none => IO.println "  = not accepted"; return 1
    | _ => IO.eprintln usage; return 64
  catch
    | .userError e => IO.eprintln e; return 1
    | e => IO.eprintln (toString e); return 1
