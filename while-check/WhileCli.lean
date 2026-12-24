import WhileReader
import WhileLcore
import ProveRun
import Proof.Compile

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

/-- Whether `proof` in `defs` is a proof of `type`, and the two lines for lcore that say so. The type is
read with `lib`, which only has the library, so nothing in a file can change what it means. -/
def judge (lib defs : List (String × Proof.Lcore.Entry)) (proof says type : String) :
    Except String Lines := do
  let question := s!":let {says} = ({type} : Type)"
  let answer := s!":let {proof}_shown = ({proof} : {says})"
  let (_, .accepted _, (_, q) :: _) := Proof.Lcore.command lib question
    | throw "internal: the question is not a type"
  let some p := defs.lookup proof | throw "not proved"
  let (_, .accepted _, _) := Proof.Lcore.command [(proof, p), (says, q)] answer
    | throw s!"{proof} says something else"
  return [([says], question), ([s!"{proof}_shown"], answer)]

/-- Check a program. The answer is whether it was accepted, and the lines for lcore. -/
def check (say : String → IO Unit) (file : String) (p : Spec) : IO (Bool × Lines) := do
  let qs := p.questions
  if qs.isEmpty then return (true, [])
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
  let mut asked := []
  let mut answered := []
  let mut ok := true
  for (q, i) in qs.zipIdx 1 do
    let name := s!"need{i}"
    let shown := do judge lib.defs s.defs name (fresh names s!"{name}_says") (← q.type taken)
    match shown with
    | .ok ls =>
      say s!"  {name}, {q.why}: proved in {path}"
      asked := asked ++ ls.take 1
      answered := answered ++ ls.drop 1
    | .error e =>
      ok := false
      say s!"  {name}, {q.why}: {e}"
      if let .ok t := q.theorem' taken name then say s!"    {t.replace "\n" "\n    "}"
  unless ok || note.isEmpty do say s!"  {note.replace "\n" "\n  "}"
  return (ok, lines ++ asked ++ all.drop lines.length ++ answered)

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
      return if ok then 0 else 1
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
      IO.println <| "  = " ++
        if !ok then "not accepted"
        else if p.body.total then "accepted: it halts and keeps its promise"
        else "accepted: if it halts, it keeps its promise"
      return if ok then 0 else 1
    | _ => IO.eprintln usage; return 64
  catch
    | .userError e => IO.eprintln e; return 1
    | e => IO.eprintln (toString e); return 1
