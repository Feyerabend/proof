import Lcore.Prove.Library
import Lcore.Check.Reader

/-! Reading files in the proof language with what they import, where each term is judged by the
proved checker. -/

namespace Prove.Run

/-- Where a file is: on the disk, or in the program. -/
inductive Place
  | disk (path : System.FilePath)
  | library (name : String)

def Place.name : Place → String
  | .disk p => p.toString
  | .library x => s!"the library's {x}.prove"

structure State where
  st : St
  defs : List (String × Proof.Lcore.Entry) := []
  /-- names whose definitions were not accepted -/
  bad : List String := []
  /-- the files that are read already -/
  done : List String := []

/-- Elaborate a command, and check the result. -/
def step (s : State) (l : Nat) (c : Command) : Except String (Result × State) := do
  let at' (e : String) : String :=
    let e := match e.splitOn "unknown name " with
      | [before, x] => if s.bad.contains x then s!"{before}{x} was not accepted" else e
      | _ => e
    if e.startsWith "line " then e else s!"line {l}: {e}"
  let (r, st) ← (c.run.run s.st).mapError at'
  match Proof.Lcore.command s.defs r.line with
  | (_, .accepted _, defs) => return (r, { s with st, defs })
  | (_, .rejected e, _) => throw s!"line {l}: the checker rejects the term: {e fun _ => none}"
  | (_, .outside w, _) => throw s!"line {l}: the checker does not know {w}"

/-- The place and the text of a file that `from'` imports. A file beside it goes first. -/
def find (from' : Place) (x : String) : IO (Option (Place × String)) := do
  if let .disk p := from' then
    let q := (p.parent.getD ".") / s!"{x}.prove"
    if ← q.pathExists then return some (.disk (← IO.FS.realPath q), ← IO.FS.readFile q)
  return (library.lookup x).map ((.library x, ·))

/-- Read a file that is needed, and those that it needs. All of it must be accepted. `path` is the
files that are being read, and `each` gets the names and the line of each definition. -/
partial def load (each : List String → String → IO Unit) (path : List String) (place : Place)
    (text : String) (s : State) : IO State := do
  let stop {α} (e : String) : IO α := throw (.userError s!"{place.name}: {e}")
  let file ← match Parse.file text with | .ok f => pure f | .error e => stop e
  let mut s := s
  for (l, x) in file.imports do
    let some (p, t) ← find place x | stop s!"line {l}: there is no file {x}.prove"
    if path.contains p.name then stop s!"line {l}: {x} is imported in a circle"
    unless s.done.contains p.name do s ← load each (p.name :: path) p t s
  if path.length > 1 then
    for (l, c) in file.commands do
      match step s l c with
      | .ok (r, s') => s := s'; each c.introduces r.line
      | .error e => stop s!"{c.name} is rejected\n  {e}"
  return { s with done := place.name :: s.done }

end Prove.Run
