import Grow.Check.File
import Grow.Proof.Threads

/-! `growcheck program.vm` verifies a program for the machine of *Growing a Machine* and runs it: on
the model of the machine without checks if the verifier accepts the program, and otherwise on the one
with checks.

`growcheck -C program.vm` always runs it with checks, and `growcheck -V program.vm` does not run a
program that the verifier refuses, but says why. `growcheck -n` before many files says what the
verifier answers for each, and runs none of them. `growcheck -T program.vm` runs it, with checks, on
the machine that has coroutines and threads. -/

open Proof.Grow

def write (out : IO.FS.Stream) : Out → IO Unit
  | .number n => out.putStrLn (toString n)
  | .byte b => out.write ⟨#[b]⟩

/-- Runs until the machine stops, and prints what the program prints. -/
partial def go (out : IO.FS.Stream) (m : State code room c) : IO (State code room c) := do
  match next m with
  | none => return m
  | some m' =>
    for v in m'.mem.out.reverse do write out v
    go out { m' with mem := { m'.mem with out := [] } }

partial def goThreads (out : IO.FS.Stream) (t : Threads.State code room) : IO (Threads.State code room) := do
  match Threads.next t with
  | none => return t
  | some t' =>
    for v in t'.mem.out.reverse do write out v
    goThreads out { t' with mem := { t'.mem with out := [] } }

/-- Says how the program stopped, at the address `pc`. -/
def finish (pc : Int) : Status → IO UInt32
  | .halted => return 0
  | .trapped w => do IO.eprintln s!"trap: {w.text} at {pc}"; return 1
  | .running => do IO.eprintln s!"undefined at {pc}"; return 3

def runs (code : Array Int) (c : Bool) : IO UInt32 := do
  let out ← IO.getStdout
  let m ← go out (start code (hasRoom []) c)
  out.flush
  finish m.mem.pc m.status

def runsThreads (code : Array Int) : IO UInt32 := do
  let out ← IO.getStdout
  let t ← goThreads out (Threads.start code hasRoom)
  out.flush
  finish (wrap t.last) t.status

/-- The code in the file at `path`, or what to say about the file. -/
def read (path : String) : IO (Except String (Array Int)) := do
  let some bytes ← (some <$> IO.FS.readBinFile path) <|> pure none
    | return .error s!"{path}: cannot open"
  return (load bytes).mapError (s!"{path}: {·}")

def verdict (path : String) : Except (Nat × String) Table → String
  | .ok _ => s!"{path}: verified"
  | .error (pc, why) => s!"{path}: not verified: at {pc}: {why}"

def main (args : List String) : IO UInt32 := do
  if let "-n" :: paths := args then
    for path in paths do
      match ← read path with
      | .ok code => IO.println (verdict path (verify code))
      | .error e => IO.println e
    return 0
  let (how, path) ← match args with
    | ["-C", path] => pure ("-C", path)
    | ["-V", path] => pure ("-V", path)
    | ["-T", path] => pure ("-T", path)
    | [path] => pure ("", path)
    | _ => IO.eprintln "usage: growcheck [-V | -C | -T] program.vm, or growcheck -n program.vm .."; return 2
  match ← read path with
  | .error e => IO.eprintln e; return 2
  | .ok code =>
    if how = "-C" then return ← runs code true
    if how = "-T" then return ← runsThreads code
    match verify code with
    | .ok _ => runs code false
    | .error e =>
      if how = "-V" then IO.eprintln (verdict path (.error e)); return 2
      runs code true
