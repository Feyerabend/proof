import GrowFile
import Proof.GrowVerifier

/-! `growcheck program.vm` verifies a program for the machine of *Growing a Machine* and runs it: on
the model of the machine without checks if the verifier accepts the program, and otherwise on the one
with checks.

`growcheck -C program.vm` always runs it with checks, and `growcheck -V program.vm` does not run a
program that the verifier refuses, but says why. `growcheck -n` before many files says what the
verifier answers for each, and runs none of them. -/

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

def runs (code : Array Int) (c : Bool) : IO UInt32 := do
  let out ← IO.getStdout
  let m ← go out (start code hasRoom c)
  out.flush
  match m.status with
  | .halted => return 0
  | .trapped w => IO.eprintln s!"trap: {w.text} at {m.mem.pc}"; return 1
  | .running => IO.eprintln s!"undefined at {m.mem.pc}"; return 3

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
    | [path] => pure ("", path)
    | _ => IO.eprintln "usage: growcheck [-V | -C] program.vm, or growcheck -n program.vm .."; return 2
  match ← read path with
  | .error e => IO.eprintln e; return 2
  | .ok code =>
    if how = "-C" then return ← runs code true
    match verify code with
    | .ok _ => runs code false
    | .error e =>
      if how = "-V" then IO.eprintln (verdict path (.error e)); return 2
      runs code true
