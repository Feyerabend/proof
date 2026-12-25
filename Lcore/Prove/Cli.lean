import Lcore.Prove.Run

/-! `lcoreprove FILE` turns the definitions and proofs of a file into terms of lcore, and lets the
proved checker judge each of them. It ends with 0 if all are accepted, and otherwise with 1.
`lcoreprove --lcore FILE` writes the terms instead, for `lcorecheck` or for the C kernel. -/

open Prove Prove.Run

def run (lcore : Bool) (file : String) : IO UInt32 := do
  let each := fun _ line => if lcore then IO.println line else pure ()
  let mut s : State := { st := ← IO.ofExcept start }
  s ← load each ["base.prove", ""] (.library "base") baseText s
  let text ← IO.FS.readFile file
  let place := Place.disk (← IO.FS.realPath file)
  -- only what it imports, since the file itself may have faults
  s ← load each [place.name] place text s
  let mut code := 0
  for (l, c) in (← IO.ofExcept (Parse.file text)).commands do
    match step s l c with
    | .ok (r, s') =>
      s := s'
      IO.println (if lcore then r.line else s!"accepted  {c.name} : {r.shown}")
    | .error e =>
      s := { s with bad := c.introduces ++ s.bad }
      code := 1
      let e := s!"rejected  {c.name}\n  {e.replace "\n" "\n  "}"
      if lcore then IO.eprintln e else IO.println e
    (← IO.getStdout).flush
  return code

def main (args : List String) : IO UInt32 := do
  let (lcore, file) ← match args with
    | ["--lcore", f] => pure (true, f)
    | [f] => pure (false, f)
    | _ => IO.eprintln "usage: lcoreprove [--lcore] FILE"; return 64
  try run lcore file catch
    | .userError e => IO.eprintln e; return 1
    | e => IO.eprintln s!"{file}: {e}"; return 1
