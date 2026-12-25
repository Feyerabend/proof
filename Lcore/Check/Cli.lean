import Lcore.Check.Reader

/-! `lcorecheck FILE..` checks files in the language of lcore. It ends with 0 if every command is
accepted, with 1 if some command is rejected, and with 2 if none is rejected but some use a part of
lcore that this checker does not cover. -/

open Proof.Lcore

def main (files : List String) : IO UInt32 := do
  if files.isEmpty then
    IO.eprintln "usage: lcorecheck FILE.."
    return 64
  let code ← IO.mkRef (0 : UInt32)
  for f in files do
    run (← IO.FS.readFile f) fun names name v => do
      match v with
      | .accepted d =>
        let type := (d.type.map (says names [])).getD "a type, in no universe"
        IO.println s!"accepted  {name} : {type}"
      | .rejected e => IO.println s!"rejected  {name}\n  {e names}"; code.set 1
      | .outside w => IO.println s!"outside   {name}\n  {w}"; if (← code.get) == 0 then code.set 2
      (← IO.getStdout).flush
  code.get
