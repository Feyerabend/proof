import LcoreReader

/-! `lcorecheck FILE..` checks files in the language of lcore. It ends with 0 if every command is
accepted, with 1 if some command is rejected, and with 2 if none is rejected but some use a part of
lcore that this checker does not cover. -/

open Proof.Lcore

def main (files : List String) : IO UInt32 := do
  if files.isEmpty then
    IO.eprintln "usage: lcorecheck FILE.."
    return 64
  let mut code : UInt32 := 0
  for f in files do
    for (name, v) in run (← IO.FS.readFile f) do
      match v with
      | .accepted d => IO.println s!"accepted  {name} : {says [] d.type}"
      | .rejected e => IO.println s!"rejected  {name}\n  {e}"; code := 1
      | .outside w => IO.println s!"outside   {name}\n  {w}"; if code == 0 then code := 2
  return code
