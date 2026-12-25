import Enkel.Check.Reader
import Grow.Check.File
import Enkel.Proof.Verifier

/-! `enkelcheck program.p` runs an enkel/0 program as `Enkel/Proof/Language.lean` says, without
compiling it. `enkelcheck -c program.p program.vm` compiles it instead, with the compiler that
`Enkel/Proof/Compile.lean` is about, and says if the theorems of `Enkel/Proof/Verifier.lean` hold for
it. -/

open Proof Proof.Enkel

def write (out : IO.FS.Stream) : Grow.Out → IO Unit
  | .number n => out.putStrLn (toString n)
  | .byte b => out.write ⟨#[b]⟩

/-- Runs until the program stops, and prints what it prints. -/
partial def go (out : IO.FS.Stream) (s : State p) : IO Grow.Status := do
  match next s with
  | none => return s.status
  | some s' =>
    for v in s'.conf.out.reverse do write out v
    go out (⟨{ s'.conf with out := [] }, s'.status⟩ : State p)

/-- The number as four bytes, with the lowest first. -/
def bytes (n : Int) : List UInt8 :=
  let n := (n % 2 ^ 32).toNat
  [0, 8, 16, 24].map fun k => .ofNat (n >>> k)

def main (args : List String) : IO UInt32 := do
  let (path, to) ← match args with
    | ["-c", path, to] => pure (path, some to)
    | [path] => pure (path, none)
    | _ => IO.eprintln "usage: enkelcheck program.p, or enkelcheck -c program.p program.vm"; return 2
  let p ← match Read.program (← IO.FS.readFile path) with
    | .ok p => pure p
    | .error (at_, why) => IO.eprintln s!"{path}:{at_.line}:{at_.col}: {why}"; return 1
  unless decide p.Ok do IO.eprintln s!"{path}: the reader gave a program that is not Ok"; return 3
  match to with
  | none =>
    let out ← IO.getStdout
    let status ← go out (start p)
    out.flush
    if let .trapped w := status then IO.eprintln s!"trap: {w.text}"; return 1
    return 0
  | some to =>
    let code := p.compile
    if code.size > Grow.maxCode then IO.eprintln s!"{path}: the code is too long"; return 1
    IO.FS.writeBinFile to ⟨("SVM".toUTF8.data.push 1) ++
      (((code.size : Int) :: code.toList).flatMap bytes).toArray⟩
    if decide p.Fits then IO.println s!"{path}: the code does what the program does, and is verified"
    else IO.println s!"{path}: a call may need more values than the machine has room for"
    return 0
