import Book.Trusts
import Enkel.Check.Reader

/-!
# When the machine runs out

The code of chapter 10 of the book: programs with procedures, run by the rules
of the language and as code on the machine, a program that ends by the rules
but not on the machine, and what the code of a program is good for. The
language is in `Enkel/Proof/Language.lean`, and the proofs about its compiler
in `Enkel/Proof/Compile.lean` and `Enkel/Proof/Verifier.lean`.
-/

open Proof Proof.Grow
open Proof.Enkel (Program Proc Alike Full)

namespace Book.Calls
open Book.Traps Book.Trusts

variable {p : Program} {room : Mem → Nat → Bool}

/-! ## Programs as text -/

def factorial := "
  procedure fac[n];
  begin
    if n = 0 then return 1;
    call fac[n - 1];
    return n * rval
  end;
  begin call fac[5]; print rval end."

/-- The program in a text. -/
def read (text : String) : Program :=
  match Enkel.Read.program text with
  | .ok p => p
  | .error _ => ⟨[], .skip⟩

/-- At most `k` steps by the rules of the language. -/
def steps : Nat → Enkel.State p → Enkel.State p
  | 0, s => s
  | k + 1, s => match Enkel.next s with
    | none => s
    | some s' => steps k s'

/-- What has been printed, or how much if it is long, and how it ended. -/
def tell (out : List Out) (status : Status) : IO Unit := do
  let show_ : Out → String
    | .number n => toString n
    | .byte b => s!"byte {b}"
  match out with
  | x :: _ :: _ :: _ :: _ :: _ =>
    IO.println s!"{out.length} lines, the last {show_ x}"
  | _ => for x in out.reverse do IO.println (show_ x)
  match status with
  | .running => IO.println "still running"
  | .halted => IO.println "halted"
  | .trapped w => IO.println s!"trap: {w.text}"

/-- By the rules of the language. -/
def rules (text : String) : IO Unit := do
  let s := steps 100000 (Enkel.start (read text))
  tell s.conf.out s.status

/-- As code on the machine with checks. -/
def machine (text : String) : IO Unit := do
  let m := run 100000 (start (read text).compile (hasRoom []) true)
  tell m.mem.out m.status

/--
info: 120
halted
-/
#guard_msgs in
#eval rules factorial

/--
info: 120
halted
-/
#guard_msgs in
#eval machine factorial

/-- The code as `list` shows it, in two columns. -/
def columns (code : Array Int) : IO Unit := do
  let (text, _) ← IO.FS.withIsolatedStreams (list code)
  let all := text.trimAscii.toString.splitOn "\n"
  let half := (all.length + 1) / 2
  for i in List.range half do
    let left := all.getD i ""
    let right := all.getD (half + i) ""
    IO.println (if right = "" then left else
      left ++ "".pushn ' ' (24 - left.length) ++ right)

/--
info: 0    PUSH 5             26   LOAD 0
2    CALL 11 1          28   PUSH 1
5    DROP               30   SUB
6    PUSH 0             31   CALL 11 1
8    LOADM              34   DROP
9    PRINT              35   PUSH 0
10   HALT               37   LOAD 0
11   LOAD 0             39   PUSH 0
13   PUSH 0             41   LOADM
15   EQ                 42   MUL
16   JZ 26              43   STOREM
18   PUSH 0             44   PUSH 0
20   PUSH 1             46   RET
22   STOREM             47   PUSH 0
23   PUSH 0             49   RET
25   RET
-/
#guard_msgs in
#eval columns (read factorial).compile

/-! ## Down to 0 -/

def down (n : Nat) := s!"
  procedure down[n];
  begin
    print n;
    if n > 0 then call down[n - 1]
  end;
  call down[{n}]."

/-- The same program as a tree. -/
def tree (n : Nat) : Program where
  procs := [{
    params := 1
    locals := 0
    body := .seq (.print (.loc 0))
      (.when (.rel .gt (.loc 0) (.num 0))
        (.call 0 [.bin .sub (.loc 0) (.num 1)])) }]
  body := .call 0 [.num n]

/-- info: true -/
#guard_msgs in
#eval reprStr (read (down 300)) == reprStr (tree 300)

/--
info: 3
2
1
0
halted
-/
#guard_msgs in
#eval rules (down 3)

/--
info: 301 lines, the last 0
halted
-/
#guard_msgs in
#eval rules (down 300)

/--
info: 255 lines, the last 46
trap: stack overflow
-/
#guard_msgs in
#eval machine (down 300)

/--
info: 255 lines, the last 0
trap: stack overflow
-/
#guard_msgs in
#eval machine (down 254)

/-! ## A program that ends by the rules -/

/-- What `tree n` prints, the latest first. -/
def numbers (n : Nat) : List Out :=
  (List.range (n + 1)).map fun (i : Nat) => .number i

/-- The state where `tree n` ends. -/
def ended (n : Nat) : Enkel.State (tree n) :=
  ⟨{ todo := [], out := numbers n }, .halted⟩

/-- A call prints the numbers from `n` down, and is done. -/
theorem call_down {n : Nat} (h : n < 2 ^ 31) (out : List Out)
    (calls : List (List Enkel.Item × List Int)) :
    Reach (S := Enkel.State (tree k))
      ⟨{ todo := [.run ((tree k).proc 0).body],
         locs := [n], calls, out }, .running⟩
      ⟨{ todo := [], locs := [n], calls, out := numbers n ++ out },
        .running⟩ := by
  induction n generalizing out calls with
  | zero => exact .step rfl (.step rfl (.step rfl .refl))
  | succ n ih =>
    have hw : wrap (↑(n + 1) - 1) = n := by
      rw [wrap_id (by omega)]; omega
    have hr : numbers (n + 1) ++ out
        = numbers n ++ .number ↑(n + 1) :: out := by
      simp [numbers, List.range_succ]
    have call : Language.Step (S := Enkel.State (tree k))
        ⟨{ todo := [.run (.call 0 [.bin .sub (.loc 0) (.num 1)])],
           locs := [↑(n + 1)], calls, out := .number ↑(n + 1) :: out },
          .running⟩
        ⟨{ todo := [.run ((tree k).proc 0).body], locs := [n],
           calls := ([], [↑(n + 1)]) :: calls,
           out := .number ↑(n + 1) :: out }, .running⟩ := by
      rw [← hw]; rfl
    rw [hr]
    refine .step rfl (.step rfl (.step ?_ (.step call
      ((ih (by omega) _ _).trans (.step rfl .refl)))))
    show Enkel.next _ = _
    simp [Enkel.next, Enkel.Item.next, Enkel.Exp.eval, Enkel.Rel.holds,
      bind, Except.bind, pure, Except.pure, bit]

/-- By the rules, `tree n` always comes to its end. -/
theorem down_ends (n : Nat) (h : n < 2 ^ 31) :
    Reach (Enkel.start (tree n)) (ended n) := by
  have := (call_down (k := n) h [] [([], [])]).trans
    (.step rfl (.step rfl .refl))
  rw [List.append_nil] at this
  exact .step rfl this

theorem down_full :
    (run 5000 (start (tree 300).compile (hasRoom []) true)).status
      = .trapped .overflow := by
  decide +kernel

/-- On the machine it does not. -/
theorem never_alike {m : State (tree 300).compile (hasRoom []) true}
    (r : Reach (start (tree 300).compile (hasRoom []) true) m) :
    ¬ Alike (ended 300) m := by
  intro ⟨h, _⟩
  have h : m.status = .halted := h
  have e := r.unique (by intro h'; rw [h] at h'; cases h')
    (run_reach 5000 _) (by intro h'; rw [down_full] at h'; cases h')
  rw [e, down_full] at h
  cases h

/-! ## A program that never ends -/

def again := "
  procedure again[]; call again[];
  call again[]."

/-- info: still running -/
#guard_msgs in
#eval rules again

/-- info: trap: too many nested calls -/
#guard_msgs in
#eval machine again

/-! ## The same reason -/

def zero := "
  begin print 1; print 7 / rval; print 2 end."

/--
info: 1
trap: division by zero
-/
#guard_msgs in
#eval rules zero

/--
info: 1
trap: division by zero
-/
#guard_msgs in
#eval machine zero

/-! ## Without the checks -/

/-- info: (true, true) -/
#guard_msgs in
#eval let p := read factorial; (decide p.Ok, decide p.Fits)

/--
info: 120
halted
-/
#guard_msgs in
#eval bare (read factorial).compile

/-- If the code halts, the program does, and has printed the same. -/
theorem halted_right (ok : p.Ok) (fits : p.Fits)
    {m : State p.compile room false}
    (r : Reach (start p.compile room false) m) (h : m.status = .halted) :
    ∃ s, Reach (Enkel.start p) s ∧ s.status = .halted
      ∧ s.conf.out = m.mem.out := by
  obtain ⟨s, hs, out, h' | h' | ⟨w, h', _⟩⟩ :=
    Enkel.enkel_backward ok fits r
  · rw [h] at h'; cases h'
  · exact ⟨s, hs, h'.symm.trans h, out.symm⟩
  · rw [h] at h'; cases h'

/-! ## Beside the array -/

def beside := "
  array A:3, B:3;
  var i;
  begin
    i is 4;
    A.i is 7;
    print B.1
  end."

/--
info: 7
halted
-/
#guard_msgs in
#eval rules beside

end Book.Calls
