import Book.Calls

/-!
# Answers to the exercises of chapter 10
-/

open Proof Proof.Grow
open Proof.Enkel (Program Exp Alike Full)

namespace Book.Calls
open Book.Traps Book.Trusts

variable {p : Program} {room : Mem → Nat → Bool}

/-! ## What is in `rval` -/

def old := "
  procedure seven[]; return 7;
  procedure nothing[]; return;
  begin
    call seven[];
    call nothing[];
    print rval
  end."

/--
info: 7
halted
-/
#guard_msgs in
#eval machine old

/-! ## With a loop -/

def loop (n : Nat) := s!"
  procedure down[n];
  do begin print n; n is n - 1 end while n >= 0;
  call down[{n}]."

/--
info: 5001 lines, the last 0
halted
-/
#guard_msgs in
#eval machine (loop 5000)

/-! ## A program that does not fit -/

/-- `1 + (1 + (1 + ...))` with `n` plus signs. -/
def ones : Nat → Exp
  | 0 => .num 1
  | n + 1 => .bin .add (.num 1) (ones n)

def wide : Program where
  procs := []
  body := .seq (.print (.num 1)) (.when (.num 0) (.print (ones 256)))

/-- info: (true, false) -/
#guard_msgs in
#eval (decide wide.Ok, decide wide.Fits)

/-- info: refused at 519: more values than the stack has room for -/
#guard_msgs in
#eval look wide.compile

/--
info: 1
halted
-/
#guard_msgs in
#eval go wide.compile

/-! ## The same reason -/

theorem trapped_right (ok : p.Ok) (fits : p.Fits)
    {m : State p.compile room false}
    (r : Reach (start p.compile room false) m)
    (h : m.status = .trapped w) (hw : w.full = false) :
    ∃ s, Reach (Enkel.start p) s ∧ s.status = .trapped w
      ∧ s.conf.out = m.mem.out := by
  obtain ⟨s, hs, out, h' | h' | ⟨w', h', full⟩⟩ :=
    Enkel.enkel_backward ok fits r
  · rw [h] at h'; cases h'
  · exact ⟨s, hs, h'.symm.trans h, out.symm⟩
  · rw [h] at h'; cases h'; rw [hw] at full; cases full

/-! ## Without an end -/

def endless : Program where
  procs := [{ params := 0, locals := 0, body := .call 0 [] }]
  body := .call 0 []

/-- info: true -/
#guard_msgs in
#eval reprStr (read again) == reprStr endless

theorem never_ends {s : Enkel.State endless}
    (r : Reach (Enkel.start endless) s) : s.status = .running := by
  have key := r.keeps (I := fun s => s.status = .running ∧
      s.conf.todo = [.run (.call 0 [])]) ?_ ⟨rfl, rfl⟩
  · exact key.1
  · intro ⟨m, st⟩ b h ⟨h1, h2⟩
    cases m
    cases h1
    cases h2
    cases h
    exact ⟨rfl, rfl⟩

end Book.Calls
