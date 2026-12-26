import Book.Traps
import Enkel.Proof.Verifier

/-!
# Verify once, then trust

The code of chapter 9 of the book: the machine without its checks, what the
verifier says about some programs, and a proof that it accepts the code of
every sum that there is room for. The verifier is in
`Grow/Proof/Verifier.lean`.
-/

open Proof Proof.Grow

namespace Book.Trusts
open Book.Traps

variable {code : Array Int} {room : Mem → Nat → Bool}

/-! ## Without the checks -/

/-- As `go`, but on the machine that leaves out the checks. -/
def bare (code : Array Int) : IO Unit := do
  let m := run 100000 (start code (hasRoom []) false)
  for x in m.mem.out.reverse do
    match x with
    | .number n => IO.println n
    | .byte b => IO.println s!"byte {b}"
  match m.status with
  | .running =>
    if (next m).isSome then IO.println "still running"
    else IO.println s!"no rule at {m.mem.pc}"
  | .halted => IO.println "halted"
  | .trapped w => IO.println s!"trap: {w.text} at {m.mem.pc}"

/-- The function at 10 gets one value, and adds two. -/
def thief : Array Int :=
  #[1, 5, 1, 7, 17, 10, 1, 5, 5, 0,
    2, 1, 3, 18]

/--
info: 0    PUSH 5
2    PUSH 7
4    CALL 10 1
7    PRINT
8    PRINT
9    HALT
10   ADD
11   PUSH 3
13   RET
-/
#guard_msgs in
#eval list thief

/-- info: trap: stack underflow at 10 -/
#guard_msgs in
#eval go thief

/--
info: 3
12
halted
-/
#guard_msgs in
#eval bare thief

/-- info: no rule at 0 -/
#guard_msgs in
#eval bare #[2, 0]

/-! ## What the verifier says -/

/-- Says why a program is refused, or how many values there are at each
instruction, after its position. -/
def look (code : Array Int) : IO Unit := do
  match verify code with
  | .error (pc, why) => IO.println s!"refused at {pc}: {why}"
  | .ok t =>
    let mut i := 0
    while i < code.size do
      let some op := Op.ofCode code[i]! | return
      let more := (code.extract (i + 1) (i + 1 + op.operands)).toList
      let n := toString i
      let d := match t.seen[i]? with
        | some (d, _) => toString d
        | none => "-"
      IO.println (n ++ "".pushn ' ' (5 - n.length) ++ d ++
        "".pushn ' ' (4 - d.length) ++
        " ".intercalate (opName op :: more.map toString))
      i := i + 1 + op.operands

/--
info: 0    0   PUSH 5
2    1   CALL 7 1
5    1   PRINT
6    0   HALT
7    1   LOAD 0
9    2   JZ 23
11   1   LOAD 0
13   2   LOAD 0
15   3   PUSH 1
17   4   SUB
18   3   CALL 7 1
21   3   MUL
22   2   RET
23   1   PUSH 1
25   2   RET
-/
#guard_msgs in
#eval look (factorial 5)

/-- info: refused at 10: a pop from a frame with too few values -/
#guard_msgs in
#eval look thief

/-- PUSH 1, JZ 6, PUSH 8, PRINT, HALT. The jump is never made. -/
def uneven : Array Int := #[1, 1, 7, 6, 1, 8, 5, 0]

/--
info: 8
halted
-/
#guard_msgs in
#eval go uneven

/-- info: refused at 6: paths meet with different numbers of values -/
#guard_msgs in
#eval look uneven

/-- The function at 15 is called with two values, and then with one. -/
def twice : Array Int :=
  #[1, 10, 1, 20, 17, 15, 2, 5, 1, 30, 17, 15, 1, 5, 0,
    15, 1, 18]

/--
info: 0    PUSH 10
2    PUSH 20
4    CALL 15 2
7    PRINT
8    PUSH 30
10   CALL 15 1
13   PRINT
14   HALT
15   LOAD 1
17   RET
-/
#guard_msgs in
#eval list twice

/--
info: 20
trap: no such local at 15
-/
#guard_msgs in
#eval go twice

/--
info: 20
no rule at 15
-/
#guard_msgs in
#eval bare twice

/-- info: refused at 10: a function called with different numbers of arguments -/
#guard_msgs in
#eval look twice

/-! ## Sums are always accepted -/

open Book.Sums (Exp)
open Proof.Enkel (Marks Row)

/-- How many values there are before each instruction of a sum, if there are
`d` when it begins. The number after PUSH is no instruction. -/
def marks (d : Nat) : Exp → Marks
  | .num _ => [some (d, 0), none]
  | .add a b => marks d a ++ marks (d + 1) b ++ [some (d + 2, 0)]

theorem marks_length (e : Exp) :
    (marks d e).length = (cells e).length := by
  induction e generalizing d <;> simp_all [marks, cells]

theorem marks_row (e : Exp) : Row (cells e) (marks d e) := by
  induction e generalizing d with
  | num n => exact .one .push rfl .nil
  | add a b ha hb => exact (ha.append hb).append (.zero .add rfl .nil)

/-- The marks `xs` stand from position `i`. -/
def Marked (ms : Marks) (i : Nat) (xs : Marks) : Prop :=
  ∀ (k : Nat) x, xs[k]? = some x → ms[i + k]? = some x

theorem Marked.left {ms xs ys : Marks} (h : Marked ms i (xs ++ ys)) :
    Marked ms i xs := by
  intro k x hk
  have ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 hk
  exact h k x (by rw [List.getElem?_append_left lt]; exact hk)

theorem Marked.right {ms xs ys : Marks} (h : Marked ms i (xs ++ ys)) :
    Marked ms (i + xs.length) ys := by
  intro k x hk
  rw [Nat.add_assoc]
  apply h _ x
  rw [List.getElem?_append_right (by omega)]
  simpa using hk

theorem word_at {i : Nat} {z : Int} (h : code[i]? = some z) :
    code.getD i y = z := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- The first mark of a sum says how many values there are. -/
theorem marks_first (e : Exp) : (marks d e)[0]? = some (some (d, 0)) := by
  induction e generalizing d with
  | num n => rfl
  | add a b ha _ =>
    have ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 (ha (d := d))
    rw [marks, List.append_assoc, List.getElem?_append_left lt]
    exact ha

theorem sum_good {ms : Marks} (e : Exp) (h : Has code i (cells e))
    (hm : Marked ms i (marks d e)) (free : d + need e ≤ 256)
    (after : ms[i + (cells e).length]? = some (some (d + 1, 0))) :
    ∀ k < (cells e).length, Enkel.Good code ms (i + k) := by
  induction e generalizing i d with
  | num n =>
    intro k hk d' fn hx
    simp only [cells, List.length_cons, List.length_nil, need] at hk after free
    match k, hk with
    | 0, _ =>
      have h0 := word_at (y := -1) (h 0 1 rfl)
      have ⟨h1, _⟩ := Array.getElem?_eq_some_iff.1 (h 1 n rfl)
      have := hm 0 _ rfl
      rw [hx] at this
      cases this
      have lt : ¬ code.size < i + 0 + 1 + 1 := by omega
      have le : ¬ limit < d + 1 := by simp only [limit]; omega
      refine ⟨⟨[(i + 2, d + 1)], none⟩, ?_, by simpa using after, by simp⟩
      unfold flow
      rw [h0]
      simp [Op.ofCode, Op.all, Op.operands, Op.takes, Op.leaves,
        lt, le]
    | 1, _ =>
      have := hm 1 _ rfl
      rw [hx] at this
      cases this
  | add a b ha hb =>
    simp only [need] at free
    have hl := h.left.left
    have hr := h.left.right
    have ml := hm.left.left
    have mr := hm.left.right
    have h2 := h.right 0 2 rfl
    have m2 := hm.right 0 _ rfl
    simp only [marks_length, List.length_append] at mr m2 h2
    have mid := mr 0 _ (marks_first b)
    intro k hk
    simp only [cells, List.length_append, List.length_singleton] at hk after
    by_cases ka : k < (cells a).length
    · exact ha hl ml (by omega) mid k ka
    by_cases kb : k < (cells a).length + (cells b).length
    · have := hb hr mr (by omega) (by simpa [Nat.add_assoc] using m2)
        (k - (cells a).length) (by omega)
      rwa [show i + (cells a).length + (k - (cells a).length) = i + k by
        omega] at this
    · obtain rfl : k = (cells a).length + (cells b).length := by omega
      intro d' fn hx
      rw [Nat.add_zero, hx] at m2
      cases m2
      have ⟨h1, _⟩ := Array.getElem?_eq_some_iff.1 h2
      have h0 := word_at (y := -1) h2
      simp only [Nat.add_zero] at h0 h1
      refine ⟨⟨[(i + ((cells a).length + (cells b).length) + 1, d + 1)],
        none⟩, ?_, by simpa [Nat.add_assoc] using after, by simp⟩
      have lt : ¬ code.size <
        i + ((cells a).length + (cells b).length) + 1 := by omega
      have le : ¬ limit < d + 1 := by simp only [limit]; omega
      unfold flow
      rw [h0]
      simp [Op.ofCode, Op.all, Op.operands, Op.takes, Op.leaves,
        lt, le]

theorem sum_accepted (e : Exp) (free : need e ≤ 256) :
    ∃ t, verify (program e) = .ok t := by
  let ms := marks 0 e ++ [some (1, 0), some (0, 0)]
  have has := program_has e
  have hm : Marked ms 0 ms := fun k x h => by simpa using h
  have len : (marks 0 e).length = (cells e).length := marks_length e
  have m5 := hm.right 0 _ rfl
  have m0 := hm.right 1 _ rfl
  have h5 := has.right 0 5 rfl
  have h0 := has.right 1 0 rfl
  simp only [len, Nat.zero_add, Nat.add_zero] at m5 m0 h5 h0
  have size : (program e).size = (cells e).length + 2 := by simp [program]
  refine Enkel.marks_verified (ms := ms) ?_ (fun i => ?_) ?_
  · exact (marks_row e).append (.zero .print rfl (.zero .halt rfl .nil))
  · by_cases hi : i < (cells e).length
    · have := sum_good e has.left hm.left (by omega) (by simpa using m5) i hi
      rwa [Nat.zero_add] at this
    · intro d fn hx
      have ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 hx
      have lt : i < (cells e).length + 2 := by simpa [ms, len] using lt
      rcases (by omega : i = (cells e).length ∨ i = (cells e).length + 1)
        with rfl | rfl
      · rw [m5] at hx
        cases hx
        refine ⟨⟨[((cells e).length + 1, 0)], none⟩, ?_, by simpa using m0,
          by simp⟩
        unfold flow
        rw [word_at h5]
        simp [Op.ofCode, Op.all, Op.operands, Op.takes,
          Op.leaves, size]
      · rw [m0] at hx
        cases hx
        refine ⟨⟨[], none⟩, ?_, by simp, by simp⟩
        unfold flow
        rw [word_at h0]
        simp [Op.ofCode, Op.all, Op.operands, Op.takes,
          Op.leaves, size]
  · have ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 (marks_first (d := 0) e)
    rw [List.getElem?_append_left lt]
    exact marks_first e

theorem bare_right (e : Exp) (short : Short e) (free : need e ≤ 256) :
    ∃ m, Ev (start (program e) room false) m ∧
      m.status = .halted ∧ m.mem.out = [.number (wrap e.value)] := by
  have ⟨m, ⟨final, run⟩, halted, out⟩ :=
    program_right (room := room) e short free
  have ⟨_, ok⟩ := sum_accepted e free
  exact ⟨m.unchecked, ⟨final, Enkel.reach_unchecked ok run⟩, halted, out⟩

/-- info: refused at 512: more values than the stack has room for -/
#guard_msgs in
#eval look (program (deep 256))

end Book.Trusts
