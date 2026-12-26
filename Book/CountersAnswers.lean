import Book.Counters

/-! The answers to the exercises of chapter 22 of the book. -/

open Proof
open Language (Step Final final_stops det)

namespace Book.Counters

/-! ## Waiting -/

def wait : List Instr := [.down "a" 0]

theorem wait_fits : Fits wait := by
  intro i x j h
  match i with
  | 0 => cases h; exact Nat.zero_le _
  | _ + 1 => simp [wait] at h

theorem waits {r : Counters} (h : r "a" = 0) {s : State wait}
    (reach : Reach ⟨0, r⟩ s) : s = ⟨0, r⟩ :=
  reach.keeps (I := fun s => s = ⟨0, r⟩)
    (fun step same => by
      subst same
      simp only [Step, next, wait, List.getElem?_cons_zero, h,
        ite_true] at step
      cases step; rfl) rfl

theorem never_done {r : Counters} (h : r "a" = 0) :
    ¬ ∃ v : State wait, Ev ⟨0, r⟩ v := by
  rintro ⟨v, final, reach⟩
  cases waits h reach
  cases final

theorem any_promise {r : Counters} (h : r "a" = 0) (v : State wait)
    (ends : Ev ⟨0, r⟩ v) : v.counters "a" = 17 :=
  (never_done h ⟨v, ends⟩).elim

/-! ## Out of the code -/

def leap : List Instr := [.down "a" 7]

theorem leap_stuck : ∃ s : State leap, Reach ⟨0, start 0 0⟩ s ∧
    ¬ Final s ∧ ¬ ∃ s', Step s s' := by
  refine ⟨⟨7, start 0 0⟩, .step rfl .refl, ?_, ?_⟩
  · intro final
    cases final
  · rintro ⟨s', step⟩
    cases step

/-! ## The compiler -/

open Proof.Stack (Store)

/-- Six instructions for each, so that instruction `j` begins at `6 * j`. -/
def block : Instr → List Stack.Instr
  | .up x => [.push 0, .load x, .op .add, .push 1, .op .add, .store x]
  | .down x j =>
    [.load x, .jumpz (6 * j), .load x, .push 1, .op .sub, .store x]

def compile (code : List Instr) : List Stack.Instr := code.flatMap block

variable {code : List Instr}

theorem block_length (c : Instr) : (block c).length = 6 := by
  cases c <;> rfl

theorem compile_length : (compile code).length = 6 * code.length := by
  induction code with
  | nil => rfl
  | cons c code ih =>
    simp only [compile, List.flatMap_cons, List.length_append,
      block_length, List.length_cons] at ih ⊢
    omega

/-- Where to find instruction `k` of block `i`. -/
theorem compile_at {c : Instr} (h : code[i]? = some c) (hk : k < 6) :
    (compile code)[6 * i + k]? = (block c)[k]? := by
  induction code generalizing i with
  | nil => simp at h
  | cons d code ih =>
    have len := block_length d
    cases i with
    | zero =>
      cases h
      simp only [compile, List.flatMap_cons]
      rw [List.getElem?_append_left (by omega)]
      simp
    | succ i =>
      rw [← ih h]
      simp only [compile, List.flatMap_cons]
      rw [List.getElem?_append_right (by omega)]
      congr 1
      omega

abbrev Machine (code : List Instr) := Stack.State (compile code)

/-- The machine when it is about to begin on the next instruction. -/
def place (s : State code) : Machine code :=
  ⟨6 * s.pos, [], fun x => (s.counters x : Int)⟩

/-- The machine is at `t`, or inside a block and on its way to `t`. -/
inductive Soon : Machine code → Machine code → Prop
  | here : Soon t t
  | later : m.pos % 6 ≠ 0 → Step m m' → Soon m' t → Soon m t

/-- Inside a block a step goes one forward, or to the start of a block. -/
theorem forward {m m' : Machine code} (step : Step m m') :
    m'.pos = m.pos + 1 ∨ m'.pos % 6 = 0 := by
  have jumps : ∀ {i : Nat} {c}, (compile code)[i]? = some c →
      (∀ j, c ≠ Stack.Instr.jump j) ∧
      ∀ j, c = Stack.Instr.jumpz j → j % 6 = 0 := by
    intro i c h
    obtain ⟨d, _, h⟩ := List.mem_flatMap.1 (List.mem_of_getElem? h)
    cases d <;> simp only [block, List.mem_cons, List.not_mem_nil] at h <;>
      rcases h with h | h | h | h | h | h | h <;> cases h <;> simp
  cases step with
  | jump h => exact ((jumps h).1 _ rfl).elim
  | zero h => exact .inr ((jumps h).2 _ rfl)
  | _ => exact .inl rfl

theorem set_cast (r : Counters) (x : String) {n : Nat} {z : Int}
    (h : z = n) : (fun y => if y = x then z else (r y : Int)) =
      fun y => ((r.set x n y : Nat) : Int) := by
  funext y
  by_cases e : y = x <;> simp [Counters.set, e, h]

theorem inside (i k : Nat) (h : k % 6 ≠ 0) : (6 * i + k) % 6 ≠ 0 := by
  omega

/-- The machine can begin on every step of the counters, and is then on
its way to the place after it. -/
theorem begins {s s' : State code} (step : next s = some s') :
    ∃ m, Step (place s) m ∧ Soon m (place s') := by
  obtain ⟨i, r⟩ := s
  simp only [next] at step
  split at step
  · next x h =>
    cases step
    have at' (k) (hk : k < 6 := by decide) := compile_at h hk
    refine ⟨_, .push (at' 0), ?_⟩
    refine .later (inside i 1 (by decide)) (.load (at' 1)) ?_
    refine .later (inside i 2 (by decide)) (.op (at' 2)) ?_
    refine .later (inside i 3 (by decide)) (.push (at' 3)) ?_
    refine .later (inside i 4 (by decide)) (.op (at' 4)) ?_
    refine .later (inside i 5 (by decide)) (.store (at' 5)) ?_
    rw [set_cast r x (n := r x + 1) (by simp [Stack.Op.eval])]
    exact .here
  · next x j h =>
    have at' (k) (hk : k < 6 := by decide) := compile_at h hk
    refine ⟨_, .load (at' 0), ?_⟩
    split at step
    · next zero =>
      cases step
      simp only [zero]
      exact .later (inside i 1 (by decide)) (.zero (at' 1)) .here
    · next more =>
      cases step
      refine .later (inside i 1 (by decide))
        (.other (at' 1) (Int.natCast_ne_zero.2 more)) ?_
      refine .later (inside i 2 (by decide)) (.load (at' 2)) ?_
      refine .later (inside i 3 (by decide)) (.push (at' 3)) ?_
      refine .later (inside i 4 (by decide)) (.op (at' 4)) ?_
      refine .later (inside i 5 (by decide)) (.store (at' 5)) ?_
      rw [set_cast r x (n := r x - 1) (by simp [Stack.Op.eval]; omega)]
      exact .here
  · cases step

/-- `m` carries out `s`. -/
def Carries (m : Machine code) (s : State code) : Prop :=
  s.pos ≤ code.length ∧ Soon m (place s)

theorem place_final {s : State code} (final : Final s) :
    Final (place s) := by
  show 6 * s.pos = _
  rw [compile_length, show s.pos = _ from final]

def compiled (fits : Fits code) :
    Simulation (Machine code) (State code) Carries where
  work m := (6 - m.pos % 6) % 6
  step := by
    rintro m m' s ⟨inside, soon⟩ step
    cases soon with
    | here =>
      right
      rcases goes_on inside with final | ⟨s', next⟩
      · exact (final_stops (place_final final) step).elim
      · obtain ⟨m₁, first, soon⟩ := begins next
        cases det first step
        exact ⟨s', next, next_fits fits next, soon⟩
    | later within first soon =>
      cases det first step
      refine .inl ⟨⟨inside, soon⟩, ?_⟩
      have := forward step
      omega
  stop := by
    rintro m s ⟨inside, soon⟩ stops
    cases soon with
    | here =>
      rcases goes_on inside with final | ⟨s', next⟩
      · exact ⟨place_final final, final⟩
      · obtain ⟨m₁, first, _⟩ := begins next
        exact (stops _ first).elim
    | later _ first _ => exact (stops _ first).elim

theorem at_start (r : Counters) :
    Carries (code := code) (place ⟨0, r⟩) ⟨0, r⟩ :=
  ⟨Nat.zero_le _, .here⟩

theorem compiled_halts (fits : Fits code) (r : Counters) :
    (∃ m, Ev (place (code := code) ⟨0, r⟩) m) ↔
      ∃ s : State code, Ev ⟨0, r⟩ s :=
  (compiled fits).halts (at_start r)

theorem plus_fits : Fits plus := by
  intro i x j h
  match i with
  | 0 | 1 | 2 => cases h <;> decide
  | _ + 3 => simp [plus] at h

def sum_of (a b : Nat) : Option Int :=
  (Stack.run 1000 (place (code := plus) ⟨0, start a b⟩)).map
    (·.store "a")

/-- info: some 42 -/
#guard_msgs in
#eval sum_of 30 12

end Book.Counters
