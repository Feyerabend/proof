import Book.Verdicts

/-!
# Answers to the exercises of chapter 17
-/

open Proof Proof.Lark

namespace Book.Verdicts

/-! ## A branch that is never reached -/

/-- The branches that the plan can lead to. -/
def Plan.branches : Plan → List Nat
  | .fail => []
  | .take n => [n]
  | .drop t => t.branches
  | .look t u => t.branches ++ u.branches

theorem run_mem (t : Plan) (vs : List Value) (h : t.run vs = some k) :
    k ∈ t.branches := by
  fun_induction Plan.run t vs with
  | case1 n => cases h; simp [Plan.branches]
  | case2 t _ vs ih => exact ih h
  | case3 t u vs ih => simp [Plan.branches, ih h]
  | case4 t u x y vs ih => simp [Plan.branches, ih h]
  | case5 => cases h

theorem never_reached (n : Nat) (rows : List Row)
    (hr : ∀ r ∈ rows, r.1.length = n) (h : k ∉ (plan n rows).branches) :
    ∀ vs, vs.length = n → first rows vs ≠ some k := by
  intro vs hn hk
  rw [← plan_right n rows vs hn hr] at hk
  exact h (run_mem _ _ hk)

/-- The third branch is about two leaves, but the first has taken them. -/
def tooLate : List Row :=
  [([.leaf, .any], 1),
   ([.node .any .any, .any], 2),
   ([.any, .leaf], 3)]

/-- info: [1, 1, 2, 2] -/
#guard_msgs in
#eval (plan 2 tooLate).branches

/-! ## Minus the wrong way round -/

/-- A translation that turns each subtraction around. -/
def Named.turned : Named → List String → Option Placed
  | .num n, _ => some (.num n)
  | .var x, xs => (inner x xs).map .var
  | .sub a b, xs => do return .sub (← b.turned xs) (← a.turned xs)
  | .letE x a b, xs => do
    return .letE (← a.turned xs) (← b.turned (x :: xs))

theorem turned_safe (e : Named) :
    ∀ xs p env, e.turned xs = some p → env.length = xs.length →
      (p.value env).isSome = true := by
  induction e with
  | num n => intro xs p env h _; cases h; rfl
  | var x =>
    intro xs p env h hl
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
    simpa [Placed.value, hl] using inner_in x xs i hi
  | sub a b iha ihb =>
    intro xs p env h hl
    simp only [Named.turned, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨b', hb, a', ha, rfl⟩ := h
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (iha _ _ _ ha hl)
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (ihb _ _ _ hb hl)
    simp [Placed.value, hm, hn]
  | letE x a b iha ihb =>
    intro xs p env h hl
    simp only [Named.turned, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (iha _ _ _ ha hl)
    have := ihb (x :: xs) b' (m :: env) hb (by simp [hl])
    simpa [Placed.value, hm] using this

/-- `5 - 5` does not tell the two apart, and `10 - 3` does. -/
def fives : Named := .sub (.num 5) (.num 5)

def tens : Named := .sub (.num 10) (.num 3)

/-- info: [some 0, some 7] -/
#guard_msgs in
#eval [fives, tens].map (·.value [])

/-- info: [some 0, some (-7)] -/
#guard_msgs in
#eval [fives, tens].map fun e => (e.turned []).bind (·.value [])

/-! ## Said in another way -/

/--
info: square: accepted
saved: rejected, a condition cannot be shown
unsaved: accepted
the file: not accepted
-/
#guard_msgs in
#eval judged (include_str "programs/rewritten.lark")

end Book.Verdicts
