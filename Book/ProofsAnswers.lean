import Book.Proofs

/-! Answers to the exercises of chapter 19. -/

namespace Book.Proofs
open Claim

abbrev c := letter 2

/-! ## One step at a time -/

def chain : Term :=
  .fn (implies a b) (.fn (implies b c) (.fn a
    (.call (.var 1) (.call (.var 2) (.var 0)))))

/-- info: ((a → b) → ((b → c) → (a → c))) -/
#guard_msgs in
#eval chain.show

def one_by_one : Term :=
  .fn (implies (both a b) c) (.fn a (.fn b
    (.call (.var 2) (.pair (.var 1) (.var 0)))))

/-- info: (((a and b) → c) → (a → (b → c))) -/
#guard_msgs in
#eval one_by_one.show

/-! ## The other way round -/

theorem not_back (t : Term) :
    t.proves [] ≠ some (implies (implies a b) (implies b a)) :=
  no_proof _ (fun n => n == 1) rfl t

/-! ## True or not -/

abbrev no (a : Claim) := implies a never
abbrev middle := either a (no a)

def not_refuted : Term :=
  .fn (no middle) (.call (.var 0) (.right a (.fn a
    (.call (.var 1) (.left (.var 0) (no a))))))

example : not_refuted.proves [] = some (no (no middle)) := rfl

/-! ## Three values -/

/-- 0 is false, 2 is true, and 1 is that we do not know. -/
def Claim.grade (row : Nat → Nat) : Claim → Nat
  | letter n => min 2 (row n)
  | never => 0
  | both a b => min (a.grade row) (b.grade row)
  | either a b => max (a.grade row) (b.grade row)
  | implies a b =>
    if a.grade row ≤ b.grade row then 2 else b.grade row

theorem grade_right (t : Term) (known : List Claim) (a : Claim)
    (yes : t.proves known = some a) (row : Nat → Nat) (low : Nat)
    (h : low ≤ 2) (all : ∀ k ∈ known, low ≤ k.grade row) :
    low ≤ a.grade row := by
  induction t generalizing known a low with
  | var n => exact all a (List.mem_of_getElem? yes)
  | fn c body ih =>
    simp only [Term.proves, Option.map_eq_some_iff] at yes
    obtain ⟨b, yes, rfl⟩ := yes
    have := ih _ _ yes (min low (c.grade row)) (by omega) (by
      intro k mem
      rcases List.mem_cons.mp mem with rfl | mem
      · omega
      · have := all k mem; omega)
    simp only [grade]
    split <;> omega
  | call f x hf hx =>
    simp only [Term.proves] at yes
    split at yes
    · rename_i c b d ef ex
      have hf := hf _ _ ef low h all
      have hx := hx _ _ ex low h all
      split at yes <;> simp_all only [grade, Option.some.injEq, reduceCtorEq]
      split at hf <;> omega
    · simp at yes
  | pair s t hs ht =>
    simp only [Term.proves] at yes
    split at yes
    · rename_i c d es et
      have := hs _ _ es low h all
      have := ht _ _ et low h all
      simp only [Option.some.injEq] at yes
      simp only [← yes, grade]
      omega
    · simp at yes
  | first t ih | second t ih =>
    simp only [Term.proves] at yes
    split at yes
    · rename_i e
      have := ih _ _ e low h all
      simp only [Option.some.injEq] at yes
      simp only [grade, yes] at this
      omega
    · simp at yes
  | left t b ih | right b t ih =>
    simp only [Term.proves, Option.map_eq_some_iff] at yes
    obtain ⟨c, yes, rfl⟩ := yes
    have := ih _ _ yes low h all
    simp only [grade]
    omega
  | cases t l r ht hl hr =>
    simp only [Term.proves] at yes
    split at yes
    · rename_i c d e
      split at yes
      · rename_i same
        have either := ht _ _ e low h all
        simp only [grade] at either
        by_cases big : low ≤ c.grade row
        · exact hl _ _ yes low h (by simp_all)
        · exact hr _ _ (same ▸ yes) low h (by
            intro k mem
            rcases List.mem_cons.mp mem with rfl | mem
            · omega
            · exact all k mem)
      · simp at yes
    · simp at yes
  | absurd t c ih =>
    simp only [Term.proves] at yes
    split at yes
    · rename_i e
      have := ih _ _ e low h all
      simp only [grade] at this
      omega
    · simp at yes

theorem middle_unproved (t : Term) : t.proves [] ≠ some middle := by
  intro yes
  have := grade_right t [] middle yes (fun _ => 1) 2 (by simp) (by simp)
  simp [grade] at this

/-! ## Twice not -/

/--
info: not: accepted
not_not: accepted
at_once: rejected
  refl: these terms differ
      x0
      not (not x0)
-/
#guard_msgs in
#eval judged (include_str "programs/notnot.lcore")

end Book.Proofs
