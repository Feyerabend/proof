import Lcore.Proof.Consistency

/-!
# The integers of lcore compute what they should

The functions of `Lcore/Prove/library/int.prove` on integers, with those that they use, as terms.
`IsInt t z` says that `t` evaluates to the integer `z`, and `IsBool t v` that it evaluates to the truth
value `v`. For each function there is a theorem that says what it evaluates to.

An integer is `inl n` for `n` or `inr n` for `-(n + 1)`, as in Lean.
-/

namespace Proof.Lcore
open Tm

/-! ## Evaluation of functions and eliminators -/

theorem Red.fn (h : Red f g) : Red (app f a) (app g a) := by
  induction h with
  | refl => exact .refl
  | head s _ ih => exact .head (step_app s) ih

theorem red_lam (t a : Tm) (σ : Sub) : Red (app ((lam t).sub σ) a) (t.sub (cons a σ)) := by
  have : step (app ((lam t).sub σ) a) = some ((t.sub (up σ)).inst a) := rfl
  simpa using Red.one this

theorem red_lam2 (t a b : Tm) (σ : Sub) :
    Red (app (app ((lam (lam t)).sub σ) a) b) (t.sub (cons b (cons a σ))) :=
  (red_lam (lam t) a σ).fn.trans (red_lam t b _)

theorem red_lam3 (t a b c : Tm) (σ : Sub) :
    Red (app (app (app ((lam (lam (lam t))).sub σ) a) b) c) (t.sub (cons c (cons b (cons a σ)))) :=
  (red_lam2 (lam t) a b σ).fn.trans (red_lam t c _)

theorem red_zero (h : Red n zero) : Red (natrec P z s n) z := (h.arg rfl).trans (.one rfl)

theorem red_succ (h : Red n (succ m)) : Red (natrec P z s n) (app (app s m) (natrec P z s m)) :=
  (h.arg rfl).trans (.one rfl)

theorem Computes.red (r : Red a b) (h : Computes b n) : Computes a n := by
  cases h with
  | zero h => exact .zero (r.trans h)
  | succ h k => exact .succ (r.trans h) k

/-- `t` evaluates to `true` or to `false`. -/
def bit (v : Bool) : Tm := if v then tt else ff
def IsBool (t : Tm) (v : Bool) : Prop := Red t (bit v)

/-- `t` evaluates to an integer. -/
def IsInt (t : Tm) : Int → Prop
  | .ofNat n => ∃ a, Red t (inl a) ∧ Computes a n
  | .negSucc n => ∃ a, Red t (inr a) ∧ Computes a n

theorem IsInt.red (r : Red a b) : ∀ {z}, IsInt b z → IsInt a z
  | .ofNat _, ⟨c, h, k⟩ => ⟨c, r.trans h, k⟩
  | .negSucc _, ⟨c, h, k⟩ => ⟨c, r.trans h, k⟩

theorem IsBool.det (h : IsBool t v) (k : IsBool t w) : v = w := by
  cases v <;> cases w <;> first | rfl | (have := Red.det h k rfl rfl; simp [bit] at this)

/-! ## The functions -/

namespace Library

/-- The motive of a function to `A` -/
abbrev to (A : Tm) : Tm := lam A
abbrev int : Tm := sum nat nat

def add : Tm := lam (lam (natrec (to nat) (var 0) (lam (lam (succ (var 0)))) (var 1)))

def mul : Tm := lam (lam (natrec (to nat) zero (lam (lam (app (app add (var 2)) (var 0)))) (var 1)))

def leq : Tm := lam (lam (app (natrec (to (pi nat bool)) (lam tt)
  (lam (lam (lam (natrec (to bool) ff (lam (lam (app (var 3) (var 1)))) (var 0))))) (var 1)) (var 0)))

def same : Tm := lam (lam (app (natrec (to (pi nat bool))
  (lam (natrec (to bool) tt (lam (lam ff)) (var 0)))
  (lam (lam (lam (natrec (to bool) ff (lam (lam (app (var 3) (var 1)))) (var 0))))) (var 1)) (var 0)))

def pos : Tm := lam (case (to nat) (lam (var 0)) (lam zero) (var 0))
def neg : Tm := lam (case (to nat) (lam zero) (lam (succ (var 0))) (var 0))

def diff : Tm := lam (lam (app (natrec (to (pi nat int))
  (lam (natrec (to int) (inl zero) (lam (lam (inr (var 1)))) (var 0)))
  (lam (lam (lam (natrec (to int) (inl (succ (var 2))) (lam (lam (app (var 3) (var 1)))) (var 0)))))
  (var 1)) (var 0)))

abbrev two (f a b : Tm) : Tm := app (app f a) b

def intAdd : Tm := lam (lam (two diff (two add (app pos (var 1)) (app pos (var 0)))
  (two add (app neg (var 1)) (app neg (var 0)))))
def intSub : Tm := lam (lam (two diff (two add (app pos (var 1)) (app neg (var 0)))
  (two add (app neg (var 1)) (app pos (var 0)))))
def intMul : Tm := lam (lam (two diff
  (two add (two mul (app pos (var 1)) (app pos (var 0))) (two mul (app neg (var 1)) (app neg (var 0))))
  (two add (two mul (app pos (var 1)) (app neg (var 0))) (two mul (app neg (var 1)) (app pos (var 0))))))

/-- Division, rounding down. `x / 0 = 0`. The recursion is on the dividend, and `k` counts down from
`n - 1` to the next time that the quotient grows. -/
def quot : Tm := lam (lam (natrec (to nat) zero (lam (lam
  (app (natrec (to (pi nat nat)) (lam zero)
    (lam (lam (lam (natrec (to nat) (succ (app (var 1) (var 4))) (lam (lam (app (var 3) (var 1)))) (var 0)))))
    (var 3)) (var 1)))) (var 0)))

/-- Division, rounding towards zero. At most one of the four quotients is not 0. -/
def intDiv : Tm := lam (lam (two diff
  (two add (two quot (app pos (var 1)) (app pos (var 0))) (two quot (app neg (var 1)) (app neg (var 0))))
  (two add (two quot (app pos (var 1)) (app neg (var 0))) (two quot (app neg (var 1)) (app pos (var 0))))))

def intLeq : Tm := lam (lam (two leq (two add (app pos (var 1)) (app neg (var 0)))
  (two add (app pos (var 0)) (app neg (var 1)))))
def intSame : Tm := lam (lam (two same (two add (app pos (var 1)) (app neg (var 0)))
  (two add (app pos (var 0)) (app neg (var 1)))))

def not : Tm := lam (boolrec (to bool) ff tt (var 0))
def and : Tm := lam (lam (boolrec (to bool) (var 0) ff (var 1)))
def or : Tm := lam (lam (boolrec (to bool) tt (var 0) (var 1)))

/-! ## Numbers -/

theorem add_ok (ha : Computes a m) (hb : Computes b n) :
    Computes (two (add.sub σ) a b) (m + n) := by
  refine .red (red_lam2 ..) ?_
  simp only [sub, cons_0, cons_1]
  induction ha with
  | zero h => rw [Nat.zero_add]; exact .red (red_zero h) hb
  | succ h _ ih =>
    rw [Nat.add_right_comm]
    exact .succ ((red_succ h).trans (red_lam2 (succ (var 0)) _ _ _)) ih

theorem mul_ok (ha : Computes a m) (hb : Computes b n) :
    Computes (two (mul.sub σ) a b) (m * n) := by
  refine .red (red_lam2 ..) ?_
  simp only [sub, cons_1]
  induction ha with
  | zero h => rw [Nat.zero_mul]; exact .red (red_zero h) (.zero .refl)
  | succ h _ ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact .red ((red_succ h).trans (red_lam2 (two add (var 2) (var 0)) _ _ _)) (add_ok hb ih)

theorem quot_ok (ha : Computes a m) (hb : Computes b n) :
    Computes (two (quot.sub σ) a b) (m / n) := by
  suffices ∀ τ : Sub, ∀ {n}, Computes (τ 1) n → ∀ {k j}, Computes k j → j ≤ n →
      Computes (app (natrec (to (pi nat nat)) ((lam zero).sub τ)
        ((lam (lam (lam (natrec (to nat) (succ (app (var 1) (var 4)))
          (lam (lam (app (var 3) (var 1)))) (var 0))))).sub τ) a) k) ((m + (n - j)) / (n + 1)) by
    refine .red (red_lam2 ..) ?_
    cases hb with
    | zero h => rw [Nat.div_zero]; exact .zero (red_zero h)
    | @succ _ p n h hp =>
      refine .red ((red_succ h).trans (red_lam2 ..)) ?_
      have := this (cons (natrec (to nat) zero ((lam (lam
        (app (natrec (to (pi nat nat)) (lam zero) (lam (lam (lam (natrec (to nat)
          (succ (app (var 1) (var 4))) (lam (lam (app (var 3) (var 1)))) (var 0)))))
          (var 3)) (var 1)))).sub (cons b (cons a σ))) p) (cons p (cons b (cons a σ)))) hp hp (Nat.le_refl n)
      rw [Nat.sub_self, Nat.add_zero] at this
      exact this
  intro τ n hn
  induction ha with
  | zero h =>
    intro k j _ _
    rw [Nat.div_eq_of_lt (by omega)]
    exact .zero ((red_zero h).fn.trans (red_lam zero _ _))
  | @succ _ _ m h _ ih =>
    intro k j hk le
    refine .red ((red_succ h).fn.trans (red_lam3 ..)) ?_
    cases hk with
    | zero k =>
      have e : (m + 1 + (n - 0)) / (n + 1) = (m + (n - n)) / (n + 1) + 1 := by
        rw [← Nat.add_div_right _ (Nat.succ_pos n)]; congr 1; omega
      rw [e]
      exact .succ (red_zero k) (ih hn (Nat.le_refl n))
    | @succ _ _ j k hk =>
      have e : m + 1 + (n - (j + 1)) = m + (n - j) := by omega
      rw [e]
      exact .red ((red_succ k).trans (red_lam2 (app (var 3) (var 1)) _ _ _)) (ih hk (by omega))

theorem leq_ok (ha : Computes a m) : ∀ {b n}, Computes b n →
    IsBool (two (leq.sub σ) a b) (decide (m ≤ n)) := by
  suffices ∀ τ : Sub, ∀ {b n}, Computes b n → IsBool (app (natrec (to (pi nat bool)) (lam tt)
      ((lam (lam (lam (natrec (to bool) ff (lam (lam (app (var 3) (var 1)))) (var 0))))).sub τ) a) b)
      (decide (m ≤ n)) from fun {_ _} hb => (red_lam2 ..).trans (this _ hb)
  intro τ
  induction ha with
  | zero h => intro b n _; exact ((red_zero h).fn).trans (.one rfl)
  | succ h _ ih =>
    intro b n hb
    refine ((red_succ h).fn.trans (red_lam3 ..)).trans ?_
    cases hb with
    | zero k => exact red_zero k
    | succ k hb =>
      refine ((red_succ k).trans (red_lam2 (app (var 3) (var 1)) _ _ _)).trans ?_
      rw [show ∀ i j : Nat, decide (i + 1 ≤ j + 1) = decide (i ≤ j) by simp]
      exact ih hb

theorem same_ok (ha : Computes a m) : ∀ {b n}, Computes b n →
    IsBool (two (same.sub σ) a b) (decide (m = n)) := by
  suffices ∀ τ : Sub, ∀ {b n}, Computes b n → IsBool (app (natrec (to (pi nat bool))
      ((lam (natrec (to bool) tt (lam (lam ff)) (var 0))).sub τ)
      ((lam (lam (lam (natrec (to bool) ff (lam (lam (app (var 3) (var 1)))) (var 0))))).sub τ) a) b)
      (decide (m = n)) from fun {_ _} hb => (red_lam2 ..).trans (this _ hb)
  intro τ
  induction ha with
  | zero h =>
    intro b n hb
    refine ((red_zero h).fn.trans (red_lam ..)).trans ?_
    cases hb with
    | zero k => exact red_zero k
    | succ k _ => exact (red_succ k).trans (red_lam2 ff _ _ _)
  | succ h _ ih =>
    intro b n hb
    refine ((red_succ h).fn.trans (red_lam3 ..)).trans ?_
    cases hb with
    | zero k => exact red_zero k
    | succ k hb =>
      refine ((red_succ k).trans (red_lam2 (app (var 3) (var 1)) _ _ _)).trans ?_
      rw [show ∀ i j : Nat, decide (i + 1 = j + 1) = decide (i = j) by simp]
      exact ih hb

/-! ## Integers -/

theorem pos_ok : ∀ {z}, IsInt x z → Computes (app (pos.sub σ) x) z.toNat
  | .ofNat _, ⟨a, h, k⟩ =>
    .red ((red_lam ..).trans ((h.arg rfl).trans ((Red.one rfl).trans (red_lam (var 0) a _)))) k
  | .negSucc _, ⟨a, h, _⟩ =>
    .zero ((red_lam ..).trans ((h.arg rfl).trans ((Red.one rfl).trans (red_lam zero a _))))

theorem neg_ok : ∀ {z}, IsInt x z → Computes (app (neg.sub σ) x) (-z).toNat
  | .ofNat n, ⟨a, h, _⟩ => by
    have : (-Int.ofNat n).toNat = 0 := by simp
    rw [this]
    exact .zero ((red_lam ..).trans ((h.arg rfl).trans ((Red.one rfl).trans (red_lam zero a _))))
  | .negSucc _, ⟨a, h, k⟩ =>
    .succ ((red_lam ..).trans ((h.arg rfl).trans ((Red.one rfl).trans (red_lam (succ (var 0)) a _)))) k

theorem diff_ok (ha : Computes a m) : ∀ {b n}, Computes b n →
    IsInt (two (diff.sub σ) a b) (m - n) := by
  suffices ∀ τ : Sub, ∀ {b n}, Computes b n → IsInt (app (natrec (to (pi nat int))
      ((lam (natrec (to int) (inl zero) (lam (lam (inr (var 1)))) (var 0))).sub τ)
      ((lam (lam (lam (natrec (to int) (inl (succ (var 2))) (lam (lam (app (var 3) (var 1))))
        (var 0))))).sub τ) a) b) (m - n) from fun {_ _} hb => .red (red_lam2 ..) (this _ hb)
  intro τ
  induction ha with
  | zero h =>
    intro b n hb
    refine .red ((red_zero h).fn.trans (red_lam ..)) ?_
    cases hb with
    | zero k => exact ⟨_, red_zero k, .zero .refl⟩
    | @succ _ _ n k hb =>
      have : ((0 : Nat) : Int) - (n + 1 : Nat) = .negSucc n := by omega
      rw [this]
      exact ⟨_, (red_succ k).trans (red_lam2 (inr (var 1)) _ _ _), hb⟩
  | @succ _ _ m h ha ih =>
    intro b n hb
    refine .red ((red_succ h).fn.trans (red_lam3 ..)) ?_
    cases hb with
    | zero k => exact ⟨_, red_zero k, .succ .refl ha⟩
    | @succ _ _ n k hb =>
      have : ((m + 1 : Nat) : Int) - (n + 1 : Nat) = m - n := by omega
      rw [this]
      exact .red ((red_succ k).trans (red_lam2 (app (var 3) (var 1)) _ _ _)) (ih hb)

theorem intAdd_ok (hx : IsInt x a) (hy : IsInt y b) : IsInt (two (intAdd.sub σ) x y) (a + b) := by
  have e : a + b = ((a.toNat + b.toNat : Nat) : Int) - ((-a).toNat + (-b).toNat : Nat) := by omega
  rw [e]
  exact .red (red_lam2 ..) (diff_ok (add_ok (pos_ok hx) (pos_ok hy)) (add_ok (neg_ok hx) (neg_ok hy)))

theorem intSub_ok (hx : IsInt x a) (hy : IsInt y b) : IsInt (two (intSub.sub σ) x y) (a - b) := by
  have e : a - b = ((a.toNat + (-b).toNat : Nat) : Int) - ((-a).toNat + b.toNat : Nat) := by omega
  rw [e]
  exact .red (red_lam2 ..) (diff_ok (add_ok (pos_ok hx) (neg_ok hy)) (add_ok (neg_ok hx) (pos_ok hy)))

theorem intMul_ok (hx : IsInt x a) (hy : IsInt y b) : IsInt (two (intMul.sub σ) x y) (a * b) := by
  have e : a * b = ((a.toNat * b.toNat + (-a).toNat * (-b).toNat : Nat) : Int) -
      (a.toNat * (-b).toNat + (-a).toNat * b.toNat : Nat) := by
    have ha : a = (a.toNat : Int) - (-a).toNat := by omega
    have hb : b = (b.toNat : Int) - (-b).toNat := by omega
    generalize a.toNat = p at *
    generalize (-a).toNat = q at *
    generalize b.toNat = r at *
    generalize (-b).toNat = s at *
    subst ha hb
    push_cast
    grind
  rw [e]
  exact .red (red_lam2 ..) (diff_ok
    (add_ok (mul_ok (pos_ok hx) (pos_ok hy))
      (mul_ok (neg_ok hx) (neg_ok hy)))
    (add_ok (mul_ok (pos_ok hx) (neg_ok hy))
      (mul_ok (neg_ok hx) (pos_ok hy))))

theorem intDiv_ok (hx : IsInt x a) (hy : IsInt y b) :
    IsInt (two (intDiv.sub σ) x y) (a.tdiv b) := by
  have e : a.tdiv b = ((a.toNat / b.toNat + (-a).toNat / (-b).toNat : Nat) : Int) -
      (a.toNat / (-b).toNat + (-a).toNat / b.toNat : Nat) := by
    obtain ⟨m, rfl | rfl⟩ := a.eq_nat_or_neg <;> obtain ⟨n, rfl | rfl⟩ := b.eq_nat_or_neg <;>
      simp [Int.neg_tdiv, Int.tdiv_neg]
  rw [e]
  exact .red (red_lam2 ..) (diff_ok
    (add_ok (quot_ok (pos_ok hx) (pos_ok hy)) (quot_ok (neg_ok hx) (neg_ok hy)))
    (add_ok (quot_ok (pos_ok hx) (neg_ok hy)) (quot_ok (neg_ok hx) (pos_ok hy))))

theorem intLeq_ok (hx : IsInt x a) (hy : IsInt y b) :
    IsBool (two (intLeq.sub σ) x y) (decide (a ≤ b)) := by
  have e : decide (a ≤ b) = decide (a.toNat + (-b).toNat ≤ b.toNat + (-a).toNat) :=
    decide_eq_decide.2 (by omega)
  rw [e]
  exact (red_lam2 ..).trans (leq_ok (add_ok (pos_ok hx) (neg_ok hy)) (add_ok (pos_ok hy) (neg_ok hx)))

theorem intSame_ok (hx : IsInt x a) (hy : IsInt y b) :
    IsBool (two (intSame.sub σ) x y) (decide (a = b)) := by
  have e : decide (a = b) = decide (a.toNat + (-b).toNat = b.toNat + (-a).toNat) :=
    decide_eq_decide.2 (by omega)
  rw [e]
  exact (red_lam2 ..).trans (same_ok (add_ok (pos_ok hx) (neg_ok hy)) (add_ok (pos_ok hy) (neg_ok hx)))

/-! ## Truth values -/

theorem red_if (h : IsBool c v) : Red (boolrec P t f c) (if v then t else f) := by
  cases v <;> exact (h.arg rfl).trans (.one rfl)

theorem not_ok (h : IsBool c v) : IsBool (app (not.sub σ) c) !v := by
  have := (red_lam (boolrec (to bool) ff tt (var 0)) c σ).trans (red_if h)
  cases v <;> exact this

theorem and_ok (h : IsBool c v) (k : IsBool d w) : IsBool (two (and.sub σ) c d) (v && w) := by
  have := (red_lam2 (boolrec (to bool) (var 0) ff (var 1)) c d σ).trans (red_if h)
  cases v
  · exact this
  · exact this.trans k

theorem or_ok (h : IsBool c v) (k : IsBool d w) : IsBool (two (or.sub σ) c d) (v || w) := by
  have := (red_lam2 (boolrec (to bool) tt (var 0) (var 1)) c d σ).trans (red_if h)
  cases v
  · exact this.trans k
  · exact this

end Library
end Proof.Lcore
