import While.Proof.Checker
import Lcore.Proof.Checker
import Lcore.Proof.Int

/-!
# Questions in lcore

`Question.term` is a question about a While program as a type in lcore. If lcore accepts a proof of
that type, the question is true (`Question.accepted`). So if every question about a program has a
proof, the program keeps its promise (`proved_sound`, `proved_total`).

| While | lcore |
|---|---|
| a variable, at some point of the program | a parameter of type `Int` |
| `+ - *` | `int_add`, `int_sub`, `int_mul` |
| `<=`, `=` | `int_leq`, `int_same` |
| `not`, `and`, `or` | the functions with the same names |
| a condition that is known to be true or false | a parameter, which is a proof that it is `true` or `false` |
-/

namespace Proof.While
open Lcore Lcore.Tm Lcore.Library

/-! ## The type -/

def intTerm : Int → Tm
  | .ofNat n => .inl (num n)
  | .negSucc n => .inr (num n)

/-- `at_ v` is the index of the variable `v`. -/
def Exp.term (at_ : V → Nat) : Exp V → Tm
  | .lit n => intTerm n
  | .var v => .var (at_ v)
  | .add a b => two intAdd (a.term at_) (b.term at_)
  | .sub a b => two intSub (a.term at_) (b.term at_)
  | .mul a b => two intMul (a.term at_) (b.term at_)

def Cond.term (at_ : V → Nat) : Cond V → Tm
  | .tt => Tm.tt
  | .le a b => two intLeq (a.term at_) (b.term at_)
  | .eq a b => two intSame (a.term at_) (b.term at_)
  | .not p => .app Library.not (p.term at_)
  | .and p q => two Library.and (p.term at_) (q.term at_)
  | .or p q => two Library.or (p.term at_) (q.term at_)

def Exp.refs : Exp V → List V
  | .lit _ => []
  | .var r => [r]
  | .add a b | .sub a b | .mul a b => a.refs ++ b.refs

def Cond.refs : Cond V → List V
  | .tt => []
  | .le a b | .eq a b => a.refs ++ b.refs
  | .not p => p.refs
  | .and p q | .or p q => p.refs ++ q.refs

namespace Question

/-- `Id Bool p v` -/
def says (at_ : Ref → Nat) (p : Cond Ref × Bool) : Tm := .Id .bool (p.1.term at_) (bit p.2)

/-- What is known, as parameters, and then the goal. -/
def facts (goal : Cond Ref × Bool) (at_ : Ref → Nat) : List (Cond Ref × Bool) → Tm
  | [] => says at_ goal
  | p :: ps => .pi (says at_ p) (facts goal (fun r => at_ r + 1) ps)

/-- The variables as parameters, and then the rest. The last parameter is first in `bound`. -/
def params (q : Question) (bound : List Ref) : List Ref → Tm
  | [] => facts q.goal (bound.idxOf ·) q.known
  | r :: rs => .pi int (params q (r :: bound) rs)

/-- The question as a type in lcore, with the variables `rs` as parameters in that order. -/
def term (q : Question) (rs : List Ref) : Tm := q.params [] rs

/-- The variables in the question. -/
def refs (q : Question) : List Ref := q.known.flatMap (·.1.refs) ++ q.goal.1.refs

end Question

/-! ## What the terms evaluate to -/

theorem computes_num_sub (n : Nat) (σ : Sub) : Computes ((num n).sub σ) n := by
  rw [num, plus_sub]; exact computes_num n

theorem intTerm_ok (σ : Sub) : ∀ n, IsInt ((intTerm n).sub σ) n
  | .ofNat n | .negSucc n => ⟨_, .refl, computes_num_sub n σ⟩

/-- `σ` gives the variables `rs` the values that they have in `η`. -/
def Gives (σ : Sub) (at_ : V → Nat) (η : V → Int) (rs : List V) : Prop :=
  ∀ r ∈ rs, IsInt (σ (at_ r)) (η r)

theorem Gives.app (h : Gives σ at_ η (rs ++ ss)) : Gives σ at_ η rs ∧ Gives σ at_ η ss :=
  ⟨fun r m => h r (by simp [m]), fun r m => h r (by simp [m])⟩

theorem Exp.term_ok : ∀ e : Exp V, Gives σ at_ η e.refs → IsInt ((e.term at_).sub σ) (e.eval η)
  | .lit n, _ => intTerm_ok σ n
  | .var v, h => h v (by simp [refs])
  | .add a b, h => intAdd_ok (a.term_ok h.app.1) (b.term_ok h.app.2)
  | .sub a b, h => intSub_ok (a.term_ok h.app.1) (b.term_ok h.app.2)
  | .mul a b, h => intMul_ok (a.term_ok h.app.1) (b.term_ok h.app.2)

theorem Cond.term_ok : ∀ p : Cond V, Gives σ at_ η p.refs → IsBool ((p.term at_).sub σ) (p.eval η)
  | .tt, _ => .refl
  | .le a b, h => intLeq_ok (a.term_ok h.app.1) (b.term_ok h.app.2)
  | .eq a b, h => intSame_ok (a.term_ok h.app.1) (b.term_ok h.app.2)
  | .not p, h => not_ok (p.term_ok h)
  | .and p q, h => and_ok (p.term_ok h.app.1) (q.term_ok h.app.2)
  | .or p q, h => or_ok (p.term_ok h.app.1) (q.term_ok h.app.2)

/-! ## A proof answers the question -/

/-- The type `A` has an element in the model. -/
def Inhabited (A : Tm) : Prop := ∃ t, El A A t t

theorem bit_sub (v : Bool) : (bit v).sub σ = bit v := by cases v <;> rfl

theorem El.bit (h : IsBool a v) (k : IsBool b v) : El .bool .bool a b := by
  rw [El_base]
  cases v
  · exact .inr ⟨h, k⟩
  · exact .inl ⟨h, k⟩

theorem El.intTerm (z : Int) : El int int (intTerm z) (intTerm z) := by
  have N : ∀ n, El .nat .nat (num n) (num n) := fun n => by
    rw [El_base]; exact NatR.iff.2 ⟨n, computes_num n, computes_num n⟩
  cases z with
  | ofNat n => exact Lcore.El.inl (N n) (N 0).ty
  | negSucc n => exact Lcore.El.inr (N 0).ty (N n)

/-- A true equation between truth values has a proof. -/
theorem says_intro (h : IsBool a v) : El (.Id .bool a (bit v)) (.Id .bool a (bit v)) (.refl a) (.refl a) := by
  rw [El_id (El.bit h h) (El.bit (v := v) .refl .refl)]
  exact ⟨El.bit h .refl, ⟨_, .refl⟩, ⟨_, .refl⟩⟩

/-- An equation between truth values with a proof is true. -/
theorem says_elim (h : IsBool a w) (k : Inhabited (.Id .bool a (bit v))) : w = v := by
  obtain ⟨_, k⟩ := k
  have := k.id_inv.1
  rw [El_base] at this
  rcases this with ⟨h', k⟩ | ⟨h', k⟩
  · exact (h.det (w := true) h').trans (IsBool.det (v := true) k .refl)
  · exact (h.det (w := false) h').trans (IsBool.det (v := false) k .refl)

theorem Inhabited.app (h : Inhabited ((Tm.pi A B).sub σ)) (k : El (A.sub σ) (A.sub σ) a a) :
    Inhabited (B.sub (cons a σ)) := by
  obtain ⟨t, h⟩ := h
  have := Lcore.El.app h k
  exact ⟨_, by simpa using this⟩

theorem facts_ok (goal : Cond Ref × Bool) : ∀ (ps : List (Cond Ref × Bool)) (σ : Sub) (at_ : Ref → Nat),
    Gives σ at_ η (ps.flatMap (·.1.refs) ++ goal.1.refs) →
    Inhabited ((Question.facts goal at_ ps).sub σ) → (∀ p ∈ ps, p.1.eval η = p.2) →
    goal.1.eval η = goal.2
  | [], σ, at_, g, h, _ => by
    simp only [Question.facts, Question.says, Tm.sub, bit_sub] at h
    exact says_elim (goal.1.term_ok g.app.2) h
  | p :: ps, σ, at_, g, h, k => by
    rw [List.flatMap_cons, List.append_assoc] at g
    have t := p.1.term_ok g.app.1
    rw [k p (by simp)] at t
    refine facts_ok goal ps _ _ ?_ (h.app (a := .refl ((p.1.term at_).sub σ)) ?_)
      fun p m => k p (by simp [m])
    · exact g.app.2
    · simp only [Question.says, Tm.sub, bit_sub]
      exact says_intro t

theorem params_ok (q : Question) : ∀ (rs bound : List Ref) (σ : Sub),
    Gives σ (bound.idxOf ·) η bound → (∀ r ∈ q.refs, r ∈ bound ∨ r ∈ rs) →
    Inhabited ((q.params bound rs).sub σ) → (∀ p ∈ q.known, p.1.eval η = p.2) →
    q.goal.1.eval η = q.goal.2
  | [], bound, σ, g, m, h, k =>
    facts_ok q.goal q.known σ _ (fun r i => g r (by simpa using m r i)) h k
  | r :: rs, bound, σ, g, m, h, k => by
    refine params_ok q rs (r :: bound) (cons (intTerm (η r)) σ) ?_ ?_ (h.app ?_) k
    · intro s i
      by_cases e : r = s
      · subst e
        have := intTerm_ok var (η r)
        simpa using this
      · have i : s ∈ bound := by simpa [Ne.symm e] using i
        have := g s i
        simp only [List.idxOf_cons, beq_eq_false_iff_ne.2 e]
        exact this
    · intro s i
      rcases m s i with i | i
      · simp [i]
      · rcases List.mem_cons.1 i with i | i <;> simp [i]
    · exact El.intTerm _

/-- A question is true if its type has a proof. -/
theorem Question.sem {q : Question} (m : ∀ r ∈ q.refs, r ∈ rs) (h : Sem [] t t (q.term rs)) :
    q.Holds := fun η =>
  params_ok q rs [] var (fun _ i => nomatch i) (fun r i => .inr (m r i))
    ⟨_, by rw [sub_var]; exact h.closed⟩

/-- A question is true if lcore accepts a proof of its type. -/
theorem Question.accepted {q : Question} (m : ∀ r ∈ q.refs, r ∈ rs) (h : Accepts s t (q.term rs)) :
    q.Holds := sem m h.sound

/-- Every question about the program has a proof that lcore accepts. -/
def Spec.Proved (p : Spec) : Prop :=
  ∀ q ∈ p.questions, ∃ rs s t, (∀ r ∈ q.refs, r ∈ rs) ∧ Accepts s t (q.term rs)

theorem Spec.Proved.holds {p : Spec} (h : p.Proved) : ∀ q ∈ p.questions, q.Holds := fun q i =>
  let ⟨_, _, _, m, a⟩ := h q i
  Question.accepted m a

/-- If every question has a proof and the program halts, it ends as promised. -/
theorem proved_sound {p : Spec} (h : p.Proved) (hp : p.pre.eval σ = true)
    (e : Ev (p.body, σ) (c, σ')) : p.post.eval σ' = true :=
  answered_sound h.holds hp e

/-- If every loop has a measure as well, the program halts and ends as promised. -/
theorem proved_total {p : Spec} (h : p.Proved) (t : p.body.total = true) (hp : p.pre.eval σ = true) :
    ∃ σ', Ev (p.body, σ) (Com.skip, σ') ∧ p.post.eval σ' = true :=
  answered_total h.holds t hp

end Proof.While
