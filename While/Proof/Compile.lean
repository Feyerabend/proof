import While.Proof.Checker
import While.Proof.Stack

/-!
# While on the stack machine

`Com.compile` turns a While program into code for the machine in `Stack.lean`. The code does what the
program does:

* `compile_iff`: the program ends in a store exactly when the machine does.
* `compile_answer`: the machine has no other answers, and leaves nothing on the stack.
* `compile_progress`: the machine is never stuck, also when the program runs for ever.
* `compiled_sound`, `compiled_total`: so a promise that is shown for the program holds for the code.

Everything comes from `follow`. It says that for any `n`, either the program and its code both come to
the end, with the same store, or both can take `n` steps. `Simulation` in `Common/Language.lean` does not
fit here. It wants every step of the program to be a step of the machine, but a program also takes
steps that have no code, such as from `skip; c` to `c`.
-/

namespace Proof.While

open Stack (Instr Op bit)

/-! ## The compiler -/

/-- Code that puts the value on the stack. -/
def Exp.code : Exp Name → List Instr
  | lit n   => [.push n]
  | var x   => [.load x]
  | add a b => a.code ++ b.code ++ [.op .add]
  | sub a b => a.code ++ b.code ++ [.op .sub]
  | mul a b => a.code ++ b.code ++ [.op .mul]

/-- Code that puts 1 or 0 on the stack. `not p` is `1 - p`, `and` is a product, and `p or q` is
`1 - (1 - p) * (1 - q)`. -/
def Cond.code : Cond Name → List Instr
  | tt      => [.push 1]
  | le a b  => a.code ++ b.code ++ [.op .le]
  | eq a b  => a.code ++ b.code ++ [.op .eq]
  | not p   => .push 1 :: (p.code ++ [.op .sub])
  | and p q => p.code ++ q.code ++ [.op .mul]
  | or p q  => .push 1 :: .push 1 :: (p.code ++ .op .sub :: .push 1 ::
      (q.code ++ [.op .sub, .op .mul, .op .sub]))

/-- Code that is to stand at position `i`. -/
def Com.code (i : Nat) : Com → List Instr
  | skip         => []
  | assign x a   => a.code ++ [.store x]
  | seq c d      => c.code i ++ d.code (i + (c.code i).length)
  | ite b c d    =>
    let yes := i + b.code.length + 1
    let no  := yes + (c.code yes).length + 1
    b.code ++ .jumpz no ::
      (c.code yes ++ .jump (no + (d.code no).length) :: d.code no)
  | loop b _ _ c =>
    let yes := i + b.code.length + 1
    b.code ++ .jumpz (yes + (c.code yes).length + 1) ::
      (c.code yes ++ [.jump i])

def Com.compile (c : Com) : List Instr := c.code 0

/-! ## Code inside code -/

/-- `is` stands at position `i` in `code`. -/
def Has (code : List Instr) (i : Nat) (is : List Instr) : Prop :=
  ∀ k x, is[k]? = some x → code[i + k]? = some x

variable {code is js : List Instr} {i : Nat}

theorem Has.head (h : Has code i (x :: is)) : code[i]? = some x := h 0 x rfl

theorem Has.tail (h : Has code i (x :: is)) : Has code (i + 1) is := fun k y hy => by
  have := h (k + 1) y (by simpa using hy)
  rwa [← Nat.add_assoc, Nat.add_right_comm] at this

theorem Has.left (h : Has code i (is ++ js)) : Has code i is := fun k y hy => by
  have ⟨hk, _⟩ := List.getElem?_eq_some_iff.1 hy
  exact h k y (by rwa [List.getElem?_append_left hk])

theorem Has.right (h : Has code i (is ++ js)) : Has code (i + is.length) js := fun k y hy => by
  have := h (is.length + k) y (by rwa [List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left])
  rwa [← Nat.add_assoc] at this

/-! ## Expressions and conditions -/

section
variable {s : List Int} {σ : Store}

theorem reach_at {m : Stack.State code} {j k : Nat} (e : j = k) (r : Reach m ⟨j, s, σ⟩) :
    Reach m ⟨k, s, σ⟩ := e ▸ r

theorem reach_op {o : Op} {a b : Int} (h : code[i]? = some (.op o)) :
    Reach (⟨i, b :: a :: s, σ⟩ : Stack.State code) ⟨i + 1, o.eval a b :: s, σ⟩ :=
  .step (Stack.Step.op h) .refl

theorem reach_push {n : Int} (h : code[i]? = some (.push n)) :
    Reach (⟨i, s, σ⟩ : Stack.State code) ⟨i + 1, n :: s, σ⟩ :=
  .step (Stack.Step.push h) .refl

theorem Exp.reach (a : Exp Name) (h : Has code i a.code) :
    Reach (⟨i, s, σ⟩ : Stack.State code)
      ⟨i + a.code.length, a.eval σ :: s, σ⟩ := by
  induction a generalizing i s with
  | lit n => exact reach_push h.head
  | var x => exact .step (Stack.Step.load h.head) .refl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    have r := ((iha (s := s) h.left.left).trans (ihb h.left.right)).trans
      (reach_op (by simpa [Nat.add_assoc] using h.right.head))
    simpa [Exp.code, eval, Op.eval, Nat.add_assoc] using r

theorem Cond.reach (p : Cond Name) (h : Has code i p.code) :
    Reach (⟨i, s, σ⟩ : Stack.State code) ⟨i + p.code.length, bit (p.eval σ) :: s, σ⟩ := by
  induction p generalizing i s with
  | tt => exact reach_push h.head
  | le a b | eq a b =>
    have r := ((a.reach (s := s) (σ := σ) h.left.left).trans (b.reach h.left.right)).trans
      (reach_op (by simpa [Nat.add_assoc] using h.right.head))
    simpa [Cond.code, eval, Op.eval, Nat.add_assoc] using r
  | not p ih =>
    have r := ((reach_push (s := s) (σ := σ) h.head).trans (ih h.tail.left)).trans (reach_op h.tail.right.head)
    have e : Op.sub.eval 1 (bit (p.eval σ)) = bit (!p.eval σ) := by cases p.eval σ <;> rfl
    rw [e] at r
    simpa [Cond.code, eval, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using r
  | and p q ihp ihq =>
    have r := ((ihp (s := s) h.left.left).trans (ihq h.left.right)).trans
      (reach_op (by simpa [Nat.add_assoc] using h.right.head))
    have e : Op.mul.eval (bit (p.eval σ)) (bit (q.eval σ)) = bit (p.eval σ && q.eval σ) := by
      cases p.eval σ <;> cases q.eval σ <;> rfl
    rw [e] at r
    simpa [Cond.code, eval, Nat.add_assoc] using r
  | or p q ihp ihq =>
    have h₁ := h.tail.tail
    have h₂ := h₁.right
    have h₃ := h₂.tail.tail.right
    have r := (((((((reach_push (s := s) (σ := σ) h.head).trans (reach_push h.tail.head)).trans
      (ihp h₁.left)).trans (reach_op h₂.head)).trans (reach_push h₂.tail.head)).trans
      (ihq h₂.tail.tail.left)).trans (reach_op h₃.head)).trans
      ((reach_op h₃.tail.head).trans (reach_op h₃.tail.tail.head))
    have e : Op.sub.eval 1 (Op.mul.eval (Op.sub.eval 1 (bit (p.eval σ)))
        (Op.sub.eval 1 (bit (q.eval σ)))) = bit (p.eval σ || q.eval σ) := by
      cases p.eval σ <;> cases q.eval σ <;> rfl
    rw [e] at r
    exact reach_at (by simp [Cond.code]; omega) r

end

/-! ## Taking many steps -/

/-- `s` can take at least `n` steps. -/
def Long {S : Type u} [Language S] (n : Nat) (s : S) : Prop :=
  ∃ k s', n ≤ k ∧ Steps k s s'

namespace Long
variable {S : Type u} [Language S] {a b v : S} {n k : Nat}

theorem zero : Long 0 a := ⟨0, a, Nat.le_refl _, .refl⟩

theorem step (s : Language.Step a b) : Long n b → Long (n + 1) a
  | ⟨k, c, hk, h⟩ => ⟨k + 1, c, Nat.succ_le_succ hk, .cons s h⟩

theorem less : Long (n + 1) a → Long n a
  | ⟨k, c, hk, h⟩ => ⟨k, c, Nat.le_of_succ_le hk, h⟩

theorem after (r : Reach a b) (l : Long n b) : Long n a := by
  obtain ⟨_, h⟩ := r
  induction h with
  | refl => exact l
  | cons s _ ih => exact (step s (ih l)).less

theorem map {T : Type v} [Language T] {C : S → T}
    (hC : ∀ {a b}, Language.Step a b → Language.Step (C a) (C b)) : Long n a → Long n (C a) := by
  rintro ⟨k, c, hk, h⟩
  refine ⟨k, C c, hk, ?_⟩
  clear hk
  induction h with
  | refl => exact .refl
  | cons s _ ih => exact .cons (hC s) ih

/-- What is done after `k` steps cannot take more. -/
theorem bound (h : Steps k a v) (hv : Language.Final v) : ¬ Long (k + 1) a := by
  rintro ⟨j, c, hj, h'⟩
  induction h generalizing j with
  | refl =>
    cases h' with
    | refl => omega
    | cons s _ => exact Language.final_stops hv s
  | cons s _ ih =>
    cases h' with
    | refl => omega
    | cons s' h' => cases Language.det s s'; exact ih hv _ (by omega) h'

/-- After `k` of more than `k` steps there is a next one. -/
theorem goes (h : Steps k a b) (l : Long (k + 1) a) : ∃ c, Language.Step b c := by
  obtain ⟨j, c, hj, h'⟩ := l
  induction h generalizing j with
  | refl =>
    cases h' with
    | refl => omega
    | cons s _ => exact ⟨_, s⟩
  | cons s _ ih =>
    cases h' with
    | refl => omega
    | cons s' h' => cases Language.det s s'; exact ih _ (by omega) h'

end Long

/-- On the way to an answer nothing is stuck. -/
theorem Ev.goes {S : Type u} [Language S] {a b v : S} (h : Reach a b) (e : Ev a v) :
    Language.Final b ∨ ∃ c, Language.Step b c := by
  obtain ⟨_, h⟩ := h
  induction h with
  | refl =>
    obtain ⟨hv, _, h⟩ := e
    cases h with
    | refl => exact .inl hv
    | cons s _ => exact .inr ⟨_, s⟩
  | cons s _ ih => exact ih (e.after s)

/-! ## The program and its code -/

theorem follow (n : Nat) (c : Com) {i : Nat} {s : List Int} {σ : Store}
    (h : Has code i (c.code i)) :
    (∃ σ', Reach (c, σ) (Com.skip, σ') ∧
      Reach (⟨i, s, σ⟩ : Stack.State code)
        ⟨i + (c.code i).length, s, σ'⟩) ∨
    (Long n (c, σ) ∧ Long n (⟨i, s, σ⟩ : Stack.State code)) := by
  induction n generalizing c i s σ with
  | zero => exact .inr ⟨.zero, .zero⟩
  | succ n ihn =>
  induction c generalizing i s σ with
  | skip => exact .inl ⟨σ, .refl, .refl⟩
  | assign x a =>
    refine .inl ⟨_, .step Step.assign .refl, ?_⟩
    have r := (a.reach (s := s) (σ := σ) h.left).trans (.step (Stack.Step.store h.right.head) .refl)
    exact reach_at (by simp [Com.code, Nat.add_assoc]) r
  | seq c d ihc ihd =>
    have hs {t t' : State} : Language.Step t t' → Step (Com.seq t.1 d, t.2) (Com.seq t'.1 d, t'.2) := .seq
    rcases ihc (s := s) (σ := σ) h.left with ⟨σ₁, r, m⟩ | ⟨l, l'⟩
    · have r := (Reach.seq r d).trans (.step Step.done .refl)
      rcases ihd (s := s) (σ := σ₁) h.right with ⟨σ₂, r', m'⟩ | ⟨l, l'⟩
      · exact .inl ⟨σ₂, r.trans r', by simpa [Com.code, Nat.add_assoc] using m.trans m'⟩
      · exact .inr ⟨l.after r, l'.after m⟩
    · exact .inr ⟨l.map (C := fun t : State => (Com.seq t.1 d, t.2)) hs, l'⟩
  | ite b c d ihc ihd =>
    have t := b.reach (s := s) (σ := σ) h.left
    have h := h.right
    cases hb : b.eval σ <;> rw [hb] at t
    · have m := t.trans (.step (Stack.Step.zero h.head) .refl)
      have hd := h.tail.right.tail
      rcases ihd (s := s) (σ := σ) hd with ⟨σ', r, m'⟩ | ⟨l, l'⟩
      · exact .inl ⟨σ', .step (Step.no hb) r, by
          simpa [Com.code, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m.trans m'⟩
      · exact .inr ⟨(l.step (Step.no hb)).less, l'.after m⟩
    · have m := t.trans (.step (Stack.Step.other h.head (by decide)) .refl)
      rcases ihc (s := s) (σ := σ) h.tail.left with ⟨σ', r, m'⟩ | ⟨l, l'⟩
      · have m := (m.trans m').trans (.step (Stack.Step.jump h.tail.right.head) .refl)
        exact .inl ⟨σ', .step (Step.yes hb) r, by
          simpa [Com.code, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m⟩
      · exact .inr ⟨(l.step (Step.yes hb)).less, l'.after m⟩
  | loop b inv dec c =>
    have t := b.reach (s := s) (σ := σ) h.left
    have h' := h.right
    cases hb : b.eval σ <;> rw [hb] at t
    · have m := t.trans (.step (Stack.Step.zero h'.head) .refl)
      exact .inl ⟨σ, .step (Step.leave hb) .refl, by
        simpa [Com.code, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m⟩
    · have go := Stack.Step.other (s := s) (σ := σ) h'.head (n := bit true) (by decide)
      have hs {t t' : State} : Language.Step t t' →
          Step (Com.seq t.1 (.loop b inv dec c), t.2) (Com.seq t'.1 (.loop b inv dec c), t'.2) := .seq
      rcases ihn c (s := s) (σ := σ) h'.tail.left with ⟨σ₁, r, m⟩ | ⟨l, l'⟩
      · have r := (Reach.seq r (.loop b inv dec c)).trans (.step Step.done .refl)
        have m := m.trans (.step (Stack.Step.jump h'.tail.right.head) .refl)
        rcases ihn (.loop b inv dec c) (s := s) (σ := σ₁) h with ⟨σ₂, r', m'⟩ | ⟨l, l'⟩
        · exact .inl ⟨σ₂, .step (Step.again hb) (r.trans r'), (t.trans (.step go m)).trans m'⟩
        · exact .inr ⟨(l.after r).step (Step.again hb), ((l'.after m).step go).after t⟩
      · exact .inr ⟨(l.map (C := fun t : State => (Com.seq t.1 (.loop b inv dec c), t.2)) hs).step
          (Step.again hb), (l'.step go).after t⟩

/-! ## Whole programs -/

/-- The machine before the first instruction. -/
def Com.start (c : Com) (σ : Store) : Stack.State c.compile := ⟨0, [], σ⟩

/-- The machine after the last instruction, with nothing on the stack. -/
def Com.stop (c : Com) (σ : Store) : Stack.State c.compile := ⟨c.compile.length, [], σ⟩

variable {c : Com} {σ σ' : Store}

theorem Com.follow (c : Com) (σ : Store) (n : Nat) :
    (∃ σ', Ev (c, σ) (Com.skip, σ') ∧ Ev (c.start σ) (c.stop σ')) ∨
    (Long n (c, σ) ∧ Long n (c.start σ)) := by
  rcases While.follow (code := c.compile) n c (i := 0) (s := []) (σ := σ)
    (fun k x hx => by simpa [Com.compile] using hx) with ⟨σ', r, m⟩ | l
  · exact .inl ⟨σ', ⟨rfl, r⟩, rfl, by simpa [Com.start, Com.stop, Com.compile] using m⟩
  · exact .inr l

/-- Whatever answer the machine gives, the program gives, and the stack is empty. -/
theorem compile_answer {m : Stack.State c.compile}
    (h : Ev (c.start σ) m) :
    ∃ σ', m = c.stop σ' ∧ Ev (c, σ) (Com.skip, σ') := by
  obtain ⟨hm, k, hk⟩ := h
  rcases c.follow σ (k + 1) with ⟨σ', e, e'⟩ | ⟨_, l⟩
  · exact ⟨σ', Ev.unique ⟨hm, k, hk⟩ e', e⟩
  · exact (Long.bound hk hm l).elim

/-- The program ends in `σ'` exactly when its code does. -/
theorem compile_iff :
    Ev (c, σ) (Com.skip, σ') ↔ Ev (c.start σ) (c.stop σ') := by
  constructor
  · intro h
    obtain ⟨hv, k, hk⟩ := h
    rcases c.follow σ (k + 1) with ⟨σ₁, e, e'⟩ | ⟨l, _⟩
    · cases Ev.unique ⟨hv, k, hk⟩ e; exact e'
    · exact (Long.bound hk hv l).elim
  · intro h
    obtain ⟨σ₁, hs, e⟩ := compile_answer h
    cases congrArg Stack.State.store hs; exact e

/-- The machine is never stuck. -/
theorem compile_progress {m : Stack.State c.compile}
    (h : Reach (c.start σ) m) :
    Language.Final m ∨ ∃ m', Language.Step m m' := by
  obtain ⟨k, hk⟩ := h
  rcases c.follow σ (k + 1) with ⟨_, _, e⟩ | ⟨_, l⟩
  · exact Ev.goes ⟨k, hk⟩ e
  · exact .inr (Long.goes hk l)

/-- If the program is checked, or the questions that are left have been answered with yes, then its
code ends as promised if it ends. -/
theorem compiled_sound {p : Spec} (h : ∀ q ∈ p.questions, q.Holds) (hp : p.pre.eval σ = true)
    {m : Stack.State p.body.compile} (e : Ev (p.body.start σ) m) :
    p.post.eval m.store = true := by
  obtain ⟨σ', rfl, e'⟩ := compile_answer e
  exact answered_sound h hp e'

/-- If every loop has a measure as well, the code does end. -/
theorem compiled_total {p : Spec} (h : ∀ q ∈ p.questions, q.Holds)
    (t : p.body.total = true) (hp : p.pre.eval σ = true) :
    ∃ σ', Ev (p.body.start σ) (p.body.stop σ') ∧ p.post.eval σ' = true := by
  obtain ⟨σ', e, q⟩ := answered_total h t hp
  exact ⟨σ', compile_iff.1 e, q⟩

end Proof.While
