import Lambda.Proof.Compile
import Basal.Proof.Verifier

/-!
# What the verifier says about lambda/0, and what is true anyway

The verifier follows the code from the beginning, and refuses it when it comes to a `CALLI`: which
function is called is only known when the program runs. `accepted_iff` says exactly what that means for
lambda/0. A program that needs at most 256 values is accepted if and only if its main expression has no
application. Applications in the bodies of functions make no difference. Nothing calls those functions
then, and the verifier never gets to their code.

So the verifier is of no help with a program that uses its functions. But it does not have to be. It
makes sure of what the machine would otherwise check, and `Compile.lean` has shown that the code of a
program that makes sense never fails such a check: it stops only for a reason that the program has too, or
because the machine is full. Then the machine goes through the same states without the checks:

* `lambda_same`, `lambda_total`: every step is the same, and it is always known what the machine does.
* `lambda_forward`, `lambda_backward`: so the machine without checks does what the program does.

What the verifier shows about one code at a time, the proof of the compiler shows once, for all the code
that the compiler writes.
-/

namespace Proof.Lambda
open Std Grow
open Enkel (BinOp Rel Has Marks Row Mark Fine fine_zero fine_push good_load good_jz good_jmp good_halt none_fine ofCode_code)

/-! ## The machine without checks -/

section
variable {p : Exp} {room : Mem → Nat → Bool}

theorem _root_.Proof.Grow.Why.spent.late {w : Why} (h : w.spent) : w.early = false := by
  cases w <;> first | rfl | cases h

/-- The code of a program never fails a check that the verifier is there to make. -/
theorem lambda_safe (ok : p.Ok)
    {m : Grow.State p.compile room true}
    (r : Reach (Grow.start p.compile room true) m)
    (hm : m.status = .trapped w) : w.early = false := by
  obtain ⟨s, h, _, h1 | h1 | ⟨w', h1, h2⟩⟩ := compile_backward ok r
  · rw [hm] at h1; cases h1
  · rcases trap_why h (h1.symm.trans hm) with rfl | rfl | rfl <;> rfl
  · rw [hm] at h1; cases h1; exact Why.spent.late h2

/-- A step without the checks is a step with them. -/
theorem next_unchecked (ok : p.Ok) {m : Grow.State p.compile room true}
    (r : Reach (Grow.start p.compile room true) m) : Grow.next m.unchecked = (Grow.next m).map State.unchecked := by
  by_cases hm : m.status = .running
  · have ha : cycle p.compile room true m.mem = cycle p.compile room false m.mem := by
      rcases Agree.cycle m.mem with h | ⟨w, hw, h⟩
      · exact h
      · have hn : Grow.next m = some ⟨m.mem, .trapped w⟩ := by simp only [Grow.next, hm, h]
        have := lambda_safe ok (r.trans (.step hn .refl)) rfl
        rw [hw] at this; cases this
    unfold Grow.next State.unchecked
    dsimp only
    rw [← ha, hm]
    dsimp only
    split <;> rfl
  · unfold Grow.next State.unchecked
    dsimp only
    split
    · next h => exact absurd h hm
    · rfl

/-- After any number of steps, the machine has come to the same state without the checks as with them. -/
theorem lambda_same (ok : p.Ok) (k : Nat) :
    run k (Grow.start p.compile room false)
      = (run k (Grow.start p.compile room true)).unchecked := by
  suffices ∀ k (m : Grow.State p.compile room true), Reach (Grow.start p.compile room true) m →
      run k m.unchecked = (run k m).unchecked from this k _ .refl
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro m r
    unfold run
    rw [next_unchecked ok r]
    cases hn : Grow.next m with
    | none => rfl
    | some m' => exact ih m' (r.trans (.step hn .refl))

theorem lambda_checked (ok : p.Ok) {m : Grow.State p.compile room false}
    (r : Reach (Grow.start p.compile room false) m) :
    ∃ m', Reach (Grow.start p.compile room true) m' ∧ m = m'.unchecked := by
  obtain ⟨k, hk⟩ := r.run
  exact ⟨_, run_reach k _, hk ▸ lambda_same ok k⟩

/-- Without the checks, the machine never comes to a state where it is not known what it does. -/
theorem lambda_total (ok : p.Ok) {m : Grow.State p.compile room false}
    (r : Reach (Grow.start p.compile room false) m) (hm : m.status = .running) : (Grow.next m).isSome := by
  obtain ⟨m', r', rfl⟩ := lambda_checked ok r
  rw [next_unchecked ok r', Option.isSome_map]
  exact Grow.next_total r' hm

/-- What the program does, the machine without checks does too, unless it is full first. Then it has
printed the beginning of what the program prints. -/
theorem lambda_forward (ok : p.Ok) {s : State p} (r : Reach (start p) s) :
    ∃ m, Reach (Grow.start p.compile room false) m ∧ (Alike s m ∨ Full m ∧ m.mem.out <:+ s.conf.out) := by
  obtain ⟨m, h1, h2⟩ := compile_forward (room := room) ok r
  obtain ⟨k, hk⟩ := h1.run
  refine ⟨m.unchecked, ?_, h2⟩
  rw [← hk, ← lambda_same ok k]
  exact run_reach _ _

/-- What the machine without checks does, the program does too: it prints the same, and if the machine
stops, the program stops for the same reason, unless the machine is full. -/
theorem lambda_backward (ok : p.Ok)
    {m : Grow.State p.compile room false}
    (r : Reach (Grow.start p.compile room false) m) :
    ∃ s, Reach (start p) s ∧ m.mem.out = s.conf.out ∧
      (m.status = .running ∨ m.status = s.status ∨ Full m) := by
  obtain ⟨m, h, rfl⟩ := lambda_checked ok r
  exact compile_backward ok h

end

/-! ## What the verifier accepts -/

/-- Whether there is an application in the expression, outside the bodies of its functions. -/
def Exp.calls : Exp → Bool
  | num _ | var _ | fn _ _ => false
  | neg e | print e | letRec _ _ _ e => e.calls
  | op _ a b | letIn _ a b | seq a b => a.calls || b.calls
  | ite c a b => c.calls || a.calls || b.calls
  | app _ _ => true

/-- How many more values the stack gets while the expression is computed. -/
def Exp.need : Exp → Nat
  | num _ | var _ => 1
  | neg e => e.need + 1
  | print e => max e.need 2
  | op _ a b | letIn _ a b => max a.need (b.need + 1)
  | seq a b => max a.need b.need
  | ite c a b => max c.need (max a.need b.need)
  | fn _ _ => 4
  | app f a => max f.need (max (a.need + 1) 4)
  | letRec _ _ _ e => max 4 (e.need + 1)

theorem Exp.need_pos (e : Exp) : 1 ≤ e.need := by
  induction e <;> simp only [need] <;> omega

/-! ### If it is accepted, there is no application

Everything that can follow a visited address is visited. So if the verifier gets to the beginning of an
expression, it gets to the end of it, past everything on the way. -/

section
variable {code : Array Int} {t : Table}

variable (t) in
/-- The verifier has been at `i`. -/
def Seen (i : Nat) : Prop := ∃ d fn, t.seen[i]? = some (d, fn)

theorem Seen.next (hc : t.Closed code []) (h : Seen t i) {o : Op} (ho : code[i]? = some o.code)
    (h1 : o ≠ .jmp ∧ o ≠ .halt ∧ o ≠ .ret ∧ o ≠ .call := by decide) : Seen t (i + 1 + o.operands) := by
  obtain ⟨d, fn, h⟩ := h
  obtain ⟨fl, hf, hn, _⟩ := hc.next h
  obtain ⟨op, h2, _, _, _, _, h3⟩ := flow_ok hf
  simp only [Array.getD_eq_getD_getElem?, ho, Option.getD_some, ofCode_code, Option.some.injEq] at h2
  subst h2
  exact ⟨_, _, ((hn _ _ ((h3 h1.2.2.2).2.2.2.2.2 h1.1 h1.2.1 h1.2.2.1)).resolve_right (by simp))⟩

theorem Seen.jump {k : Nat} (hc : t.Closed code []) (h : Seen t i) {o : Op} (ho : code[i]? = some o.code)
    (hk : code[i + 1]? = some (k : Int)) (h1 : o = .jmp ∨ o = .jz) : Seen t k := by
  obtain ⟨d, fn, h⟩ := h
  obtain ⟨fl, hf, hn, _⟩ := hc.next h
  obtain ⟨op, h2, _, _, _, _, h3⟩ := flow_ok hf
  simp only [Array.getD_eq_getD_getElem?, ho, Option.getD_some, ofCode_code, Option.some.injEq] at h2
  subst h2
  have := (h3 (by rcases h1 with rfl | rfl <;> decide)).2.2.2.2.1 h1
  simp only [Array.getD_eq_getD_getElem?, hk, Option.getD_some, Int.toNat_natCast] at this
  exact ⟨_, _, ((hn _ _ this).resolve_right (by simp))⟩

theorem Seen.calli (hc : t.Closed code []) (h : Seen t i) (ho : code[i]? = some Op.calli.code) : False := by
  obtain ⟨d, fn, h⟩ := h
  obtain ⟨fl, hf, _, _⟩ := hc.next h
  obtain ⟨op, h2, _, h3, _⟩ := flow_ok hf
  simp only [Array.getD_eq_getD_getElem?, ho, Option.getD_some, ofCode_code, Option.some.injEq] at h2
  exact h3 h2.symm

theorem Seen.to (h : Seen t i) (e : i = j) : Seen t j := e ▸ h

theorem Seen.place (hc : t.Closed code []) (q : Place) (hs : Has code.toList i q.code) (h : Seen t i) :
    Seen t (i + q.size) := by
  cases q with
  | loc k => exact h.next hc hs.at
  | fld k => exact ((h.next hc hs.at).next hc hs.tail.tail.at).next hc hs.tail.tail.tail.tail.at

theorem Seen.fill (hc : t.Closed code []) (hs : Has code.toList i (fill Γ me k ys)) (h : Seen t i) :
    Seen t (i + fillSize Γ me ys) := by
  induction ys generalizing i k with
  | nil => exact h
  | cons y ys ih =>
    simp only [Lambda.fill, List.append_assoc] at hs
    have h1 := (h.next hc hs.at).next hc hs.tail.at
    have hs := hs.right (n := 3) rfl
    simp only [fillSize]
    split at hs
    · next e =>
      rw [ite_eq_left e]
      have h2 := (h1.next hc hs.at).next hc hs.tail.at
      exact (ih hs.tail.tail h2).to (by omega)
    · next e =>
      rw [ite_eq_right e]
      have h2 := h1.place hc _ hs.left
      have hs := hs.right (n := (Lambda.place Γ y).size) (by simp)
      exact (ih hs.tail (h2.next hc hs.at)).to (by omega)

theorem Seen.make (hc : t.Closed code []) (hs : Has code.toList i (make Γ me a ys)) (h : Seen t i) :
    Seen t (i + makeSize Γ me ys) := by
  simp only [Lambda.make] at hs
  have h1 := hs.left
  have h2 := ((((h.next hc h1.at).next hc h1.tail.tail.at).next hc h1.tail.tail.tail.at).next hc
    h1.tail.tail.tail.tail.at).next hc h1.tail.tail.tail.tail.tail.tail.at |>.next hc
    h1.tail.tail.tail.tail.tail.tail.tail.tail.at
  exact (h2.fill hc (hs.right (n := 9) rfl)).to (by simp only [makeSize]; omega)

theorem Seen.rel (hc : t.Closed code []) (o : Rel) (hs : Has code.toList i o.code) (h : Seen t i) :
    Seen t (i + o.size) := by
  cases o with
  | eq | lt => exact h.next hc hs.at
  | gt => exact (h.next hc hs.at).next hc hs.tail.at
  | ne | ge => exact ((h.next hc hs.at).next hc hs.tail.at).next hc hs.tail.tail.tail.at
  | le => exact (((h.next hc hs.at).next hc hs.tail.at).next hc hs.tail.tail.at).next hc hs.tail.tail.tail.tail.at

theorem Seen.oper (hc : t.Closed code []) (o : Oper) (hs : Has code.toList i o.code) (h : Seen t i) :
    Seen t (i + o.size) := by
  cases o with
  | bin o => cases o <;> exact h.next hc hs.at
  | rel o => exact h.rel hc o hs

theorem Seen.exp (hc : t.Closed code []) (e : Exp) (hs : Stands code.toList e Γ d i) (h : Seen t i) :
    e.calls = false ∧ Seen t (i + e.size Γ d) := by
  induction e generalizing Γ d i with
  | num => exact ⟨rfl, h.next hc hs.at⟩
  | var x => exact ⟨rfl, h.place hc _ hs⟩
  | neg e ih =>
    obtain ⟨h1, h2⟩ := ih hs.2.1 (h.next hc hs.1.at)
    exact ⟨h1, (h2.next hc hs.2.2.at).to (by simp only [Exp.size, Op.operands]; omega)⟩
  | print e ih =>
    obtain ⟨h1, h2⟩ := ih hs.1 h
    exact ⟨h1, ((h2.next hc hs.2.at).next hc hs.2.tail.at)⟩
  | op o a b iha ihb =>
    obtain ⟨h1, h2⟩ := iha hs.1 h
    obtain ⟨h3, h4⟩ := ihb hs.2.1 h2
    exact ⟨by simp [Exp.calls, h1, h3], (h4.oper hc o hs.2.2).to (by simp only [Exp.size]; omega)⟩
  | ite c a b ihc iha ihb =>
    obtain ⟨hs1, j, hj, hs2, hs3, hs4, hs5⟩ := hs
    obtain ⟨h1, h2⟩ := ihc hs1 h
    obtain ⟨h3, h4⟩ := iha hs3 (h2.next hc hs2.at)
    obtain ⟨h5, h6⟩ := ihb hs5 (h2.jump hc hs2.at hs2.at' (.inr rfl))
    exact ⟨by simp [Exp.calls, h1, h3, h5], h6.to (by simp only [Exp.size]; omega)⟩
  | fn x b => obtain ⟨a, h1, _⟩ := hs; exact ⟨rfl, h.make hc h1⟩
  | app f a ihf iha =>
    obtain ⟨_, h2⟩ := ihf hs.1 h
    obtain ⟨_, h4⟩ := iha hs.2.1 h2
    have hs := hs.2.2
    exact (((h4.next hc hs.at).next hc hs.tail.at |>.next hc hs.tail.tail.tail.at).calli hc
      hs.tail.tail.tail.tail.at).elim
  | letIn x a b iha ihb =>
    obtain ⟨h1, h2⟩ := iha hs.1 h
    obtain ⟨h3, h4⟩ := ihb hs.2.1 h2
    exact ⟨by simp [Exp.calls, h1, h3], ((h4.next hc hs.2.2.at).next hc hs.2.2.tail.at).to
      (by simp only [Exp.size, Op.operands]; omega)⟩
  | letRec f x b e _ ih =>
    obtain ⟨⟨a, h1, _⟩, j, rfl, h2, h3⟩ := hs
    obtain ⟨h4, h5⟩ := ih h2 (h.make hc h1)
    exact ⟨h4, ((h5.next hc h3.at).next hc h3.tail.at).to (by simp only [Exp.size, Op.operands]; omega)⟩
  | seq a b iha ihb =>
    obtain ⟨h1, h2⟩ := iha hs.1 h
    obtain ⟨h3, h4⟩ := ihb hs.2.2 (h2.next hc hs.2.1.at)
    exact ⟨by simp [Exp.calls, h1, h3], h4.to (by simp only [Exp.size]; omega)⟩

/-- The verifier refuses every program that calls a function in its main expression. -/
theorem calls_refused {p : Exp} (h : verify p.compile = .ok t) : p.calls = false := by
  have hc := verify_closed h
  exact (Seen.exp hc p p.compile_stands.1 ⟨_, _, (hc.args hc.start).resolve_right (by simp)⟩).1

end

/-! ### If there is no application, it is accepted

The marks beside the code say how many values there are on the stack. All of it belongs to the main
program, which begins at 0. The bodies of functions have no marks, since the verifier never comes there. -/

def Place.marks (d : Nat) : Place → Marks
  | loc _ => [some (d, 0), none]
  | fld _ => [some (d, 0), none, some (d + 1, 0), none, some (d + 2, 0)]

def Oper.marks (d : Nat) : Oper → Marks
  | bin _ => [some (d + 2, 0)]
  | rel o => o.marks d 0

/-- There are `d` values below the block. -/
def fillMarks (Γ : Places) (me : Option String) (d : Nat) : List String → Marks
  | [] => []
  | y :: ys => [some (d + 1, 0), some (d + 2, 0), none] ++
    ((if me = some y then [some (d + 3, 0)] else (place Γ y).marks (d + 3)) ++
    ([some (d + 4, 0)] ++ fillMarks Γ me d ys))

def makeMarks (Γ : Places) (me : Option String) (d : Nat) (ys : List String) : Marks :=
  [some (d, 0), none, some (d + 1, 0), some (d + 1, 0), some (d + 2, 0), none, some (d + 3, 0), none, some (d + 4, 0)] ++
    fillMarks Γ me d ys

def Exp.marks : Exp → Places → Nat → Marks
  | num _, _, d => [some (d, 0), none]
  | var x, Γ, d => (place Γ x).marks d
  | neg e, Γ, d => [some (d, 0), none] ++ (e.marks Γ (d + 1) ++ [some (d + 2, 0)])
  | op o a b, Γ, d => a.marks Γ d ++ (b.marks Γ (d + 1) ++ o.marks d)
  | ite c a b, Γ, d => c.marks Γ d ++ ([some (d + 1, 0), none] ++ (a.marks Γ d ++ ([some (d + 1, 0), none] ++ b.marks Γ d)))
  | print e, Γ, d => e.marks Γ d ++ [some (d + 1, 0), some (d + 2, 0)]
  | fn x b, Γ, d => makeMarks Γ none d (fn x b).free
  | app f a, Γ, d => f.marks Γ d ++ (a.marks Γ (d + 1) ++ [none, none, none, none, none, none])
  | letIn x e b, Γ, d => e.marks Γ d ++ (b.marks ((x, .loc d) :: Γ) (d + 1) ++ [some (d + 2, 0), some (d + 2, 0)])
  | letRec f x b e, Γ, d => makeMarks Γ (some f) d (fn x b).free ++
    (e.marks ((f, .loc d) :: Γ) (d + 1) ++ [some (d + 2, 0), some (d + 2, 0)])
  | seq a b, Γ, d => a.marks Γ d ++ ([some (d + 1, 0)] ++ b.marks Γ d)

/-- For the whole code, where that of the functions has `n` words. -/
def Exp.allMarks (p : Exp) (n : Nat) : Marks :=
  p.marks [] 0 ++ ([some (1, 0), some (0, 0)] ++ List.replicate n none)

theorem Place.row (q : Place) : Row q.code (q.marks d) := by
  cases q with
  | loc => exact .one .load rfl .nil
  | fld => exact .one .load rfl (.one .push rfl (.zero .getf rfl .nil))

theorem Oper.row (o : Oper) : Row o.code (o.marks d) := by
  cases o with
  | bin o => cases o <;> exact .zero _ rfl .nil
  | rel o => exact o.row

theorem fill_row : Row (fill Γ me i ys) (fillMarks Γ me d ys) := by
  induction ys generalizing i with
  | nil => exact .nil
  | cons y ys ih =>
    simp only [fill, fillMarks, List.append_assoc]
    have : Row (if me = some y then [Op.over.code] else (place Γ y).code)
        (if me = some y then [some (d + 3, 0)] else (place Γ y).marks (d + 3)) := by
      split
      · exact .zero .over rfl .nil
      · exact Place.row _
    exact .zero .dup rfl (.one .push rfl (this.append (.zero .setf rfl ih)))

theorem make_row : Row (make Γ me t ys) (makeMarks Γ me d ys) :=
  .append (.one .push rfl (.zero .new rfl (.zero .dup rfl (.one .push rfl (.one .push rfl (.zero .setf rfl .nil)))))) fill_row

theorem Exp.row (e : Exp) : Row (e.code pos Γ d n i) (e.marks Γ d) := by
  induction e generalizing Γ d n i with
  | num => exact .one .push rfl .nil
  | var => exact Place.row _
  | neg e ih =>
    simp only [code, marks, List.append_assoc]
    exact .one .push rfl (ih.append (.zero .sub rfl .nil))
  | print e ih => exact ih.append (.zero .dup rfl (.zero .print rfl .nil))
  | op o a b iha ihb =>
    simp only [code, marks, List.append_assoc]
    exact iha.append (ihb.append o.row)
  | ite c a b ihc iha ihb =>
    simp only [code, marks, List.append_assoc]
    exact ihc.append (.one .jz rfl (iha.append (.one .jmp rfl ihb)))
  | fn => exact make_row
  | app f a ihf iha =>
    simp only [code, marks, List.append_assoc]
    exact ihf.append (iha.append (.zero .over rfl (.one .push rfl (.zero .getf rfl (.one .calli rfl .nil)))))
  | letIn x a b iha ihb =>
    simp only [code, marks, List.append_assoc]
    exact iha.append (ihb.append (.zero .swap rfl (.zero .drop rfl .nil)))
  | letRec f x b e _ ih =>
    simp only [code, marks, List.append_assoc]
    exact make_row.append (ih.append (.zero .swap rfl (.zero .drop rfl .nil)))
  | seq a b iha ihb =>
    simp only [code, marks, List.append_assoc]
    exact iha.append (.zero .drop rfl ihb)

@[simp] theorem Place.length_marks (q : Place) : (q.marks d).length = q.size := by cases q <;> rfl

@[simp] theorem length_makeMarks : (makeMarks Γ me d ys).length = makeSize Γ me ys := by
  simp [(make_row (Γ := Γ) (me := me) (t := 0) (ys := ys) (d := d)).length]

@[simp] theorem Exp.length_marks (e : Exp) : (e.marks Γ d).length = e.size Γ d := by
  simp [(e.row (pos := id) (Γ := Γ) (d := d) (n := 0) (i := 0)).length]

theorem Exp.marks_cons (e : Exp) : ∃ ns, e.marks Γ d = some (d, 0) :: ns := by
  induction e generalizing Γ d with
  | var x => simp only [marks]; cases place Γ x <;> exact ⟨_, rfl⟩
  | print _ ih | op _ _ _ ih | ite _ _ _ ih | app _ _ ih | letIn _ _ _ ih | seq _ _ ih =>
    obtain ⟨ns, h⟩ := ih (Γ := Γ) (d := d); exact ⟨_, by simp only [marks, h]; rfl⟩
  | _ => exact ⟨_, rfl⟩

section
variable {code : Array Int} {ms : Marks} {i j d : Nat}

theorem Exp.mark (e : Exp) (h : Has ms i (e.marks Γ d)) : Mark ms i d 0 := by
  obtain ⟨ns, h'⟩ := e.marks_cons (Γ := Γ) (d := d)
  exact (h' ▸ h).head

/-- The names are on the stack, among the `d` values. That is so in the main program. -/
def Local (Γ : Places) (d : Nat) (xs : List String) : Prop := ∀ x ∈ xs, ∃ k < d, place Γ x = .loc k

theorem Local.cons {xs : List String} (h : ∀ y ∈ xs, y ≠ x → ∃ k < d, place Γ y = .loc k) :
    Local ((x, .loc d) :: Γ) (d + 1) xs := by
  intro y hy
  by_cases e : y = x
  · exact ⟨d, by omega, by simp [place, e]⟩
  · obtain ⟨k, h1, h2⟩ := h y hy e
    refine ⟨k, by omega, ?_⟩
    have : (y == x) = false := by simpa using e
    simpa [place, List.lookup_cons, this] using h2

theorem fill_fine {ys : List String} (hl : ms.length = code.size) (hr : d + 4 ≤ limit)
    (hs : Has code.toList i (fill Γ me k ys)) (hm : Has ms i (fillMarks Γ me d ys))
    (hn : Mark ms (i + fillSize Γ me ys) (d + 1) 0) (hp : ∀ y ∈ ys, me ≠ some y → ∃ k < d, place Γ y = .loc k) :
    Fine code ms i (fillSize Γ me ys) := by
  induction ys generalizing i k with
  | nil => exact .zero
  | cons y ys ih =>
    simp only [fill, fillMarks, List.append_assoc] at hs hm
    have hs' := hs.right (n := 3) rfl
    have hm' := hm.right (n := 3) rfl
    have key : ∀ n, n = (if me = some y then 1 else (place Γ y).size) →
        Mark ms (i + 3) (d + 3) 0 ∧ (Mark ms (i + 3 + n) (d + 4) 0 → Fine code ms (i + 3) n) ∧
        Has code.toList (i + 3 + n) ([Op.setf.code] ++ fill Γ me (k + 1) ys) ∧
        Has ms (i + 3 + n) ([some (d + 4, 0)] ++ fillMarks Γ me d ys) := by
      rintro n rfl
      split
      · next e =>
        rw [ite_eq_left e] at hs' hm'
        exact ⟨hm'.head, fun hn => fine_zero .over hl hs' hm' hn (by simp [Op.takes]) (by omega), hs'.tail, hm'.tail⟩
      · next e =>
        rw [ite_eq_right e] at hs' hm'
        obtain ⟨k, hk, hq⟩ := hp y (by simp) e
        rw [hq] at hs' hm' ⊢
        exact ⟨hm'.head, fun hn => (good_load hl hs'.at hs'.at' hm'.head hn (by omega) (by omega)).fine.append
          (none_fine hm'.tail.head), hs'.tail.tail, hm'.tail.tail⟩
    obtain ⟨h1, h2, h3, h4⟩ := key _ rfl
    simp only [fillSize] at hn ⊢
    have h5 := ih h3.tail h4.tail (hn.to (by omega)) fun y hy => hp y (by simp [hy])
    have h6 : Mark ms (i + 3 + (if me = some y then 1 else (place Γ y).size) + 1) (d + 1) 0 := by
      cases ys with
      | nil => exact hn.to (by simp only [fillSize]; omega)
      | cons => exact h4.tail.head
    exact ((fine_zero .dup hl hs hm hm.tail.head (by simp [Op.takes]) (by omega)).append
      ((fine_push hl hs.tail hm.tail h1 (by omega)).append ((h2 h4.head).append
      ((fine_zero .setf hl h3 h4 h6 (by simp [Op.takes]) (by omega)).append h5)))).to (by omega)

theorem make_fine {ys : List String} (hl : ms.length = code.size) (hr : d + 4 ≤ limit)
    (hs : Has code.toList i (make Γ me t ys)) (hm : Has ms i (makeMarks Γ me d ys))
    (hn : Mark ms (i + makeSize Γ me ys) (d + 1) 0) (hp : ∀ y ∈ ys, me ≠ some y → ∃ k < d, place Γ y = .loc k) :
    Fine code ms i (makeSize Γ me ys) := by
  simp only [make, makeMarks] at hs hm
  have s1 := hs.left; have m1 := hm.left
  have h5 := fill_fine hl hr (hs.right (n := 9) rfl) (hm.right (n := 9) rfl) (hn.to (by simp only [makeSize]; omega)) hp
  have h6 : Mark ms (i + 9) (d + 1) 0 := by
    cases ys with
    | nil => exact hn
    | cons => exact (hm.right (n := 9) rfl).head
  exact ((fine_push hl s1 m1 m1.tail.tail.head (by omega)).append
    ((fine_zero .new hl s1.tail.tail m1.tail.tail m1.tail.tail.tail.head (by simp [Op.takes]) (by omega)).append
    ((fine_zero .dup hl s1.tail.tail.tail m1.tail.tail.tail m1.tail.tail.tail.tail.head (by simp [Op.takes]) (by omega)).append
    ((fine_push hl s1.tail.tail.tail.tail m1.tail.tail.tail.tail m1.tail.tail.tail.tail.tail.tail.head (by omega)).append
    ((fine_push hl s1.tail.tail.tail.tail.tail.tail m1.tail.tail.tail.tail.tail.tail
      m1.tail.tail.tail.tail.tail.tail.tail.tail.head (by omega)).append
    ((fine_zero .setf hl s1.tail.tail.tail.tail.tail.tail.tail.tail m1.tail.tail.tail.tail.tail.tail.tail.tail h6
      (by simp [Op.takes]) (by omega)).append h5)))))).to (by simp only [makeSize]; omega)

theorem leave_fine (hl : ms.length = code.size) (hr : d + 2 ≤ limit) (hs : Has code.toList i [Op.swap.code, Op.drop.code])
    (hm : Has ms i [some (d + 2, 0), some (d + 2, 0)]) (hn : Mark ms (i + 2) (d + 1) 0) : Fine code ms i 2 :=
  (fine_zero .swap hl hs hm hm.tail.head (by simp [Op.takes]) hr).append
    (fine_zero .drop hl hs.tail hm.tail hn (by simp [Op.takes]) (by omega))

theorem Exp.fine (e : Exp) (hl : ms.length = code.size) (hk : e.calls = false) (hp : Local Γ d e.free)
    (hr : d + e.need ≤ limit) (hs : Stands code.toList e Γ d i) (hm : Has ms i (e.marks Γ d))
    (hn : Mark ms (i + e.size Γ d) (d + 1) 0) : Fine code ms i (e.size Γ d) := by
  induction e generalizing Γ d i with
  | num => exact fine_push hl hs hm hn hr
  | var x =>
    obtain ⟨k, h1, h2⟩ := hp x (by simp [free])
    simp only [Stands, marks, size, need] at *
    rw [h2] at hs hm hn ⊢
    exact (good_load hl hs.at hs.at' hm.head hn h1 hr).fine.append (none_fine hm.tail.head)
  | neg e ih =>
    simp only [need, marks, size] at *
    have m1 := hm.right (n := 2) rfl
    have m2 := m1.right (n := e.size Γ (d + 1)) (by simp)
    have := e.need_pos
    refine ((fine_push hl hs.1 hm (e.mark m1.left) (by omega)).append ((ih hk (fun x hx => ?_) (by omega) hs.2.1 m1.left m2.head).append
      (fine_zero .sub hl hs.2.2 m2 (hn.to (by omega)) (by simp [Op.takes]) (by omega)))).to (by omega)
    obtain ⟨k, h1, h2⟩ := hp x hx
    exact ⟨k, by omega, h2⟩
  | print e ih =>
    simp only [need, marks, size] at *
    have m1 := hm.right (n := e.size Γ d) (by simp)
    exact (ih hk hp (by omega) hs.1 hm.left m1.head).append
      ((fine_zero .dup hl hs.2 m1 m1.tail.head (by simp [Op.takes]) (by omega)).append
        (fine_zero .print hl hs.2.tail m1.tail hn (by simp [Op.takes]) (by omega)))
  | op o a b iha ihb =>
    simp only [need, marks, size, calls, Bool.or_eq_false_iff] at *
    have m1 := hm.right (n := a.size Γ d) (by simp)
    have m2 := m1.right (n := b.size Γ (d + 1)) (by simp)
    have := b.need_pos
    have m3 : Mark ms (i + a.size Γ d + b.size Γ (d + 1)) (d + 2) 0 := by
      cases o with
      | bin => exact m2.head
      | rel o => cases o <;> exact m2.head
    refine ((iha hk.1 (fun x hx => hp x (by simp [free, hx])) (by omega) hs.1 hm.left (b.mark m1.left)).append
      ((ihb hk.2 (fun x hx => ?_) (by omega) hs.2.1 m1.left m3).append ?_)).to (Nat.add_assoc ..).symm
    · obtain ⟨k, h1, h2⟩ := hp x (by simp [free, hx])
      exact ⟨k, by omega, h2⟩
    · cases o with
      | bin o =>
        exact fine_zero o.op hl hs.2.2 m2 (hn.to (by simp only [Oper.size]; omega)) (by cases o <;> simp [BinOp.op, Op.takes])
          (by omega) (by cases o <;> rfl) (by cases o <;> rfl) (by cases o <;> rfl)
      | rel o => exact o.fine hl hs.2.2 m2 (hn.to (by simp only [Oper.size]; omega)) (by omega)
  | ite c a b ihc iha ihb =>
    simp only [need, marks, size, calls, Bool.or_eq_false_iff] at *
    obtain ⟨hs1, j, hj, hs2, hs3, hs4, hs5⟩ := hs
    have m1 := hm.right (n := c.size Γ d) (by simp)
    have m2 := m1.right (n := 2) rfl
    have m3 := m2.right (n := a.size Γ d) (by simp)
    have m4 := (m3.right (n := 2) rfl).to hj.symm
    have := a.need_pos
    have h1 := ihc hk.1.1 (fun x hx => hp x (by simp [free, hx])) (by omega) hs1 hm.left m1.head
    have h2 := (good_jz hl hs2.at hs2.at' m1.head (a.mark m2.left) (b.mark m4) (by omega)).fine.append (none_fine m1.tail.head)
    have h3 := iha hk.1.2 (fun x hx => hp x (by simp [free, hx])) (by omega) hs3 m2.left m3.head
    have h4 := (good_jmp hl hs4.at hs4.at' m3.head (hn.to (by omega)) (by omega)).fine.append (none_fine m3.tail.head)
    have h5 := ihb hk.2 (fun x hx => hp x (by simp [free, hx])) (by omega) hs5 m4 (hn.to (by omega))
    exact (h1.append (h2.append (h3.append (h4.append (hj ▸ h5))))).to (by omega)
  | fn x b =>
    obtain ⟨t, h1, _⟩ := hs
    exact make_fine hl hr h1 hm hn fun y hy _ => hp y hy
  | app => cases hk
  | letIn x a b iha ihb =>
    simp only [need, marks, size, calls, Bool.or_eq_false_iff] at *
    have m1 := hm.right (n := a.size Γ d) (by simp)
    have m2 := m1.right (n := b.size ((x, .loc d) :: Γ) (d + 1)) (by simp)
    have := b.need_pos
    have h1 := iha hk.1 (fun x hx => hp x (by simp [free, hx])) (by omega) hs.1 hm.left (b.mark m1.left)
    have h2 := ihb hk.2 (.cons fun y hy e => hp y (by simp [free, hy, e])) (by omega) hs.2.1 m1.left m2.head
    exact (h1.append (h2.append (leave_fine hl (by omega) hs.2.2 m2 (hn.to (by omega))))).to (by omega)
  | letRec f x b e _ ih =>
    simp only [need, marks, size] at *
    obtain ⟨⟨t, s1, _⟩, j, rfl, s2, s3⟩ := hs
    have m1 := hm.right (n := makeSize Γ (some f) (fn x b).free) (by simp)
    have m2 := m1.right (n := e.size ((f, .loc d) :: Γ) (d + 1)) (by simp)
    have := e.need_pos
    have h1 := make_fine hl (by omega) s1 hm.left (e.mark m1.left) fun y hy h => by
      refine hp y ?_
      have h : y ≠ f := fun e => h (by rw [e])
      simp only [free, List.mem_filter, mem_union, decide_eq_true_eq] at hy ⊢
      exact ⟨.inl hy, h⟩
    have h2 := ih hk (.cons fun y hy h => hp y (by simp [free, hy, h])) (by omega) s2 m1.left m2.head
    exact (h1.append (h2.append (leave_fine hl (by omega) s3 m2 (hn.to (by omega))))).to (by omega)
  | seq a b iha ihb =>
    simp only [need, marks, size, calls, Bool.or_eq_false_iff] at *
    have m1 := hm.right (n := a.size Γ d) (by simp)
    have m2 := m1.right (n := 1) rfl
    have h1 := iha hk.1 (fun x hx => hp x (by simp [free, hx])) (by omega) hs.1 hm.left m1.head
    have h2 := ihb hk.2 (fun x hx => hp x (by simp [free, hx])) (by omega) hs.2.2 m2 (hn.to (by omega))
    have := b.need_pos
    exact (h1.append ((fine_zero .drop hl hs.2.1 m1 (b.mark m2) (by simp [Op.takes]) (by omega)).append h2)).to (by omega)

end

theorem fns_row (L : List Fn) : ∃ ms, Row (fnsCode pos n i L) ms := by
  induction L generalizing n i with
  | nil => exact ⟨_, .nil⟩
  | cons f L ih =>
    obtain ⟨ms, h⟩ := ih (n := n + f.body.fns.length) (i := i + f.size)
    exact ⟨_, (f.body.row.append (.zero (x := none) .ret rfl .nil)).append h⟩

/-- The verifier accepts the code of a program that needs at most 256 values and has no application
outside the bodies of its functions. -/
theorem compile_verified {p : Exp} (ok : p.Ok) (fits : p.need ≤ limit) (h : p.calls = false) :
    ∃ t, verify p.compile = .ok t := by
  obtain ⟨_, hf⟩ := fns_row (pos := p.address) (n := p.fns.length) (i := p.size [] 0 + 2) (order p.fns)
  let n := (fnsCode p.address p.fns.length (p.size [] 0 + 2) (order p.fns)).length
  have row : Row p.compile.toList (p.allMarks n) := by
    simp only [Exp.compile, Exp.allMarks, List.append_assoc]
    exact p.row.append (.zero .drop rfl (.zero .halt rfl (Basal.Row.dead hf)))
  have hl : (p.allMarks n).length = p.compile.size := by simpa using row.length
  have hm : Has (p.allMarks n) 0 (p.allMarks n) := .all
  have m1 := (hm.right (n := p.size [] 0) (by simp)).to (Nat.zero_add _)
  have m2 := m1.right (n := 2) rfl
  have ⟨h1, h2⟩ := p.compile_stands
  have key : Fine p.compile (p.allMarks n) 0 (p.allMarks n).length := by
    have e : (p.allMarks n).length = p.size [] 0 + (1 + (1 + n)) := by simp [Exp.allMarks]; omega
    rw [e]
    exact (p.fine hl h (fun x hx => by rw [ok] at hx; cases hx) (by omega) h1 hm.left (Enkel.Mark.to (d := 1) m1.head (Nat.zero_add _).symm)).append
      (by
        rw [Nat.zero_add]
        exact (fine_zero .drop hl h2 m1 m1.tail.head (by simp [Op.takes]) (by simp [limit])).append
          ((good_halt h2.tail.at m1.tail.head (by simp [limit])).fine.append (Basal.dead_fine m2)))
  refine Enkel.marks_verified row (fun i => ?_) (p.mark hm.left)
  by_cases hi : i < (p.allMarks n).length
  · exact key i (Nat.zero_le _) (by omega)
  · intro d fn h
    exact absurd (List.getElem?_eq_some_iff.1 h).1 hi

/-- If a program needs at most 256 values, the verifier accepts its code if and only if the main
expression has no application. -/
theorem accepted_iff {p : Exp} (ok : p.Ok) (fits : p.need ≤ limit) :
    (∃ t, verify p.compile = .ok t) ↔ p.calls = false :=
  ⟨fun ⟨_, h⟩ => calls_refused h, compile_verified ok fits⟩

end Proof.Lambda
