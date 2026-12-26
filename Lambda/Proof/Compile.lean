import Lambda.Proof.Language
import Enkel.Proof.Compile

/-!
# The code of lambda/0 does what the program does

`compile_forward` says that the machine comes to every state that the program comes to, with the same
printed, and stops for the same reason, unless it is full first: 256 values on the stack, 256 calls, or
no room for a block. `compile_backward` says that the machine does nothing else.

`Same` connects the two. The machine has a block for every function that the program has made, with the
address of its code and the values of its names. What is left to do in the program is left to do in the
code after `pc` and after the return addresses.
-/

namespace Proof.Lambda
open Std Grow
open Enkel (BinOp Rel Has)

/-- The machine is full. -/
def _root_.Proof.Grow.Why.spent : Why → Bool
  | .overflow | .frames | .noRoom => true
  | _ => false

theorem _root_.Proof.Grow.Why.full.spent {w : Why} (h : w.full) : w.spent := by cases w <;> first | rfl | cases h

/-! ## Instructions -/

section
variable {code : Array Int} {room : Mem → Nat → Bool}

variable (code room) in
/-- From `m`, the machine comes to `r`, or traps for the reason in `r`, or is full. It prints nothing
before it traps. -/
def Does (m : Mem) (r : Except Why Mem) : Prop :=
  (∃ m' w, Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .trapped w⟩ ∧ m'.out = m.out ∧ w.spent) ∨
  match r with
  | .ok m' => Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .running⟩
  | .error w => ∃ m', Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .trapped w⟩ ∧ m'.out = m.out

theorem _root_.Proof.Enkel.Does.lift {m : Mem} (h : Enkel.Does code room m r) : Does code room m r :=
  h.imp (fun ⟨m', w, h1, h2, h3⟩ => ⟨m', w, h1, h2, Why.full.spent h3⟩) id

theorem Does.trans {m m' : Mem} (h : Does code room m (.ok m')) (e : m'.out = m.out)
    (h' : Does code room m' r) : Does code room m r := by
  rcases h with h | h
  · exact .inl h
  rcases h' with ⟨m₁, w, h1, h2, h3⟩ | h'
  · exact .inl ⟨m₁, w, h.trans h1.reach, h2.trans e, h3⟩
  · right
    cases r with
    | ok => exact h.trans h'.reach
    | error => obtain ⟨m₁, h1, h2⟩ := h'; exact ⟨m₁, h.trans h1.reach, h2.trans e⟩

theorem Does.at {m m' m'' : Mem} (h : Does code room m (.ok m')) (e : m' = m'') : Does code room m (.ok m'') :=
  e ▸ h

theorem does_op {m : Mem} {o : Op} (h : code[m.pc]? = some o.code)
    (e : Ends (fun s => ∃ w, s = .trap w ∧ (w.spent ∨ r = .error w)) (o.exec code room true)
      { m with pc := m.pc + 1 } fun _ m' => r = .ok m') : Does code room m r := by
  have hn := Enkel.next_op (room := room) h
  unfold Ends at e
  split at e
  · next h' =>
    subst e
    rw [h'] at hn
    exact .inr ⟨_, hn, .refl⟩
  · next h' =>
    obtain ⟨w, rfl, hw⟩ := e
    rw [h'] at hn
    rcases hw with hw | rfl
    · exact .inl ⟨m, w, ⟨_, hn, .refl⟩, rfl, hw⟩
    · exact .inr ⟨m, ⟨_, hn, .refl⟩, rfl⟩

variable {pc fp made : Nat} {st : List Value} {fr : List (Nat × Nat)} {out : List Out}
  {mem : TreeMap Nat Value} {heap : TreeMap Nat (Array Value)}

local macro "work" : tactic => `(tactic| (
  simp only [Op.exec, binary, divide, operand, location, check, field, enter, ends_bind, ends_word, ends_address,
    ends_push, ends_pop, ends_place, ends_number, ends_block, ends_get, ends_set, ends_ite, ends_trap, ends_throw,
    ends_pure, ends_modify]))

theorem does_swap {v w : Value} (h : code[pc]? = some Op.swap.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, v :: w :: st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨pc + 1, w :: v :: st, fp, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  simp [Why.spent]; omega

theorem does_dup {v : Value} (h : code[pc]? = some Op.dup.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, v :: st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨pc + 1, v :: v :: st, fp, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  simp [Why.spent]; omega

theorem does_over {v w : Value} (h : code[pc]? = some Op.over.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, v :: w :: st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨pc + 1, w :: v :: w :: st, fp, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  simp [Why.spent]; omega

theorem does_eq {v w : Value} (h : code[pc]? = some Op.eq.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, w :: v :: st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨pc + 1, .num (bit (v = w)) :: st, fp, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  simp [Why.spent]; omega

theorem does_load {v : Value} (h : code[pc]? = some Op.load.code) (h' : code[pc + 1]? = some ((k : Nat) : Int))
    (hv : st.reverse[fp + k]? = some v) :
    Does code room ⟨pc, st, fp, fr, out, mem, heap, made⟩ (.ok ⟨pc + 2, v :: st, fp, fr, out, mem, heap, made⟩) := by
  have hk : fp + k < st.length := by simpa using (List.getElem?_eq_some_iff.1 hv).1
  rw [List.getElem?_reverse hk] at hv
  refine does_op h ?_
  work
  simp only [h', Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true]
  refine ⟨fun _ _ => ⟨fun _ => ?_, fun _ => ⟨_, rfl, .inl rfl⟩⟩, fun h => ?_⟩
  · rw [show ((fp : Int) + (k : Int)).toNat = fp + k by omega, List.getD_eq_getElem?_getD, hv]; rfl
  · simp at h; omega

theorem does_jz {t : Nat} {v : Value} (h : code[pc]? = some Op.jz.code) (h' : code[pc + 1]? = some (t : Int))
    (ht : t < code.size) (hf : fp ≤ st.length) :
    Does code room ⟨pc, v :: st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨if v = .num 0 then t else pc + 2, st, fp, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  by_cases hv : v = .num 0 <;> simp [h', ht, hv, Why.spent] <;> omega

/-- Printing a value that has to be a number. -/
theorem does_print {v : Value} (h : code[pc]? = some Op.print.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, v :: st, fp, fr, out, mem, heap, made⟩ (match v with
      | .num a => .ok ⟨pc + 1, st, fp, fr, .number a :: out, mem, heap, made⟩
      | .ref _ => .error .notNumber) := by
  refine does_op h ?_
  work
  cases v <;> simp <;> omega

theorem does_new {n : Nat} (h : code[pc]? = some Op.new.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, .num n :: st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨pc + 1, .ref (made + 1) :: st, fp, fr, out, mem,
        heap.insert (made + 1) (.replicate n (.num 0)), made + 1⟩) := by
  refine does_op h ?_
  work
  simp [Why.spent]; omega

theorem mem_heap {r : Nat} {b : Array Value} (h : heap[r]? = some b) : r ∈ heap := by
  rw [TreeMap.mem_iff_isSome_getElem?, h]; rfl

theorem does_getf {i r : Nat} {b : Array Value} {v : Value} (h : code[pc]? = some Op.getf.code)
    (hf : fp ≤ st.length) (hb : heap[r]? = some b) (hi : b[i]? = some v) :
    Does code room ⟨pc, .num i :: .ref r :: st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨pc + 1, v :: st, fp, fr, out, mem, heap, made⟩) := by
  have ⟨hs, hv⟩ := Array.getElem?_eq_some_iff.1 hi
  refine does_op h ?_
  work
  simp [Why.spent]
  refine ⟨fun _ => ⟨fun _ => ⟨?_, mem_heap hb⟩, by omega⟩, by omega⟩
  rintro _ b' rfl hb'
  cases hb.symm.trans hb'
  simp [hs, hv]

theorem does_getf_num {i : Nat} {n : Int} (h : code[pc]? = some Op.getf.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, .num i :: .num n :: st, fp, fr, out, mem, heap, made⟩ (.error .notReference) := by
  refine does_op h ?_
  work
  simp
  omega

theorem does_setf {i r : Nat} {b : Array Value} {v : Value} (h : code[pc]? = some Op.setf.code)
    (hf : fp ≤ st.length) (hb : heap[r]? = some b) (hi : i < b.size) :
    Does code room ⟨pc, v :: .num i :: .ref r :: st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨pc + 1, st, fp, fr, out, mem, heap.insert r (b.setIfInBounds i v), made⟩) := by
  refine does_op h ?_
  work
  simp
  refine ⟨fun _ => ⟨fun _ => ⟨fun _ => ⟨?_, mem_heap hb⟩, by omega⟩, by omega⟩, by omega⟩
  rintro _ b' rfl hb'
  cases hb.symm.trans hb'
  simp only [and_true, implies_true]
  omega

theorem does_calli {t n : Nat} (h : code[pc]? = some Op.calli.code) (h' : code[pc + 1]? = some (n : Int))
    (ht : t < code.size) (hf : fp + n ≤ st.length) :
    Does code room ⟨pc, .num t :: st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨t, st, st.length - n, (pc + 2, fp) :: fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  simp [h', ht, Why.spent]
  omega

/-! ## Values and operators -/

/-- Function `r` is block `r + 1`, since the first block has number 1. -/
def Val.value : Val → Value
  | num n => .num n
  | fn r => .ref (r + 1)

@[simp] theorem Val.value_inj {v w : Val} : v.value = w.value ↔ v = w := by
  cases v <;> cases w <;> simp [value]

@[simp] theorem Val.value_num {v : Val} : v.value = .num n ↔ v = .num n := by cases v <;> simp [value]

theorem does_apply (o : Oper) {v w : Val} (h : Has code.toList pc o.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, w.value :: v.value :: st, fp, fr, out, mem, heap, made⟩
      ((o.apply v w).map fun u => ⟨pc + o.size, u.value :: st, fp, fr, out, mem, heap, made⟩) := by
  have not {i} {p : Bool} (h : Has code.toList i [Op.push.code, 0, Op.eq.code]) :
      Does code room ⟨i, .num (bit p) :: st, fp, fr, out, mem, heap, made⟩
        (.ok ⟨i + 3, .num (bit !p) :: st, fp, fr, out, mem, heap, made⟩) := by
    have := (Enkel.does_push (room := room) (st := .num (bit p) :: st) (fp := fp) (fr := fr) (out := out) (mem := mem)
      (heap := heap) (made := made) h.at h.at').lift.trans rfl (does_eq h.tail.tail.at hf)
    cases p <;> simpa [bit] using this
  have bad {pc : Nat} {o : Op} {x y : Val} (h : code[pc]? = some o.code) (ho : ∃ f, o.exec code room true = binary true f ∨
      o.exec code room true = divide true f) (hx : ∃ r, x = .fn r ∨ y = .fn r) :
      Does code room ⟨pc, y.value :: x.value :: st, fp, fr, out, mem, heap, made⟩ (.error .notNumber) := by
    refine does_op h ?_
    obtain ⟨f, ho | ho⟩ := ho <;> rw [ho] <;> work <;> obtain ⟨r, rfl | rfl⟩ := hx <;> simp [Val.value] <;>
      first | omega | (cases x <;> simp [Val.value] <;> omega) | (cases y <;> simp [Val.value] <;> omega)
  cases o with
  | bin o =>
    have ho : ∃ f, o.op.exec code room true = binary true f ∨ o.op.exec code room true = divide true f := by
      cases o with
      | div | mod => exact ⟨_, .inr rfl⟩
      | _ => exact ⟨_, .inl rfl⟩
    cases v with
    | fn r => exact bad h.at ho ⟨r, .inl rfl⟩
    | num a => cases w with
      | fn r => exact bad h.at ho ⟨r, .inr rfl⟩
      | num b =>
        have := (Enkel.does_bin (room := room) (a := a) (b := b) (fr := fr) (out := out) (mem := mem) (heap := heap)
          (made := made) h.at hf).lift
        simp only [Oper.apply]
        cases he : o.eval a b <;> rw [he] at this <;> exact this
  | rel o =>
    have lt {pc : Nat} {x y : Val} (h : code[pc]? = some Op.lt.code) (hx : ∃ r, x = .fn r ∨ y = .fn r) :
        Does code room ⟨pc, y.value :: x.value :: st, fp, fr, out, mem, heap, made⟩ (.error .notNumber) :=
      bad h ⟨_, .inl rfl⟩ hx
    have hv : bit (decide (v.value = w.value)) = bit (decide (v = w)) := by simp
    by_cases hn : ∃ a b, v = .num a ∧ w = .num b
    · obtain ⟨a, b, rfl, rfl⟩ := hn
      have := (Enkel.does_rel (room := room) (a := a) (b := b) (fr := fr) (out := out) (mem := mem) (heap := heap)
        (made := made) o h hf).lift
      cases o <;> simpa [Oper.apply, Except.map, Val.value, Rel.holds, Oper.size] using this
    · have hx : ∃ r, v = .fn r ∨ w = .fn r := by
        cases v with
        | fn r => exact ⟨r, .inl rfl⟩
        | num => cases w with
          | fn r => exact ⟨r, .inr rfl⟩
          | num => exact absurd ⟨_, _, rfl, rfl⟩ hn
      have hy : ∃ r, w = .fn r ∨ v = .fn r := hx.imp fun _ => Or.symm
      have he {o : Rel} (h1 : o ≠ .eq) (h2 : o ≠ .ne) : (Oper.rel o).apply v w = .error .notNumber := by
        cases o <;> first | contradiction | (cases v <;> cases w <;> first | rfl | exact absurd ⟨_, _, rfl, rfl⟩ hn)
      cases o with
      | eq =>
        have := does_eq (room := room) (v := v.value) (w := w.value) (fr := fr) (out := out) (mem := mem) (heap := heap)
          (made := made) h.at hf
        rw [hv] at this
        cases v <;> cases w <;> exact this
      | ne =>
        have := (does_eq (room := room) (v := v.value) (w := w.value) (fr := fr) (out := out) (mem := mem)
          (heap := heap) (made := made) h.at hf).trans rfl (not h.tail)
        rw [show (!decide (v.value = w.value)) = decide (v ≠ w) by simp] at this
        cases v <;> cases w <;> exact this
      | lt => rw [he (o := .lt) nofun nofun]; exact lt h.at hx
      | ge => rw [he (o := .ge) nofun nofun]; exact lt h.at hx
      | gt => rw [he (o := .gt) nofun nofun]; exact (does_swap h.at hf).trans rfl (lt h.tail.at hy)
      | le => rw [he (o := .le) nofun nofun]; exact (does_swap h.at hf).trans rfl (lt h.tail.at hy)

/-! ## Where the values of the names are -/

variable {l : List Int}

/-- What the machine finds at a place. -/
def Place.get (heap : TreeMap Nat (Array Value)) (st : List Value) (fp : Nat) : Place → Option Value
  | loc k => st.reverse[fp + k]?
  | fld i => match st.reverse[fp]? with
    | some (.ref r) => heap[r]?.bind (·[i]?)
    | _ => none

/-- Every block is still there, with the same in it. -/
def Ext (heap heap' : TreeMap Nat (Array Value)) : Prop := ∀ (r : Nat) (b : Array Value), heap[r]? = some b → heap'[r]? = some b

theorem Ext.refl : Ext heap heap := fun _ _ h => h

theorem Ext.trans (h : Ext heap heap') (h' : Ext heap' heap'') : Ext heap heap'' := fun r b hb => h' r b (h r b hb)

/-- A new block. -/
theorem Ext.insert {r : Nat} {b : Array Value} (h : Ext heap heap') (h0 : heap[r]? = none) :
    Ext heap (heap'.insert r b) := by
  intro c b hc
  rw [TreeMap.getElem?_insert]
  split
  · next h1 => rw [← LawfulEqOrd.eq_of_compare h1, h0] at hc; cases hc
  · exact h c b hc

theorem reverse_push {i : Nat} {u v : Value} (h : st.reverse[i]? = some v) : (u :: st).reverse[i]? = some v := by
  rw [List.reverse_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]
  exact h

theorem Place.get_push {q : Place} {u v : Value} (h : q.get heap st fp = some v) : q.get heap (u :: st) fp = some v := by
  cases q with
  | loc => exact reverse_push h
  | fld =>
    simp only [get] at h ⊢
    split at h
    · next h1 => rw [reverse_push h1]; exact h
    · cases h

theorem Place.get_ext {q : Place} {v : Value} (e : Ext heap heap') (h : q.get heap st fp = some v) :
    q.get heap' st fp = some v := by
  cases q with
  | loc => exact h
  | fld =>
    simp only [get] at h ⊢
    split at h
    · next h1 =>
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
      exact Option.bind_eq_some_iff.2 ⟨b, e _ _ hb, h⟩
    · cases h

theorem does_place {q : Place} {v : Value} (h : Has code.toList pc q.code) (hv : q.get heap st fp = some v)
    (hf : fp ≤ st.length) :
    Does code room ⟨pc, st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨pc + q.size, v :: st, fp, fr, out, mem, heap, made⟩) := by
  cases q with
  | loc k => exact does_load h.at h.at' hv
  | fld i =>
    simp only [Place.get] at hv
    split at hv
    · next r h1 =>
      obtain ⟨b, hb, hv⟩ := Option.bind_eq_some_iff.1 hv
      exact ((does_load (k := 0) h.at h.at' h1).trans rfl (Enkel.does_push h.tail.tail.at h.tail.tail.at').lift).trans rfl
        (does_getf h.tail.tail.tail.tail.at hf hb hv)
    · cases hv

/-- The values of the names are where the code looks for them. -/
def Finds (heap : TreeMap Nat (Array Value)) (st : List Value) (fp : Nat) (Γ : Places) (ρ : Env) (xs : List String) :
    Prop := ∀ x ∈ xs, (place Γ x).get heap st fp = some (look ρ x).value

theorem Finds.push (h : Finds heap st fp Γ ρ xs) : Finds heap (v :: st) fp Γ ρ xs :=
  fun x hx => Place.get_push (h x hx)

theorem Finds.ext (h : Finds heap st fp Γ ρ xs) (e : Ext heap heap') : Finds heap' st fp Γ ρ xs :=
  fun x hx => Place.get_ext e (h x hx)

theorem Finds.sub (h : Finds heap st fp Γ ρ xs) (e : ∀ x ∈ ys, x ∈ xs) : Finds heap st fp Γ ρ ys :=
  fun x hx => h x (e x hx)

/-- A new local variable. -/
theorem Finds.bind {xs : List String} {v : Val} (h : Finds heap st fp Γ ρ (xs.filter (· ≠ x)))
    (hd : st.length = fp + d) : Finds heap (v.value :: st) fp ((x, .loc d) :: Γ) ((x, v) :: ρ) xs := by
  intro y hy
  unfold place look
  by_cases hx : y = x
  · subst hx
    simp [Place.get, ← hd]
  · have := Place.get_push (u := v.value) (h y (by simpa [hx] using hy))
    simpa [List.lookup, beq_false_of_ne hx, place, look] using this

/-! ## Making a function -/

theorem fill_does {me : Option String} {val : String → Value} {heap₀ : TreeMap Nat (Array Value)} {r : Nat}
    (h0 : heap₀[r]? = none) (hf : fp ≤ st.length) (ys : List String) :
    ∀ {pc : Nat} {vs : List Value} {heap : TreeMap Nat (Array Value)},
      Has code.toList pc (fill Γ me vs.length ys) →
      heap[r]? = some (vs ++ .replicate ys.length (.num 0)).toArray → Ext heap₀ heap →
      (∀ y ∈ ys, if me = some y then val y = .ref r else (place Γ y).get heap₀ st fp = some (val y)) →
      ∃ heap', (ys = [] ∧ heap' = heap ∨ Does code room ⟨pc, .ref r :: st, fp, fr, out, mem, heap, made⟩
          (.ok ⟨pc + fillSize Γ me ys, .ref r :: st, fp, fr, out, mem, heap', made⟩)) ∧
        Ext heap₀ heap' ∧ heap'[r]? = some (vs ++ ys.map val).toArray := by
  induction ys with
  | nil => intro pc vs heap _ hb he _; exact ⟨heap, .inl ⟨rfl, rfl⟩, he, by simpa using hb⟩
  | cons y ys ih =>
    intro pc vs heap h hb he hv
    simp only [fill, List.append_assoc] at h
    have hy := hv y (List.mem_cons_self ..)
    have h1 := h.right rfl
    let n := if me = some y then 1 else (place Γ y).size
    have d1 : Does code room ⟨pc + 3, .num vs.length :: .ref r :: .ref r :: st, fp, fr, out, mem, heap, made⟩
        (.ok ⟨pc + 3 + n, val y :: .num vs.length :: .ref r :: .ref r :: st, fp, fr, out, mem, heap, made⟩) := by
      by_cases hm : me = some y
      · simp only [hm, ↓reduceIte, n] at h1 hy ⊢
        rw [hy]
        exact does_over h1.at (by simp; omega)
      · simp only [hm, ↓reduceIte, n] at h1 hy ⊢
        exact does_place h1.left (Place.get_push (Place.get_push (Place.get_push (Place.get_ext he hy)))) (by simp; omega)
    have h2 := h1.right (n := n) (by simp only [n]; split <;> simp)
    have d2 := does_setf (room := room) (st := .ref r :: st) (fp := fp) (fr := fr) (out := out) (mem := mem) (made := made)
      (v := val y) (i := vs.length) h2.at (by simp; omega) hb (by simp)
    have d3 := (((does_dup (room := room) (fr := fr) (out := out) (mem := mem) (heap := heap) (made := made)
      (v := .ref r) h.at hf).trans rfl (Enkel.does_push h.tail.at h.tail.at').lift).trans rfl d1).trans rfl d2
    have hb' : (vs ++ .replicate (y :: ys).length (Value.num 0)).toArray.setIfInBounds vs.length (val y) =
        ((vs ++ [val y]) ++ .replicate ys.length (.num 0)).toArray := by
      simp [List.replicate_succ]
    rw [hb'] at d3
    obtain ⟨heap', h3, h4, h5⟩ := ih (vs := vs ++ [val y]) (by simpa using h2.tail)
      (TreeMap.getElem?_insert_self) (he.insert h0) fun z hz => hv z (List.mem_cons_of_mem _ hz)
    refine ⟨heap', .inr ?_, h4, by simpa using h5⟩
    have e : pc + fillSize Γ me (y :: ys) = pc + 3 + n + 1 + fillSize Γ me ys := by simp only [fillSize, n]; omega
    rw [e]
    rcases h3 with ⟨rfl, rfl⟩ | h3
    · exact d3
    · exact d3.trans rfl h3

/-- Making the block of a function. -/
theorem make_does {me : Option String} {val : String → Value} (h0 : heap[made + 1]? = none) (hf : fp ≤ st.length)
    {ys : List String} {t : Nat} (h : Has code.toList pc (make Γ me t ys))
    (hv : ∀ y ∈ ys, if me = some y then val y = .ref (made + 1) else (place Γ y).get heap st fp = some (val y)) :
    ∃ heap', Does code room ⟨pc, st, fp, fr, out, mem, heap, made⟩
        (.ok ⟨pc + makeSize Γ me ys, .ref (made + 1) :: st, fp, fr, out, mem, heap', made + 1⟩) ∧
      Ext heap heap' ∧ heap'[made + 1]? = some (.num t :: ys.map val).toArray := by
  have h' := h.right rfl
  replace h := h.left
  have d1 := (((((Enkel.does_push (room := room) (st := st) (fp := fp) (fr := fr) (out := out) (mem := mem) (heap := heap)
    (made := made) h.at h.at').lift.trans rfl (does_new h.tail.tail.at hf)).trans rfl
    (does_dup h.tail.tail.tail.at hf)).trans rfl (Enkel.does_push h.tail.tail.tail.tail.at h.tail.tail.tail.tail.at').lift).trans rfl
    (Enkel.does_push h.tail.tail.tail.tail.tail.tail.at h.tail.tail.tail.tail.tail.tail.at').lift).trans rfl
    (does_setf (i := 0) h.tail.tail.tail.tail.tail.tail.tail.tail.at (by simp; omega) TreeMap.getElem?_insert_self (by simp))
  obtain ⟨heap', h3, h4, h5⟩ := fill_does (room := room) (fr := fr) (out := out) (mem := mem) (made := made + 1)
    (vs := [.num t]) (pc := pc + 9)
    (heap := (heap.insert (made + 1) (.replicate (ys.length + 1) (.num 0))).insert (made + 1)
      ((Array.replicate (ys.length + 1) (Value.num 0)).setIfInBounds 0 (.num t)))
    h0 hf ys h' (TreeMap.getElem?_insert_self.trans (by congr 1))
    ((Ext.refl.insert h0).insert h0) hv
  refine ⟨heap', ?_, h4, h5⟩
  rw [makeSize, ← Nat.add_assoc]
  rcases h3 with ⟨rfl, rfl⟩ | h3
  · exact d1
  · exact d1.trans rfl h3

/-! ## What is left to do -/

end

/-- Where the machine is, apart from the value on top of the stack. -/
structure Spot where
  pc : Nat
  st : List Value
  fp : Nat
  fr : List (Nat × Nat)

/-- With a value on top of the stack, the machine goes from one spot to the other and takes the value along.
It leaves the first part of an `if`, takes away a local variable, or returns from a function. -/
inductive Falls (l : List Int) : Spot → Spot → Prop
  | refl : Falls l p p
  | jmp (h : Has l pc [Op.jmp.code, ((t : Nat) : Int)]) (r : Falls l ⟨t, st, fp, fr⟩ q) : Falls l ⟨pc, st, fp, fr⟩ q
  | slide (h : Has l pc [Op.swap.code, Op.drop.code]) (hf : fp ≤ st.length) (r : Falls l ⟨pc + 2, st, fp, fr⟩ q) :
    Falls l ⟨pc, w :: st, fp, fr⟩ q
  | ret (h : Has l pc [Op.ret.code]) (r : Falls l ⟨i, st, f, fr⟩ q) :
    Falls l ⟨pc, a :: c :: st, st.length, (i, f) :: fr⟩ q

section
variable {code : Array Int} {room : Mem → Nat → Bool} {l : List Int} {heap heap' : TreeMap Nat (Array Value)}

variable (l heap) in
/-- The code of a frame stands at the spot, and `K` holds at the spot after it. -/
def Frame.At (K : Spot → Prop) (q : Spot) : Frame → Prop
  | left o b ρ => ∃ Γ d, q.st.length = q.fp + d ∧ Stands l b Γ (d + 1) q.pc ∧ Finds heap q.st q.fp Γ ρ b.free ∧
    Has l (q.pc + b.size Γ (d + 1)) o.code ∧ K { q with pc := q.pc + b.size Γ (d + 1) + o.size }
  | right o v => ∃ st, q.st = v.value :: st ∧ q.fp ≤ st.length ∧ Has l q.pc o.code ∧
    K { q with pc := q.pc + o.size, st }
  | neg => ∃ st, q.st = .num 0 :: st ∧ q.fp ≤ st.length ∧ Has l q.pc [Op.sub.code] ∧
    K { q with pc := q.pc + 1, st }
  | test a b ρ => ∃ Γ d j, q.st.length = q.fp + d ∧ Has l q.pc [Op.jz.code, ((j : Nat) : Int)] ∧
    Stands l a Γ d (q.pc + 2) ∧ Finds heap q.st q.fp Γ ρ a.free ∧ K { q with pc := q.pc + 2 + a.size Γ d } ∧
    Stands l b Γ d j ∧ Finds heap q.st q.fp Γ ρ b.free ∧ K { q with pc := j + b.size Γ d }
  | print => q.fp ≤ q.st.length ∧ Has l q.pc [Op.dup.code, Op.print.code] ∧ K { q with pc := q.pc + 2 }
  | fn a ρ => ∃ Γ d, q.st.length = q.fp + d ∧ Stands l a Γ (d + 1) q.pc ∧ Finds heap q.st q.fp Γ ρ a.free ∧
    Has l (q.pc + a.size Γ (d + 1)) invoke ∧ K { q with pc := q.pc + a.size Γ (d + 1) + 6 }
  | arg f => ∃ st, q.st = f.value :: st ∧ q.fp ≤ st.length ∧ Has l q.pc invoke ∧ K { q with pc := q.pc + 6, st }
  | bind x b ρ => ∃ Γ d, q.st.length = q.fp + d ∧ Stands l b ((x, .loc d) :: Γ) (d + 1) q.pc ∧
    Finds heap q.st q.fp Γ ρ (b.free.filter (· ≠ x)) ∧
    ∀ w, K { q with pc := q.pc + b.size ((x, .loc d) :: Γ) (d + 1), st := w :: q.st }
  | after b ρ => ∃ Γ d, q.st.length = q.fp + d ∧ Has l q.pc [Op.drop.code] ∧ Stands l b Γ d (q.pc + 1) ∧
    Finds heap q.st q.fp Γ ρ b.free ∧ K { q with pc := q.pc + 1 + b.size Γ d }

variable (l heap) in
/-- The code at the spot does what is left to do. -/
def Rest : List Frame → Spot → Prop
  | [], p => ∃ pc, Falls l p ⟨pc, [], 0, []⟩ ∧ Has l pc [Op.drop.code, Op.halt.code]
  | f :: k, p => ∃ q, Falls l p q ∧ f.At l heap (Rest k) q

theorem has_lt (h : Has l i (x :: xs)) : i < l.length := (List.getElem?_eq_some_iff.1 h.head).1

theorem Stands.lt {e : Exp} (h : Stands l e Γ d i) : i < l.length := by
  induction e generalizing Γ d i with
  | num => exact has_lt h
  | var x => simp only [Stands] at h; revert h; cases place Γ x <;> exact has_lt
  | neg => exact has_lt h.1
  | fn => obtain ⟨t, h, -⟩ := h; exact has_lt h
  | letRec => obtain ⟨⟨t, h, -⟩, -⟩ := h; exact has_lt h
  | op _ _ _ ih | app _ _ ih | letIn _ _ _ ih | seq _ _ ih | ite _ _ _ ih | print _ ih => exact ih h.1

theorem Oper.has_lt {o : Oper} (h : Has l i o.code) : i < l.length := by
  cases o with
  | bin => exact Lambda.has_lt h
  | rel o => cases o <;> exact Lambda.has_lt h

theorem Frame.At.lt {f : Frame} (h : f.At l heap K q) : q.pc < l.length := by
  cases f with
  | left | fn | bind => obtain ⟨_, _, _, h, _⟩ := h; exact h.lt
  | right => obtain ⟨_, _, _, h, _⟩ := h; exact Oper.has_lt h
  | neg | arg => obtain ⟨_, _, _, h, _⟩ := h; exact has_lt h
  | test => obtain ⟨_, _, _, _, h, _⟩ := h; exact has_lt h
  | print => exact has_lt h.2.1
  | after => obtain ⟨_, _, _, h, _⟩ := h; exact has_lt h

theorem Falls.lt (h : Falls l p q) (hq : q.pc < l.length) : p.pc < l.length := by
  cases h with
  | refl => exact hq
  | jmp h | slide h | ret h => exact has_lt h

theorem Falls.trans (h : Falls l p q) (h' : Falls l q r) : Falls l p r := by
  induction h with
  | refl => exact h'
  | jmp h _ ih => exact .jmp h (ih h')
  | slide h hf _ ih => exact .slide h hf (ih h')
  | ret h _ ih => exact .ret h (ih h')

theorem Falls.sub (h : Falls l p q) {v : Value} (hv : v ∈ q.st) : v ∈ p.st := by
  induction h with
  | refl => exact hv
  | jmp _ _ ih => exact ih hv
  | slide _ _ _ ih => exact List.mem_cons_of_mem _ (ih hv)
  | ret _ _ ih => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hv))

theorem Rest.fall {k : List Frame} (h : Falls l p q) (r : Rest l heap k q) : Rest l heap k p := by
  cases k with
  | nil => obtain ⟨pc, h1, h2⟩ := r; exact ⟨pc, h.trans h1, h2⟩
  | cons => obtain ⟨q', h1, h2⟩ := r; exact ⟨q', h.trans h1, h2⟩

/-- New blocks change nothing in what is left to do. -/
theorem Rest.ext {k : List Frame} (e : Ext heap heap') (r : Rest l heap k p) : Rest l heap' k p := by
  induction k generalizing p with
  | nil => exact r
  | cons f k ih =>
    obtain ⟨q, h, r⟩ := r
    refine ⟨q, h, ?_⟩
    cases f with
    | left => obtain ⟨Γ, d, h1, h2, h3, h4, h5⟩ := r; exact ⟨Γ, d, h1, h2, h3.ext e, h4, ih h5⟩
    | right | neg | arg => obtain ⟨st, h1, h2, h3, h4⟩ := r; exact ⟨st, h1, h2, h3, ih h4⟩
    | test =>
      obtain ⟨Γ, d, j, h1, h2, h3, h4, h5, h6, h7, h8⟩ := r
      exact ⟨Γ, d, j, h1, h2, h3, h4.ext e, ih h5, h6, h7.ext e, ih h8⟩
    | print => exact ⟨r.1, r.2.1, ih r.2.2⟩
    | fn => obtain ⟨Γ, d, h1, h2, h3, h4, h5⟩ := r; exact ⟨Γ, d, h1, h2, h3.ext e, h4, ih h5⟩
    | bind => obtain ⟨Γ, d, h1, h2, h3, h4⟩ := r; exact ⟨Γ, d, h1, h2, h3.ext e, fun w => ih (h4 w)⟩
    | after => obtain ⟨Γ, d, h1, h2, h3, h4, h5⟩ := r; exact ⟨Γ, d, h1, h2, h3, h4.ext e, ih h5⟩

/-- The memory when the machine is at a spot with `v` on top of the stack. -/
def Spot.mem (p : Spot) (v : Value) (m : Mem) : Mem :=
  { m with pc := p.pc, stack := v :: p.st, fp := p.fp, frames := p.fr }

theorem Falls.does (h : Falls code.toList p q) (hq : q.pc < code.size) (v : Value) (m : Mem) :
    p = q ∨ Does code room (p.mem v m) (.ok (q.mem v m)) := by
  have next {p p' : Spot} (r : Falls code.toList p' q) (d : p'.pc < code.size → Does code room (p.mem v m) (.ok (p'.mem v m)))
      (ih : p' = q ∨ Does code room (p'.mem v m) (.ok (q.mem v m))) : Does code room (p.mem v m) (.ok (q.mem v m)) := by
    have := d (by simpa using r.lt (by simpa using hq))
    rcases ih with rfl | ih
    · exact this
    · exact this.trans rfl ih
  induction h with
  | refl => exact .inl rfl
  | jmp h r ih => exact .inr (next r (fun ht => (Enkel.does_jmp h.at h.at' ht).lift) (ih hq next))
  | slide h hf r ih =>
    exact .inr (next r (fun _ => (does_swap h.at hf).trans rfl (Enkel.does_drop h.tail.at (by simp; omega)).lift) (ih hq next))
  | @ret _ _ st _ _ _ _ _ h r ih =>
    refine .inr (next r (fun _ => ?_) (ih hq next))
    exact (Enkel.does_ret h.at (by simp; omega)).lift.at (by
      simp only [Spot.mem, List.length_cons, Mem.mk.injEq, List.cons.injEq, true_and, and_true]
      rw [show st.length + 1 + 1 - st.length = 2 by omega]; rfl)

/-! ## The state of the program and the state of the machine -/

variable (l) in
/-- The machine has a block for every function that has been made: the address of its code, and the values
of the names that it uses from outside. -/
def Made (funs : Array Closure) (m : Mem) : Prop :=
  m.made = funs.size ∧
  ∀ (r : Nat) (c : Closure), funs[r]? = some c →
    ∃ t, Fn.Stands l ⟨c.param, c.body⟩ t ∧
      m.heap[r + 1]? = some (.num t ::
        (Fn.names ⟨c.param, c.body⟩).map
          fun y => (look c.env y).value).toArray

variable (l) in
/-- The machine is where the program is: at the code of the expression, or with the value on the stack. -/
def At (m : Mem) (k : List Frame) : Now → Prop
  | .eval e ρ => ∃ Γ d, m.stack.length = m.fp + d ∧ Stands l e Γ d m.pc ∧ Finds m.heap m.stack m.fp Γ ρ e.free ∧
    Rest l m.heap k ⟨m.pc + e.size Γ d, m.stack, m.fp, m.frames⟩
  | .give v => ∃ st, m.stack = v.value :: st ∧ Rest l m.heap k ⟨m.pc, st, m.fp, m.frames⟩

variable (l) in
structure Same (s : Conf) (m : Mem) : Prop where
  now  : At l m s.rest s.now
  made : Made l s.funs m
  out  : m.out = s.out

/-- What a frame adds to the weight: the machine does nothing when the program goes on to the second part. -/
def Frame.weight : Frame → Nat
  | left _ b _ | fn b _ | bind _ b _ => b.weight + 1
  | _ => 0

def Now.weight : Now → Nat
  | eval e _ => e.weight
  | give _ => 0

def Conf.weight (s : Conf) : Nat := s.now.weight + (s.rest.map Frame.weight).sum

variable (code room) in
/-- What the machine does when the program goes from `s` to `r`. -/
def Goes (s : Conf) (m : Mem) (r : Except Why Conf) : Prop :=
  (∃ m' w, Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .trapped w⟩ ∧ m'.out = m.out ∧ w.spent) ∨
  match r with
  | .ok s' => (∃ m', Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .running⟩ ∧ Same code.toList s' m') ∨
      Same code.toList s' m ∧ s'.weight < s.weight
  | .error w => ∃ m', Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .trapped w⟩ ∧ m'.out = m.out

variable (code) in
/-- The results `x` of the machine and `y` of the program belong together. -/
def Agree (x : Except Why Mem) (y : Except Why Conf) : Prop :=
  match x, y with
  | .ok m', .ok s' => Same code.toList s' m'
  | .error w, .error w' => w = w'
  | _, _ => False

theorem Does.goes {m : Mem} {x : Except Why Mem} {y : Except Why Conf} (h : Does code room m x)
    (e : Agree code x y) : Goes code room s m y := by
  rcases h with h | h
  · exact .inl h
  · right
    cases x <;> cases y <;> simp only [Agree] at e
    · exact e ▸ h
    · exact .inl ⟨_, h, e⟩

theorem Goes.after {m m' : Mem} (h : Does code room m (.ok m')) (e : m'.out = m.out)
    (g : Goes code room s m' r) : Goes code room s m r := by
  rcases h with h | h
  · exact .inl h
  rcases g with ⟨m₁, w, h1, h2, h3⟩ | g
  · exact .inl ⟨m₁, w, h.trans h1.reach, h2.trans e, h3⟩
  · right
    cases r with
    | error => obtain ⟨m₁, h1, h2⟩ := g; exact ⟨m₁, h.trans h1.reach, h2.trans e⟩
    | ok s' =>
      rcases g with ⟨m₁, h1, h2⟩ | ⟨g, -⟩
      · exact .inl ⟨m₁, h.trans h1.reach, h2⟩
      · exact .inl ⟨m', h, g⟩

/-- In the block of a function, field `i + n` has the value of name `n`. -/
theorem fields_get {ys : List String} (h : y ∈ ys) (val : String → Value) (vs : List Value) :
    ∃ i, (fields vs.length ys).lookup y = some (.fld i) ∧ (vs ++ ys.map val)[i]? = some (val y) := by
  induction ys generalizing vs with
  | nil => cases h
  | cons z ys ih =>
    by_cases hy : y = z
    · subst hy
      exact ⟨vs.length, by simp [fields], by simp⟩
    · obtain ⟨i, h1, h2⟩ := ih (by simpa [hy] using h) (vs ++ [val z])
      exact ⟨i, by simpa [fields, List.lookup, beq_false_of_ne hy] using h1, by simpa using h2⟩

/-- When a function begins, the argument is local 1, and the other values are in its block. -/
theorem call_finds {f : Fn} {ρ : Env} {t : Value} {v : Val} {r : Nat}
    (h : heap[r]? = some (t :: f.names.map fun y => (look ρ y).value).toArray) :
    Finds heap (v.value :: .ref r :: st) st.length f.places ((f.param, v) :: ρ) f.body.free := by
  intro y hy
  by_cases hx : y = f.param
  · subst hx
    simp [Fn.places, place, look, Place.get]
  · obtain ⟨i, h1, h2⟩ := fields_get (ys := f.names) (y := y) (by simp [Fn.names, Exp.free, hy, hx])
      (fun y => (look ρ y).value) [t]
    have hp : place f.places y = .fld i := by
      simpa [Fn.places, place, List.lookup, beq_false_of_ne hx] using congrArg (Option.getD · (.loc 0)) h1
    have hl : look ((f.param, v) :: ρ) y = look ρ y := by simp [look, List.lookup, beq_false_of_ne hx]
    rw [hp, hl]
    simpa [Place.get, h] using h2

/-- The block of a new function. -/
theorem Made.push {funs : Array Closure} {m m' : Mem} {c : Closure} {t : Nat} (h : Made l funs m)
    (ht : Fn.Stands l ⟨c.param, c.body⟩ t) (e : Ext m.heap m'.heap) (hm : m'.made = m.made + 1)
    (hb : m'.heap[m.made + 1]? = some (.num t :: (Fn.names ⟨c.param, c.body⟩).map fun y => (look c.env y).value).toArray) :
    Made l (funs.push c) m' := by
  refine ⟨by simp [hm, h.1], fun r c' hr => ?_⟩
  rw [Array.getElem?_push] at hr
  split at hr
  · next hr' => cases hr; subst hr'; exact ⟨t, ht, h.1 ▸ hb⟩
  · obtain ⟨t', h1, h2⟩ := h.2 r c' hr
    exact ⟨t', h1, e _ _ h2⟩

theorem new_none {S : Int → Prop} {m : Mem} (h : Fits S m) : m.heap[m.made + 1]? = none := by
  cases h' : m.heap[m.made + 1]? with
  | none => rfl
  | some b => have := h.made _ (mem_heap h'); omega

theorem eval_goes {s : Conf} {m : Mem} {e : Exp} {ρ : Env} (h : Same code.toList s m) (hs : s.now = .eval e ρ)
    (fits : Fits (fun _ => True) m) : Goes code room s m (.ok (e.next ρ s)) := by
  obtain ⟨now, k, funs, out'⟩ := s
  obtain ⟨pc, st, fp, fr, out, mem, heap, made⟩ := m
  obtain ⟨h, hm, ho⟩ := h
  have ho : out = out' := ho
  subst ho
  have hs' : funs.size = made := hm.1.symm
  cases hs
  obtain ⟨Γ, d, hd, hc, hf, hk⟩ := h
  have hl : fp ≤ st.length := by simp only at hd; omega
  have h0 := new_none fits
  simp only at hd hc hf hk h0
  -- the program goes on to a part of the expression, and the machine is there
  have part {c : Conf} (h1 : At code.toList ⟨pc, st, fp, fr, out, mem, heap, made⟩ c.rest c.now)
      (h2 : c.funs = funs) (h3 : c.out = out) (hw : c.weight < Conf.weight ⟨.eval e ρ, k, funs, out⟩) :
      Goes code room ⟨.eval e ρ, k, funs, out⟩ ⟨pc, st, fp, fr, out, mem, heap, made⟩ (.ok c) :=
    .inr (.inr ⟨⟨h1, h2 ▸ hm, h3.symm⟩, hw⟩)
  cases e with
  | num n => exact Does.goes (Enkel.does_push hc.at hc.at').lift ⟨⟨st, rfl, hk⟩, hm, rfl⟩
  | var x => exact Does.goes (does_place hc (hf x (by simp [Exp.free])) hl) ⟨⟨st, rfl, hk⟩, hm, rfl⟩
  | neg e =>
    obtain ⟨h1, h2, h3⟩ := hc
    refine Does.goes (Enkel.does_push h1.at h1.at').lift ⟨⟨Γ, d + 1, by simp; omega, h2, hf.push, ?_⟩, hm, rfl⟩
    exact ⟨_, .refl, st, rfl, hl, h3, by
      simpa only [show pc + 2 + e.size Γ (d + 1) + 1 = pc + (Exp.neg e).size Γ d by simp only [Exp.size]; omega] using hk⟩
  | op o a b =>
    obtain ⟨h1, h2, h3⟩ := hc
    refine part ⟨Γ, d, hd, h1, hf.sub (by simp +contextual [Exp.free]), _, .refl, Γ, d, hd, h2,
      hf.sub (by simp +contextual [Exp.free]), h3, ?_⟩ rfl rfl ?_
    · simpa [Exp.size, Nat.add_assoc] using hk
    · simp [Exp.next, Conf.weight, Now.weight, Frame.weight, Exp.weight]; omega
  | app f a =>
    obtain ⟨h1, h2, h3⟩ := hc
    refine part ⟨Γ, d, hd, h1, hf.sub (by simp +contextual [Exp.free]), _, .refl, Γ, d, hd, h2,
      hf.sub (by simp +contextual [Exp.free]), h3, ?_⟩ rfl rfl ?_
    · simpa [Exp.size, Nat.add_assoc] using hk
    · simp [Exp.next, Conf.weight, Now.weight, Frame.weight, Exp.weight]; omega
  | print e =>
    obtain ⟨h1, h2⟩ := hc
    refine part ⟨Γ, d, hd, h1, hf, _, .refl, hl, h2, ?_⟩ rfl rfl ?_
    · simpa [Exp.size, Nat.add_assoc] using hk
    · simp [Exp.next, Conf.weight, Now.weight, Frame.weight, Exp.weight]
  | ite c a b =>
    obtain ⟨h1, j, hj, h2, h3, h4, h5⟩ := hc
    have hb : Rest code.toList heap k ⟨j + b.size Γ d, st, fp, fr⟩ := by
      rw [show j + b.size Γ d = pc + (Exp.ite c a b).size Γ d by simp only [Exp.size]; omega]; exact hk
    refine part ⟨Γ, d, hd, h1, hf.sub (by simp +contextual [Exp.free]), _, .refl, Γ, d, j, hd, h2, h3,
      hf.sub (by simp +contextual [Exp.free]), hb.fall (.jmp h4 .refl), h5,
      hf.sub (by simp +contextual [Exp.free]), hb⟩ rfl rfl ?_
    simp [Exp.next, Conf.weight, Now.weight, Frame.weight, Exp.weight]; omega
  | seq a b =>
    obtain ⟨h1, h2, h3⟩ := hc
    refine part ⟨Γ, d, hd, h1, hf.sub (by simp +contextual [Exp.free]), _, .refl, Γ, d, hd, h2, h3,
      hf.sub (by simp +contextual [Exp.free]), ?_⟩ rfl rfl ?_
    · simpa [Exp.size, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk
    · simp [Exp.next, Conf.weight, Now.weight, Frame.weight, Exp.weight]; omega
  | letIn x e b =>
    obtain ⟨h1, h2, h3⟩ := hc
    refine part ⟨Γ, d, hd, h1, hf.sub (by simp +contextual [Exp.free]), _, .refl, Γ, d, hd, h2,
      hf.sub (by simp +contextual [Exp.free]), fun w => ?_⟩ rfl rfl ?_
    · refine Rest.fall (.slide h3 hl .refl) ?_
      simpa [Exp.size, Nat.add_assoc] using hk
    · simp [Exp.next, Conf.weight, Now.weight, Frame.weight, Exp.weight]; omega
  | fn x b =>
    obtain ⟨t, h1, h2⟩ := hc
    obtain ⟨heap', h3, h4, h5⟩ := make_does (room := room) (fr := fr) (out := out) (mem := mem)
      (val := fun y => (look ρ y).value) h0 hl h1 (by simpa [Finds] using hf)
    exact h3.goes ⟨⟨st, by simp [Val.value, hs'], hk.ext h4⟩, hm.push h2 h4 rfl h5, rfl⟩
  | letRec f x b e =>
    obtain ⟨⟨t, h1, h2⟩, j, rfl, h6, h7⟩ := hc
    have hv : (Val.fn funs.size).value = .ref (made + 1) := by simp [Val.value, hs']
    obtain ⟨heap', h3, h4, h5⟩ := make_does (room := room) (fr := fr) (out := out) (mem := mem)
      (val := fun y => (look ((f, .fn funs.size) :: ρ) y).value) h0 hl h1 (by
        intro y hy
        by_cases hy' : f = y
        · subst hy'; simpa [look] using hv
        · have := hf y (by simp only [Exp.free, List.mem_filter, mem_union] at hy ⊢; exact ⟨.inl hy, by simpa using Ne.symm hy'⟩)
          simpa [hy', look, List.lookup, beq_false_of_ne (Ne.symm hy')] using this)
    refine h3.goes ⟨⟨(f, .loc d) :: Γ, d + 1, by simp; omega, h6, ?_, ?_⟩, hm.push h2 h4 rfl h5, rfl⟩
    · have : Finds heap' st fp Γ ρ (e.free.filter (· ≠ f)) := (hf.ext h4).sub (by
        intro y hy
        simp only [Exp.free, List.mem_filter, mem_union] at hy ⊢
        exact ⟨.inr hy.1, hy.2⟩)
      simpa [Exp.next, hv] using this.bind (v := .fn funs.size) hd
    · refine Rest.fall (.slide h7 hl .refl) ?_
      simpa [Exp.next, Exp.size, Nat.add_assoc] using hk.ext h4

theorem give_goes {s : Conf} {m : Mem} {v : Val} {f : Frame} {k : List Frame} (h : Same code.toList s m)
    (hs : s.now = .give v) (hr : s.rest = f :: k) (fits : Fits (fun _ => True) m) :
    Goes code room s m (f.next v s k) := by
  obtain ⟨now, rest, funs, out'⟩ := s
  obtain ⟨pc, st, fp, fr, out, mem, heap, made⟩ := m
  obtain ⟨h, hm, ho⟩ := h
  have ho : out = out' := ho
  subst ho
  cases hs
  cases hr
  obtain ⟨st, rfl, q, hq, h⟩ := h
  suffices g : Goes code room ⟨.give v, f :: k, funs, out⟩ (q.mem v.value ⟨pc, v.value :: st, fp, fr, out, mem, heap, made⟩)
      (f.next v ⟨.give v, f :: k, funs, out⟩ k) by
    rcases hq.does (room := room) (by simpa using h.lt) v.value ⟨pc, v.value :: st, fp, fr, out, mem, heap, made⟩ with rfl | d
    · exact g
    · exact g.after d rfl
  have hb : ∀ r, .ref r ∈ q.st → r < made + 1 := fun r h =>
    Nat.lt_succ_of_le (fits.made r (fits.stack (.ref r) (List.mem_cons_of_mem _ (hq.sub h))))
  clear hq fits
  obtain ⟨pc, st, fp, fr⟩ := q
  simp only [Spot.mem]
  cases f with
  | left o b ρ =>
    obtain ⟨Γ, d, h1, h2, h3, h4, h5⟩ := h
    refine .inr (.inr ⟨⟨⟨Γ, d + 1, by simp only [List.length_cons] at h1 ⊢; omega, h2, h3.push, _, .refl, st, rfl, ?_, h4, h5⟩, hm, rfl⟩, ?_⟩)
    · simp only at h1; simp only; omega
    · simp [Conf.weight, Now.weight, Frame.weight]
  | fn a ρ =>
    obtain ⟨Γ, d, h1, h2, h3, h4, h5⟩ := h
    refine .inr (.inr ⟨⟨⟨Γ, d + 1, by simp only [List.length_cons] at h1 ⊢; omega, h2, h3.push, _, .refl, st, rfl, ?_, h4, h5⟩, hm, rfl⟩, ?_⟩)
    · simp only at h1; simp only; omega
    · simp [Conf.weight, Now.weight, Frame.weight]
  | bind x b ρ =>
    obtain ⟨Γ, d, h1, h2, h3, h4⟩ := h
    refine .inr (.inr ⟨⟨⟨(x, .loc d) :: Γ, d + 1, by simp only [List.length_cons] at h1 ⊢; omega, h2, h3.bind h1, h4 _⟩, hm, rfl⟩, ?_⟩)
    simp [Conf.weight, Now.weight, Frame.weight]
  | right o w =>
    obtain ⟨st, rfl, h1, h2, h3⟩ := h
    refine (does_apply o h2 h1).goes ?_
    simp only [Frame.next]
    cases o.apply w v with
    | error => rfl
    | ok u => exact ⟨⟨st, rfl, h3⟩, hm, rfl⟩
  | neg =>
    obtain ⟨st, rfl, h1, h2, h3⟩ := h
    refine (does_apply (.bin .sub) (v := .num 0) h2 h1).goes ?_
    cases v with
    | fn => rfl
    | num n => exact ⟨⟨st, rfl, h3⟩, hm, rfl⟩
  | test a b ρ =>
    obtain ⟨Γ, d, j, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    refine (does_jz h2.at h2.at' (by simpa using h6.lt) (show fp ≤ st.length from h1 ▸ Nat.le_add_right ..)).goes ?_
    by_cases hv : v = .num 0
    · subst hv
      exact ⟨⟨Γ, d, h1, h6, h7, h8⟩, hm, rfl⟩
    · have hv' : v.value ≠ .num 0 := by simpa using hv
      simp only [Frame.next, hv, hv', ↓reduceIte]
      exact ⟨⟨Γ, d, h1, h3, h4, h5⟩, hm, rfl⟩
  | print =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ((does_dup h2.at h1).trans rfl (does_print h2.tail.at (Nat.le_succ_of_le h1))).goes ?_
    cases v with
    | fn => rfl
    | num n => exact ⟨⟨st, rfl, h3⟩, hm, rfl⟩
  | after b ρ =>
    obtain ⟨Γ, d, h1, h2, h3, h4, h5⟩ := h
    exact (Enkel.does_drop h2.at (show fp ≤ st.length from h1 ▸ Nat.le_add_right ..)).lift.goes ⟨⟨Γ, d, h1, h3, h4, h5⟩, hm, rfl⟩
  | arg f =>
    obtain ⟨st, rfl, h1, h2, h3⟩ := h
    have d1 := (does_over (room := room) (v := v.value) (w := f.value) (fr := fr) (out := out) (mem := mem) (heap := heap)
      (made := made) h2.at h1).trans rfl (Enkel.does_push h2.tail.at h2.tail.at').lift
    have hl : fp ≤ (v.value :: f.value :: st).length := by simp only [List.length_cons]; simp only at h1; omega
    cases f with
    | num n => exact (d1.trans rfl (does_getf_num (i := 0) h2.tail.tail.tail.at hl)).goes rfl
    | fn r =>
      have hr : r < funs.size := by
        have := hb (r + 1) (List.mem_cons_self ..)
        have : made = funs.size := hm.1
        omega
      obtain ⟨t, ⟨h4, h5⟩, h6⟩ := hm.2 r funs[r] (Array.getElem?_eq_getElem hr)
      have d2 := (d1.trans rfl (does_getf (i := 0) h2.tail.tail.tail.at hl h6 (by simp))).trans rfl
        (does_calli (t := t) (n := 2) h2.tail.tail.tail.tail.at h2.tail.tail.tail.tail.at' (by simpa using h4.lt)
          (by simp only [List.length_cons]; simp only at h1; omega))
      refine d2.goes ?_
      simp only [Frame.next, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr, Option.getD_some]
      refine ⟨⟨_, 2, rfl, h4, call_finds h6, ?_⟩, hm, rfl⟩
      exact h3.fall (.ret h5 .refl)

/-- The machine stops when the program stops. -/
theorem halt_goes {s : Conf} {m : Mem} (h : Same code.toList s m) {v : Val} (hs : s.now = .give v)
    (hr : s.rest = []) :
    (∃ m' w, Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .trapped w⟩ ∧ m'.out = m.out ∧ w.spent) ∨
    ∃ m', Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .halted⟩ ∧ m'.out = m.out := by
  obtain ⟨now, rest, funs, out'⟩ := s
  obtain ⟨pc, st, fp, fr, out, mem, heap, made⟩ := m
  obtain ⟨h, hm, ho⟩ := h
  cases hs
  cases hr
  obtain ⟨st, rfl, pc', hq, hh⟩ := h
  have hl : pc' < code.size := by simpa using has_lt hh
  have hl' : pc' + 1 < code.size := by simpa using has_lt hh.tail
  have d := (Enkel.does_drop (room := room) (v := v.value) (st := []) (fp := 0) (fr := []) (out := out) (mem := mem)
    (heap := heap) (made := made) hh.at (Nat.zero_le _)).lift
  have d : Does code room ⟨pc, v.value :: st, fp, fr, out, mem, heap, made⟩ (.ok ⟨pc' + 1, [], 0, [], out, mem, heap, made⟩) := by
    rcases hq.does (room := room) hl v.value ⟨pc, v.value :: st, fp, fr, out, mem, heap, made⟩ with e | g
    · cases e
      exact d
    · exact g.trans rfl d
  rcases d with ⟨m', w, h1, h2, h3⟩ | h1
  · exact .inl ⟨m', w, h1, h2, h3⟩
  · refine .inr ⟨⟨pc' + 1, [], 0, [], out, mem, heap, made⟩, Far.after h1.reach ⟨_, ?_, .refl⟩, rfl⟩
    show Grow.next _ = _
    simp [Grow.next, cycle, word, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, set, StateT.set, Op.exec, Nat.ne_of_lt hl', hh.tail.at, throw, throwThe,
      MonadExceptOf.throw, StateT.lift]

end

/-! ## From the program to the machine -/

section
variable {p : Exp} {room : Mem → Nat → Bool}

/-- The machine has stopped because the stack, the calls or the blocks took more room than there is. -/
def Full (m : Grow.State code room c) : Prop := ∃ w, m.status = .trapped w ∧ w.spent

/-- The machine has printed the same as the program, and is running, or has stopped for the same reason. -/
def Alike (s : State p) (m : Grow.State code room c) : Prop :=
  m.status = s.status ∧ m.mem.out = s.conf.out

/-- The machine is where the program is, and every reference is to a block that has been made. -/
structure Holds (s : State p) (m : Mem) : Prop where
  same : Same p.compile.toList s.conf m
  fits : Fits (fun _ => True) m

theorem far_fits {m m' : Grow.State code room true} (h : Fits (fun _ => True) m.mem) (r : Reach m m') :
    Fits (fun _ => True) m'.mem :=
  r.keeps (I := fun m => Fits (fun _ => True) m.mem)
    (fun hn h => next_fits (fun _ _ => trivial) (fun _ _ => trivial) h hn) h

variable (room) in
/-- What the machine does when the program goes from `s` to `s'`. -/
def Follows (s s' : State p) (m : Mem) : Prop :=
    (∃ m', Far (⟨m, .running⟩ : Grow.State p.compile room true) m' ∧ m'.mem.out = m.out ∧ Full m') ∨
    (∃ m', Far (⟨m, .running⟩ : Grow.State p.compile room true) m' ∧ Alike s' m' ∧
      (s'.status = .running → Holds s' m'.mem)) ∨
    s'.status = .running ∧ Holds s' m ∧ s'.conf.weight < s.conf.weight

theorem step_goes {s s' : State p} {m : Mem} (h : Holds s m) (hs : Lambda.next s = some s') : Follows room s s' m := by
  obtain ⟨h, fits⟩ := h
  have ho := h.out
  have from_goes {c : Conf} (g : Goes p.compile room s.conf m (.ok c)) (e : s' = ⟨c, .running⟩) :
      Follows room s s' m := by
    subst e
    rcases g with ⟨m', w, h1, h2, h3⟩ | ⟨m', h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨_, h1, h2, w, rfl, h3⟩
    · exact .inr (.inl ⟨_, h1, ⟨rfl, h2.out⟩, fun _ => ⟨h2, far_fits (m := ⟨m, .running⟩) fits h1.reach⟩⟩)
    · exact .inr (.inr ⟨rfl, ⟨h1, fits⟩, h2⟩)
  obtain ⟨s, status⟩ := s
  unfold Lambda.next at hs
  split at hs
  · split at hs
    · next h1 => exact from_goes (eval_goes h h1 fits) (Option.some.inj hs).symm
    · next h1 h2 =>
      cases hs
      rcases halt_goes (room := room) h h1 h2 with ⟨m', w, h3, h4, h5⟩ | ⟨m', h3, h4⟩
      · exact .inl ⟨_, h3, h4, w, rfl, h5⟩
      · exact .inr (.inl ⟨_, h3, ⟨rfl, h4.trans ho⟩, nofun⟩)
    · next h1 h2 =>
      have g := give_goes (room := room) h h1 h2 fits
      split at hs
      · next h2 => rw [h2] at g; exact from_goes g (Option.some.inj hs).symm
      · next w h2 =>
        rw [h2] at g
        cases hs
        rcases g with ⟨m', w, h1, h2, h3⟩ | ⟨m', h1, h2⟩
        · exact .inl ⟨_, h1, h2, w, rfl, h3⟩
        · exact .inr (.inl ⟨_, h1, ⟨rfl, h2.trans ho⟩, nofun⟩)
  · cases hs

theorem same_start (ok : p.Ok) : Holds (start p) {} := by
  obtain ⟨h1, h2⟩ := p.compile_stands
  refine ⟨⟨⟨[], 0, rfl, h1, ?_, _, .refl, by simpa using h2⟩, ⟨rfl, fun r c h => by simp [start] at h⟩, rfl⟩,
    start_fits (code := p.compile) (room := fun _ _ => true) (c := true)⟩
  intro x hx
  rw [show p.free = [] from ok] at hx
  cases hx

/-- A step prints at most one thing. -/
theorem next_out {s s' : State p} (hs : Lambda.next s = some s') :
    s'.conf.out = s.conf.out ∨ ∃ x, s'.conf.out = x :: s.conf.out := by
  unfold Lambda.next at hs
  split at hs
  · split at hs
    · next e _ _ => cases hs; cases e <;> exact .inl rfl
    · cases hs; exact .inl rfl
    · split at hs
      · next f _ _ _ _ _ h =>
        cases hs
        cases f with
        | right o w =>
          simp only [Frame.next] at h
          cases h' : o.apply w _ with
          | error => rw [h'] at h; cases h
          | ok => rw [h'] at h; cases h; exact .inl rfl
        | neg | print | arg => simp only [Frame.next] at h; split at h <;> cases h <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
        | _ => cases h; exact .inl rfl
      · cases hs; exact .inl rfl
  · cases hs

theorem Steps.out {s s' : State p} (r : Reach s s') : s.conf.out <:+ s'.conf.out :=
  r.keeps (I := fun x => s.conf.out <:+ x.conf.out) (fun h i => by
    rcases next_out h with h | ⟨x, h⟩ <;> rw [h]
    · exact i
    · exact i.trans (List.suffix_cons ..)) (List.suffix_refl _)

/-- What the program does, the machine does too, unless it is full first. Then it has printed the
beginning of what the program prints. -/
theorem compile_forward (ok : p.Ok) {s : State p} (r : Reach (start p) s) :
    ∃ m, Reach (Grow.start p.compile room true) m ∧ (Alike s m ∨ Full m ∧ m.mem.out <:+ s.conf.out) := by
  have key := r.keeps (I := fun s => ∃ m, Reach (Grow.start p.compile room true) m ∧
      (Alike s m ∧ (s.status = .running → Holds s m.mem) ∨ Full m ∧ m.mem.out <:+ s.conf.out)) ?_
    ⟨_, .refl, .inl ⟨⟨rfl, rfl⟩, fun _ => same_start ok⟩⟩
  · obtain ⟨m, h, h'⟩ := key
    exact ⟨m, h, h'.imp And.left id⟩
  · rintro s s' hs ⟨⟨m, st⟩, hr, h⟩
    rcases h with ⟨⟨h1, h2⟩, h⟩ | ⟨h1, h2⟩
    · have hrun : s.status = .running := Classical.byContradiction fun h => Language.final_stops h hs
      simp only [hrun] at h1
      subst h1
      rcases step_goes (room := room) (h hrun) hs with ⟨m', g1, g2, g3⟩ | ⟨m', g1, g2, g3⟩ | ⟨g1, g2, g3⟩
      · exact ⟨m', hr.trans g1.reach, .inr ⟨g3, g2 ▸ h2 ▸ Steps.out (.step hs .refl)⟩⟩
      · exact ⟨m', hr.trans g1.reach, .inl ⟨g2, g3⟩⟩
      · exact ⟨_, hr, .inl ⟨⟨g1.symm, g2.same.out⟩, fun _ => g2⟩⟩
    · exact ⟨_, hr, .inr ⟨h1, h2.trans (Steps.out (.step hs .refl))⟩⟩

/-! ## From the machine to the program -/

/-- What the machine does, the program does too: it prints the same, and if the machine stops, the
program stops for the same reason, unless the machine is full. -/
theorem compile_backward (ok : p.Ok)
    {m : Grow.State p.compile room true}
    (r : Reach (Grow.start p.compile room true) m) :
    ∃ s, Reach (start p) s ∧ m.mem.out = s.conf.out ∧
      (m.status = .running ∨ m.status = s.status ∨ Full m) := by
  obtain ⟨n, r⟩ := r
  suffices ∀ n w (s : State p) m₀, Steps n (⟨m₀, .running⟩ : Grow.State p.compile room true) m → s.status = .running →
      Holds s m₀ → s.conf.weight = w →
      ∃ s', Reach s s' ∧ m.mem.out = s'.conf.out ∧ (m.status = .running ∨ m.status = s'.status ∨ Full m) from
    this n _ _ _ r rfl (same_start ok) rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
  intro w
  induction w using Nat.strongRecOn with
  | ind w ihw =>
  intro s m₀ r hs h hw
  obtain ⟨s', hn⟩ : ∃ s', Lambda.next s = some s' := by
    unfold Lambda.next
    rw [hs]
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩
  have running {a b : Grow.State p.compile room true} (h : Language.Step a b) : a.status = .running :=
    Classical.byContradiction fun h' => Language.final_stops h' h
  rcases step_goes (room := room) h hn with ⟨m', ⟨c, g1, k, g2⟩, g3, g4⟩ | ⟨m', ⟨c, g1, k, g2⟩, g3, g4⟩ | ⟨g1, g2, g3⟩
  · refine ⟨s, .refl, ?_⟩
    rcases r.split (.cons g1 g2) with ⟨_, r'⟩ | ⟨_, d, h1, h2⟩
    · cases hk : n - (k + 1) with
      | zero => rw [hk] at r'; cases r'; exact ⟨g3.trans h.same.out, .inr (.inr g4)⟩
      | succ =>
        rw [hk] at r'
        cases r' with
        | cons h _ => obtain ⟨w, hw, _⟩ := g4; cases hw.symm.trans (running h)
    · refine ⟨?_, .inl (running h1)⟩
      have h3 := Enkel.machine_outs ⟨_, r⟩
      have h4 := Enkel.machine_outs (.step h1 h2)
      rw [g3] at h4
      exact (h4.eq_of_length_le h3.length_le).trans h.same.out
  · rcases r.split (.cons g1 g2) with ⟨hk, r'⟩ | ⟨_, d, h1, h2⟩
    · by_cases hs' : s'.status = .running
      · obtain ⟨m', st⟩ := m'
        have := g3.1
        simp only [hs'] at this
        subst this
        obtain ⟨s'', h1, h2⟩ := ihn _ (by omega) _ s' m' r' hs' (g4 hs') rfl
        exact ⟨s'', .step hn h1, h2⟩
      · refine ⟨s', .step hn .refl, ?_⟩
        cases hk : n - (k + 1) with
        | zero => rw [hk] at r'; cases r'; exact ⟨g3.2, .inr (.inl g3.1)⟩
        | succ =>
          rw [hk] at r'
          cases r' with
          | cons h _ => exact absurd (g3.1.symm.trans (running h)) hs'
    · have h3 := Enkel.machine_outs ⟨_, r⟩
      have h4 := Enkel.machine_outs (.step h1 h2)
      have h5 := h.same.out
      simp only at h3
      rw [g3.2] at h4
      rw [h5] at h3
      rcases next_out hn with e | ⟨x, e⟩
      · rw [e] at h4
        exact ⟨s, .refl, h4.eq_of_length_le h3.length_le, .inl (running h1)⟩
      · rcases List.suffix_cons_iff.mp (e ▸ h4) with h4 | h4
        · exact ⟨s', .step hn .refl, h4.trans e.symm, .inl (running h1)⟩
        · exact ⟨s, .refl, h4.eq_of_length_le h3.length_le, .inl (running h1)⟩
  · obtain ⟨s'', h1, h2⟩ := ihw _ (hw ▸ g3) s' m₀ r g1 g2 rfl
    exact ⟨s'', .step hn h1, h2⟩

/-! ## Why a program can trap -/

theorem apply_why {o : Oper} {v u : Val} (h : o.apply v u = .error w) : w = .zero ∨ w = .notNumber := by
  unfold Oper.apply at h
  split at h
  · next o a b =>
    cases h' : o.eval a b with
    | ok => rw [h'] at h; cases h
    | error =>
      rw [h'] at h
      cases h
      cases o <;> simp only [BinOp.eval] at h' <;> repeat' split at h'
      all_goals cases h' <;> simp
  all_goals cases h <;> simp

/-- A program can only trap by dividing by zero, by counting with a function, by printing one, or by calling
a number. -/
theorem trap_why {s : State p} (r : Reach (start p) s)
    (hs : s.status = .trapped w) :
    w = .zero ∨ w = .notNumber ∨ w = .notReference := by
  refine r.keeps (I := fun s => ∀ w, s.status = .trapped w → w = .zero ∨ w = .notNumber ∨ w = .notReference)
    ?_ nofun w hs
  intro s s' hn _ w hw
  change Lambda.next s = some s' at hn
  unfold Lambda.next at hn
  split at hn
  · split at hn
    · cases hn; cases hw
    · cases hn; cases hw
    · split at hn
      · cases hn; cases hw
      · next f _ _ _ _ w' h =>
        cases hn
        cases hw
        cases f with
        | right o u =>
          simp only [Frame.next] at h
          cases h' : o.apply u _ with
          | ok => rw [h'] at h; cases h
          | error =>
            rw [h'] at h
            cases h
            rcases apply_why h' with h | h <;> simp [h]
        | neg | print | arg => simp only [Frame.next] at h; split at h <;> cases h <;> simp
        | _ => cases h
  · cases hn

end

end Proof.Lambda
