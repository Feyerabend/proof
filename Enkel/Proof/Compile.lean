import Enkel.Proof.Language
import Grow.Proof.Verifier

/-!
# The code of an enkel program does what the program does

The machine follows the program step by step. It prints the same, it stops when the program stops, and
for the same reason. There is one difference: the machine has room for 256 values and 256 calls, and the
language says nothing of that. So the machine may trap because it is full, and then it has printed what
the program had printed when it came that far.

* `compile_forward`: whatever the program does, the machine does too, or it is full before that.
* `compile_backward`: whatever the machine does, the program does too, unless the machine is full.
* `unchecked_forward`, `unchecked_backward`: the same for the machine without checks, if the verifier
  accepts the code. `Verifier.lean` shows that it does.
-/

namespace Proof

/-- At least one step leads from `a` to `b`. -/
def Far {S : Type u} [Language S] (a b : S) : Prop := ∃ c, Language.Step a c ∧ Reach c b

namespace Far
variable {S : Type u} [Language S] {a b c : S}

theorem reach : Far a b → Reach a b := fun ⟨_, s, r⟩ => .step s r

theorem trans (h : Far a b) (r : Reach b c) : Far a c := h.imp fun _ h => ⟨h.1, h.2.trans r⟩

theorem after (r : Reach a b) (h : Far b c) : Far a c := by
  obtain ⟨_, r⟩ := r
  cases r with
  | refl => exact h
  | cons s r => exact ⟨_, s, Reach.trans ⟨_, r⟩ h.reach⟩

end Far

end Proof

namespace Proof.Grow

/-- The machine is full. -/
def Why.full : Why → Bool
  | .overflow | .frames => true
  | _ => false

end Proof.Grow

namespace Proof.Enkel
open Std Grow

/-! ## What the machine does with the code of an expression -/

section
variable {code : Array Int} {room : Mem → Nat → Bool}

variable (code room) in
/-- From `m`, the machine comes to `r`, or traps for the reason in `r`, or is full. It prints nothing
before it traps. -/
def Does (m : Mem) (r : Except Why Mem) : Prop :=
  (∃ m' w, Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .trapped w⟩ ∧ m'.out = m.out ∧ w.full) ∨
  match r with
  | .ok m' => Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .running⟩
  | .error w => ∃ m', Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .trapped w⟩ ∧ m'.out = m.out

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

theorem Does.bind {m : Mem} {x : Except Why α} {f : α → Mem} {g : α → Except Why Mem}
    (h : Does code room m (x.map f)) (e : ∀ v, (f v).out = m.out)
    (h' : ∀ v, Does code room (f v) (g v)) : Does code room m (x >>= g) := by
  cases x with
  | error => exact h
  | ok v => exact h.trans (e v) (h' v)

@[simp] theorem ofCode_code (o : Op) : Op.ofCode o.code = some o := by cases o <;> rfl

/-- What the machine does when it comes to an instruction. -/
theorem next_op {m : Mem} {o : Op} (h : code[m.pc]? = some o.code) :
    Grow.next (⟨m, .running⟩ : Grow.State code room true) = match o.exec code room true { m with pc := m.pc + 1 } with
      | .ok (_, m') => some ⟨m', .running⟩
      | .error .halt => some ⟨m, .halted⟩
      | .error (.trap w) => some ⟨m, .trapped w⟩
      | .error .undefined => none := by
  have hs : m.pc ≠ code.size := by have := (Array.getElem?_eq_some_iff.mp h).1; omega
  have hc : cycle code room true m = o.exec code room true { m with pc := m.pc + 1 } := by
    simp [cycle, word, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, hs, h, set, StateT.set]
  rw [← hc]; rfl

/-- One instruction. -/
theorem does_op {m : Mem} {o : Op} (h : code[m.pc]? = some o.code)
    (e : Ends (fun s => ∃ w, s = .trap w ∧ (w.full ∨ r = .error w)) (o.exec code room true)
      { m with pc := m.pc + 1 } fun _ m' => r = .ok m') : Does code room m r := by
  have hn := next_op (room := room) h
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
  simp only [Op.exec, binary, divide, operand, location, check, ends_bind, ends_word, ends_address, ends_push,
    ends_pop, ends_place, ends_number, ends_get, ends_set, ends_ite, ends_trap, ends_pure, ends_modify]))

theorem does_push (h : code[pc]? = some Op.push.code) (h' : code[pc + 1]? = some n) :
    Does code room ⟨pc, st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨pc + 2, .num n :: st, fp, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  simp [h', Why.full]

theorem does_bin (h : code[pc]? = some (BinOp.op o).code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, .num b :: .num a :: st, fp, fr, out, mem, heap, made⟩
      ((o.eval a b).map fun v => ⟨pc + 1, .num v :: st, fp, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  cases o <;> simp only [BinOp.op] <;> work <;> simp [Why.full, BinOp.eval, Except.map]
  case div | mod => by_cases hb : b = 0 <;> simp [hb] <;> omega
  all_goals omega

theorem does_lt (h : code[pc]? = some Op.lt.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, .num b :: .num a :: st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨pc + 1, .num (bit (a < b)) :: st, fp, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  simp [Why.full]; omega

theorem does_eq (h : code[pc]? = some Op.eq.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, .num b :: .num a :: st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨pc + 1, .num (bit (a = b)) :: st, fp, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  simp [Why.full]; omega

theorem does_swap (h : code[pc]? = some Op.swap.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, .num b :: .num a :: st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨pc + 1, .num a :: .num b :: st, fp, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  simp [Why.full]; omega

/-- The memory of the machine has the numbers of the program. -/
def Holds (mem : TreeMap Nat Value) (μ : Memory) : Prop := ∀ a, mem.getD a (.num 0) = .num (μ.getD a 0)

theorem does_loadm (hm : Holds mem μ) (h : code[pc]? = some Op.loadm.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, .num a :: st, fp, fr, out, mem, heap, made⟩
      ((fetch μ a).map fun v => ⟨pc + 1, .num v :: st, fp, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  unfold fetch
  split <;> simp_all [Why.full, Except.map, hm _] <;> omega

/-- The stack in a call with the local variables `ls`, above what the callers have. -/
def frame (ls : List Int) (below : List Value) : List Value := (ls.map .num).reverse ++ below

@[simp] theorem length_frame : (frame ls below).length = ls.length + below.length := by simp [frame]

theorem frame_get {ls : List Int} {ts below : List Value} (hk : k < ls.length) :
    (ts ++ frame ls below).getD ((ts ++ frame ls below).length - 1 - (below.length + k)) (.num 0) =
      .num (ls.getD k 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), frame,
    List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by simp; omega)]
  simp only [List.length_append, List.length_reverse, List.length_map, List.getElem?_map]
  rw [show ls.length - 1 - (ts.length + (ls.length + below.length) - 1 - (below.length + k) - ts.length) = k by
    omega]
  simp [hk]

theorem frame_set {ls : List Int} {below : List Value} (hk : k < ls.length) :
    (frame ls below).set ((frame ls below).length - 1 - (below.length + k)) (.num v) =
      frame (ls.set k v) below := by
  apply List.ext_getElem?
  intro j
  simp only [frame, List.length_append, List.length_reverse, List.length_map]
  rw [List.set_append_left _ _ (by simp; omega)]
  by_cases hj : j < ls.length
  · rw [List.getElem?_append_left (by simpa using hj), List.getElem?_append_left (by simpa using hj),
      List.getElem?_reverse (by simpa using hj), List.getElem?_set, List.getElem?_map, List.getElem?_set,
      List.getElem?_reverse (by simpa using hj), List.getElem?_map]
    simp only [List.length_map, List.length_set, List.length_reverse]
    split <;> split <;> first | rfl | omega | (rw [ite_eq_left (by omega)]; rfl) | (rw [ite_eq_right (by omega)])
  · rw [List.getElem?_append_right (by simpa using hj), List.getElem?_append_right (by simpa using hj)]
    simp

theorem does_load {k : Nat} {ls : List Int} {ts below : List Value} (h : code[pc]? = some Op.load.code)
    (h' : code[pc + 1]? = some (k : Int)) (hk : k < ls.length) :
    Does code room ⟨pc, ts ++ frame ls below, below.length, fr, out, mem, heap, made⟩
      (.ok ⟨pc + 2, .num (ls.getD k 0) :: (ts ++ frame ls below), below.length, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  simp only [h', Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true]
  refine ⟨fun _ _ => ⟨fun _ => ?_, fun _ => ⟨_, rfl, .inl rfl⟩⟩, fun h => ?_⟩
  · rw [show ((below.length : Int) + (k : Int)).toNat = below.length + k by omega, frame_get hk]
  · simp at h; omega

theorem does_store {k : Nat} {ls : List Int} {below : List Value} (h : code[pc]? = some Op.store.code)
    (h' : code[pc + 1]? = some (k : Int)) (hk : k < ls.length) :
    Does code room ⟨pc, .num v :: frame ls below, below.length, fr, out, mem, heap, made⟩
      (.ok ⟨pc + 2, frame (ls.set k v) below, below.length, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  simp only [h', Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true]
  refine ⟨fun v' s hs hl => ?_, fun h => ?_⟩
  · cases hs
    refine ⟨fun _ _ => ?_, fun h => ?_⟩
    · rw [show ((below.length : Int) + (k : Int)).toNat = below.length + k by omega, frame_set hk]
    · simp at h; omega
  · simp at h; omega

variable {l : List Int} {ls : List Int} {μ : Memory} {ts below : List Value}

theorem Has.at {code : Array Int} (h : Has code.toList i (x :: is)) : code[i]? = some x := by
  simpa using h.head

theorem Has.at' {code : Array Int} (h : Has code.toList i (x :: y :: is)) : code[i + 1]? = some y :=
  h.tail.at

theorem does_rel (o : Rel) (h : Has code.toList pc o.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, .num b :: .num a :: st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨pc + o.size, .num (bit (o.holds a b)) :: st, fp, fr, out, mem, heap, made⟩) := by
  have flip {p : Bool} : bit (decide ((Value.num (bit p)) = .num 0) ) = bit (!p) := by cases p <;> rfl
  have not {i} {p : Bool} (h : Has code.toList i [Op.push.code, 0, Op.eq.code]) :
      Does code room ⟨i, .num (bit p) :: st, fp, fr, out, mem, heap, made⟩
        (.ok ⟨i + 3, .num (bit !p) :: st, fp, fr, out, mem, heap, made⟩) := by
    have := (does_push (room := room) (st := .num (bit p) :: st) (fp := fp) (fr := fr) (out := out) (mem := mem)
      (heap := heap) (made := made) h.at h.at').trans rfl (does_eq h.tail.tail.at hf)
    simpa [bit] using this
  cases o with
  | eq => simpa [Rel.holds, Rel.size, Nat.add_assoc] using does_eq h.at hf
  | lt => simpa [Rel.holds, Rel.size, Nat.add_assoc] using does_lt h.at hf
  | gt => simpa [Rel.holds, Rel.size, Nat.add_assoc] using (does_swap h.at hf).trans rfl (does_lt h.tail.at hf)
  | ne => simpa [Rel.holds, Rel.size, Nat.add_assoc] using (does_eq h.at hf).trans rfl (not h.tail)
  | ge => simpa [Rel.holds, Rel.size, Nat.add_assoc, ← decide_not] using (does_lt (a := a) (b := b) h.at hf).trans rfl (not h.tail)
  | le =>
    simpa [Rel.holds, Rel.size, Nat.add_assoc, ← decide_not] using ((does_swap (a := a) (b := b) h.at hf).trans rfl (does_lt h.tail.at hf)).trans rfl (not h.tail.tail)

theorem Does.at {m m' m'' : Mem} (e : m' = m'') (h : Does code room m (.ok m')) : Does code room m (.ok m'') :=
  e ▸ h

theorem Exp.does (hm : Holds mem μ) (e : Exp) (hk : e.ok ls.length) {pc : Nat} {ts : List Value}
    (h : Has code.toList pc e.code) :
    Does code room ⟨pc, ts ++ frame ls below, below.length, fr, out, mem, heap, made⟩
      ((e.eval ls μ).map fun v =>
        ⟨pc + e.size, .num v :: (ts ++ frame ls below), below.length, fr, out, mem, heap, made⟩) := by
  have hl {ts : List Value} : below.length ≤ (ts ++ frame ls below).length := by simp; omega
  induction e generalizing pc ts with
  | num n => exact does_push h.at h.at'
  | loc k => exact does_load h.at h.at' (by simpa [ok] using hk)
  | mem a => exact (does_push h.at h.at').trans rfl (does_loadm hm h.tail.tail.at hl)
  | elt a i ih =>
    have h1 := h.left.right (n := 2) rfl
    have h2 := (h.right (n := i.size + 2) (by simp)).to (j := pc + 2 + i.size) (by omega)
    have r := (does_push (room := room) h.left.left.at h.left.left.at').trans rfl
      (Does.bind (g := fun v => (fetch μ (wrap (a + v))).map _)
        (ih (by simpa [ok] using hk) (ts := .num a :: ts) h1) (fun _ => rfl)
        fun v => (does_bin (o := .add) h2.at hl).trans rfl
          (does_loadm hm h2.at' hl))
    simp only [eval, size, show pc + (i.size + 4) = pc + 2 + i.size + 1 + 1 by omega]
    cases hi : i.eval ls μ with
    | error => simpa [hi, bind, Except.bind, Except.map] using r
    | ok v => simpa [hi, bind, Except.bind] using r
  | neg e ih =>
    have h1 := h.left.right (n := 2) rfl
    have h2 := (h.right (n := e.size + 2) (by simp)).to (j := pc + 2 + e.size) (by omega)
    have r := (does_push (room := room) h.left.left.at h.left.left.at').trans rfl
      (Does.bind (g := fun v => .ok _)
        (ih (by simpa [ok] using hk) (ts := .num 0 :: ts) h1) (fun _ => rfl)
        fun v => (does_bin (o := .sub) h2.at hl))
    simp only [eval, size, show pc + (e.size + 3) = pc + 2 + e.size + 1 by omega]
    cases hi : e.eval ls μ with
    | error => simpa [hi, bind, Except.bind, Except.map] using r
    | ok v => simpa [hi, bind, Except.bind, Except.map, pure, Except.pure] using r
  | bin o a b iha ihb =>
    simp only [ok, Bool.and_eq_true] at hk
    have h2 := h.right (n := a.size + b.size) (by simp)
    have r := Does.bind (room := room) (iha hk.1 (ts := ts) h.left.left) (fun _ => rfl) fun x =>
      Does.bind (ihb hk.2 (ts := .num x :: ts) (h.left.right (by simp))) (fun _ => rfl) fun y =>
        does_bin (a := x) (b := y) (o := o) (by simpa [Nat.add_assoc] using h2.at) (hl (ts := ts))
    simp only [eval]
    cases ha : a.eval ls μ with
    | error => simpa [ha, bind, Except.bind, Except.map] using r
    | ok x =>
      cases hb : b.eval ls μ with
      | error => simpa [ha, hb, bind, Except.bind, Except.map] using r
      | ok y => simpa [ha, hb, bind, Except.bind, size, Nat.add_assoc] using r
  | rel o a b iha ihb =>
    simp only [ok, Bool.and_eq_true] at hk
    have h2 := h.right (n := a.size + b.size) (by simp)
    have r := Does.bind (room := room) (iha hk.1 (ts := ts) h.left.left) (fun _ => rfl) fun x =>
      Does.bind (ihb hk.2 (ts := .num x :: ts) (h.left.right (by simp))) (fun _ => rfl) fun y =>
        does_rel (a := x) (b := y) o (by simpa [Nat.add_assoc] using h2) (hl (ts := ts))
    simp only [eval]
    cases ha : a.eval ls μ with
    | error => simpa [ha, bind, Except.bind, Except.map] using r
    | ok x =>
      cases hb : b.eval ls μ with
      | error => simpa [ha, hb, bind, Except.bind, Except.map] using r
      | ok y =>
        simpa [ha, hb, bind, Except.bind, Except.map, pure, Except.pure, size, Nat.add_assoc] using r

/-! ## The other instructions -/

theorem does_print (h : code[pc]? = some Op.print.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, .num a :: st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨pc + 1, st, fp, fr, .number a :: out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  simp; omega

theorem does_emit (h : code[pc]? = some Op.emit.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, .num a :: st, fp, fr, out, mem, heap, made⟩
      (if 0 ≤ a ∧ a ≤ 255 then .ok ⟨pc + 1, st, fp, fr, .byte (.ofNat a.toNat) :: out, mem, heap, made⟩
        else .error .notCharacter) := by
  refine does_op h ?_
  work
  split <;> simp_all <;> omega

theorem does_storem (h : code[pc]? = some Op.storem.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, .num v :: .num a :: st, fp, fr, out, mem, heap, made⟩
      (if 0 ≤ a ∧ a < memorySize then
          .ok ⟨pc + 1, st, fp, fr, out, mem.insert a.toNat (.num v), heap, made⟩
        else .error .noAddress) := by
  refine does_op h ?_
  work
  split <;> simp_all <;> omega

theorem does_drop {v : Value} (h : code[pc]? = some Op.drop.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, v :: st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨pc + 1, st, fp, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  simp; omega

theorem does_jmp {t : Nat} (h : code[pc]? = some Op.jmp.code) (h' : code[pc + 1]? = some (t : Int))
    (ht : t < code.size) :
    Does code room ⟨pc, st, fp, fr, out, mem, heap, made⟩ (.ok ⟨t, st, fp, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  simp [h', ht, Why.full]

theorem does_jz {t : Nat} (h : code[pc]? = some Op.jz.code) (h' : code[pc + 1]? = some (t : Int))
    (ht : t < code.size) (hf : fp ≤ st.length) :
    Does code room ⟨pc, .num v :: st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨if v = 0 then t else pc + 2, st, fp, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  by_cases hv : v = 0 <;> simp [h', ht, hv, Why.full] <;> omega

theorem does_call {t n : Nat} (h : code[pc]? = some Op.call.code) (h' : code[pc + 1]? = some (t : Int))
    (h'' : code[pc + 2]? = some (n : Int)) (ht : t < code.size) (hf : fp + n ≤ st.length) :
    Does code room ⟨pc, st, fp, fr, out, mem, heap, made⟩
      (.ok ⟨t, st, st.length - n, (pc + 3, fp) :: fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  work
  simp [enter, check, h', h'', ht, Why.full]
  omega

theorem does_ret {v : Value} (h : code[pc]? = some Op.ret.code) (hf : fp ≤ st.length) :
    Does code room ⟨pc, v :: st, fp, (i, f) :: fr, out, mem, heap, made⟩
      (.ok ⟨i, v :: st.drop (st.length - fp), f, fr, out, mem, heap, made⟩) := by
  refine does_op h ?_
  simp only [Op.exec, ends_bind, ends_get, ends_pop, ends_ite, ends_throw, ends_set, ends_push]
  simp [Why.full]
  omega

theorem Holds.insert (hm : Holds mem μ) : Holds (mem.insert a (.num v)) (μ.insert a v) := by
  intro b
  simp only [TreeMap.getD_insert]
  split
  · rfl
  · exact hm b

/-- The arguments of a call. `g` is what comes after. -/
theorem all_does {r : List Int → Except Why Mem} (hm : Holds mem μ) (es : List Exp)
    (hk : es.all (·.ok ls.length)) {pc : Nat} {ts : List Value} (h : Has code.toList pc (codeAll es))
    (h' : ∀ vs, vs.length = es.length → Does code room
      ⟨pc + sizeAll es, frame vs (ts ++ frame ls below), below.length, fr, out, mem, heap, made⟩ (r vs)) :
    Does code room ⟨pc, ts ++ frame ls below, below.length, fr, out, mem, heap, made⟩
      (evalAll ls μ es >>= r) := by
  induction es generalizing pc ts r with
  | nil => exact h' [] rfl
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hk
    simp only [codeAll, List.map_cons, List.flatten_cons] at h
    have := Does.bind (room := room) (Exp.does (ts := ts) (fr := fr) (out := out) (heap := heap) (made := made)
        (below := below) hm e hk.1 h.left) (fun _ => rfl) fun v =>
      ih (r := fun vs => r (v :: vs)) hk.2 (ts := .num v :: ts) (h.right (by simp)) fun vs hv => by
        simpa [frame, sizeAll, Nat.add_assoc] using h' (v :: vs) (by simp [hv])
    simpa [evalAll, bind_assoc] using this

/-- The local variables of a procedure. -/
theorem zeros_does {m : Mem} (n : Nat) {i : Nat} (h : Has code.toList i (zeros n))
    (d : Does code room m (.ok ⟨i, st, fp, fr, out, mem, heap, made⟩)) (e : out = m.out) :
    Does code room m (.ok ⟨i + 2 * n, List.replicate n (.num 0) ++ st, fp, fr, out, mem, heap, made⟩) := by
  induction n generalizing i st with
  | zero => exact d
  | succ n ih =>
    have h : Has code.toList i ([Op.push.code, 0] ++ zeros n) := by simpa [zeros, List.replicate_succ] using h
    have := ih (h.right (n := 2) rfl) (d.trans e (does_push h.left.at h.left.at'))
    rwa [show i + 2 + 2 * n = i + 2 * (n + 1) by omega,
      show List.replicate n (Value.num 0) ++ .num 0 :: st = List.replicate (n + 1) (.num 0) ++ st by
        simp [List.replicate_succ']] at this

end

/-! ## Where the machine is in the program -/

section

variable {code : Array Int} {room : Mem → Nat → Bool}

/-- Only jumps lead from `i` to `j`. -/
inductive Jumps (l : List Int) (j : Nat) : Nat → Prop
  | here : Jumps l j j
  | jump {t : Nat} : Has l i [Op.jmp.code, ↑t] → Jumps l j t → Jumps l j i

/-- The code at `i` does what is left to do in the call, which has `n` local variables. -/
inductive Cont (p : Program) (l : List Int) (main : Bool) (n : Nat) : Nat → List Item → Prop
  | done : Jumps l j i → Has l j (finish main) → Cont p l main n i []
  | run : Jumps l j i → Has l j (s.code p.pos main j) → s.ok p n → Cont p l main n (j + s.size main) k →
      Cont p l main n i (.run s :: k)
  | test {top : Nat} : Jumps l j i → Has l j (c.code ++ [Op.push.code, 0, Op.eq.code, Op.jz.code, ↑top]) →
      Has l top (s.code p.pos main top) → j = top + s.size main → c.ok n → s.ok p n →
      Cont p l main n (j + c.size + 5) k → Cont p l main n i (.test s c :: k)

theorem Jumps.lt (h : Jumps code.toList j i) (hj : j < code.size) : i < code.size := by
  cases h with
  | here => exact hj
  | jump h _ => exact (Array.getElem?_eq_some_iff.mp h.at).1

theorem Jumps.reach {st : List Value} {fp : Nat} {fr : List (Nat × Nat)} {out : List Out} {mem : TreeMap Nat Value}
    {heap : TreeMap Nat (Array Value)} {made : Nat} (h : Jumps code.toList j i) (hj : j < code.size) :
    Reach (⟨⟨i, st, fp, fr, out, mem, heap, made⟩, .running⟩ : Grow.State code room true)
      ⟨⟨j, st, fp, fr, out, mem, heap, made⟩, .running⟩ := by
  induction h with
  | here => exact .refl
  | jump h h' ih =>
    have ht := h'.lt hj
    refine Reach.step ?_ ih
    have hs : code.size ≠ _ := Nat.ne_of_gt (Array.getElem?_eq_some_iff.mp h.at).1
    show Grow.next _ = _
    simp [Grow.next, cycle, word, operand, address, check, bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, set, StateT.set, Op.exec, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, hs.symm, h.at, h.at', ht]

variable {p : Program}

theorem Cont.lt {main : Bool} {n : Nat} (h : Cont p code.toList main n i k) : i < code.size := by
  have key {j x xs} (h : Has code.toList j (x :: xs)) : j < code.size := (Array.getElem?_eq_some_iff.mp h.at).1
  induction h with
  | done h h' => cases main <;> exact h.lt (key h')
  | run h _ _ _ ih => exact h.lt (by omega)
  | test h _ _ _ _ _ _ ih => exact h.lt (by omega)

theorem Cont.jump {main : Bool} {n : Nat} {t : Nat} (h : Has code.toList i [Op.jmp.code, ↑t]) (c : Cont p code.toList main n t k) :
    Cont p code.toList main n i k := by
  cases c with
  | done h1 h2 => exact .done (.jump h h1) h2
  | run h1 h2 h3 h4 => exact .run (.jump h h1) h2 h3 h4
  | test h1 h2 h3 h4 h5 h6 h7 => exact .test (.jump h h1) h2 h3 h4 h5 h6 h7

/-- What the callers have left to do, their part of the stack, and the frames. -/
inductive Callers (p : Program) (l : List Int) :
    (main : Bool) → List (List Item × List Int) → List Value → List (Nat × Nat) → Prop
  | none : Callers p l true [] [] []
  | call : Has l r [Op.drop.code] → Cont p l main ls.length (r + 1) k → Callers p l main cs below fr →
      Callers p l false ((k, ls) :: cs) (frame ls below) ((r, below.length) :: fr)

variable (code) in
/-- The machine is where the program is. -/
def Same (p : Program) (s : Conf) (m : Mem) : Prop :=
  ∃ main below,
    Cont p code.toList main s.locs.length m.pc s.todo ∧
    Callers p code.toList main s.calls below m.frames ∧
    m.stack = frame s.locs below ∧ m.fp = below.length ∧
    Holds m.memory s.memory ∧ m.out = s.out

theorem Same.out {s : Conf} {m : Mem} (h : Same code p s m) : m.out = s.out := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := h; exact h

/-- This gets smaller when the program takes a step that has no code. -/
def Stmt.weight : Stmt → Nat
  | seq s t => s.weight + t.weight + 1
  | doLoop s _ => s.weight + 2
  | _ => 1

def Item.weight : Item → Nat
  | run s => s.weight
  | test _ _ => 1

def Conf.weight (s : Conf) : Nat := (s.todo.map Item.weight).sum

variable (code room) in
/-- What the machine does when the program goes from `s` to `r`. -/
def Goes (p : Program) (s : Conf) (m : Mem) (r : Except Why Conf) : Prop :=
  (∃ m' w, Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .trapped w⟩ ∧ m'.out = m.out ∧ w.full) ∨
  match r with
  | .ok s' => (∃ m', Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .running⟩ ∧ Same code p s' m') ∨
      Same code p s' m ∧ s'.weight < s.weight
  | .error w => ∃ m', Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .trapped w⟩ ∧ m'.out = m.out

variable (code) in
/-- The results `x` of the machine and `y` of the program belong together. -/
def Agree (p : Program) (x : Except Why Mem) (y : Except Why Conf) : Prop :=
  match x, y with
  | .ok m', .ok s' => Same code p s' m'
  | .error w, .error w' => w = w'
  | _, _ => False

theorem Agree.ok {m : Mem} (h : Same code p s m) : Agree code p (.ok m) (.ok s) := h

theorem Does.goes {m : Mem} {x : Except Why Mem} {y : Except Why Conf} (h : Does code room m x)
    (e : Agree code p x y) : Goes code room p s m y := by
  rcases h with h | h
  · exact .inl h
  · right
    cases x <;> cases y <;> simp only [Agree] at e
    · exact e ▸ h
    · exact .inl ⟨_, h, e⟩

theorem Goes.after {m : Mem} (h : Jumps code.toList j m.pc) (hj : j < code.size)
    (g : Goes code room p s { m with pc := j } r) : Goes code room p s m r := by
  have hr := h.reach (room := room) (st := m.stack) (fp := m.fp) (fr := m.frames) (out := m.out)
    (mem := m.memory) (heap := m.heap) (made := m.made) hj
  rcases g with ⟨m', w, h1, h2, h3⟩ | g
  · exact .inl ⟨m', w, h1.after hr, h2, h3⟩
  · right
    cases r with
    | error => obtain ⟨m', h1, h2⟩ := g; exact ⟨m', h1.after hr, h2⟩
    | ok s' =>
      rcases g with ⟨m', h1, h2⟩ | ⟨g, hw⟩
      · exact .inl ⟨m', h1.after hr, h2⟩
      · obtain ⟨_, hr⟩ := hr
        generalize hx : (⟨⟨j, _, _, _, _, _, _, _⟩, .running⟩ : Grow.State code room true) = x at hr
        cases hr with
        | refl => injection hx with hx; exact .inr ⟨(show _ = m from hx) ▸ g, hw⟩
        | cons a b => subst hx; exact .inl ⟨_, ⟨_, a, _, b⟩, g⟩

theorem Cont.to {main : Bool} {n : Nat} {l : List Int} (h : Cont p l main n i k) (e : i = j) :
    Cont p l main n j k := e ▸ h

theorem below_le {ts below : List Value} {ls : List Int} : below.length ≤ (ts ++ frame ls below).length := by
  simp; omega

theorem Program.proc_eq (h : j < p.procs.length) : p.procs[j]? = some (p.proc j) := by
  simp [proc, h]

theorem Cont.to' {main : Bool} {n n' : Nat} {l : List Int} (h : Cont p l main n i k) (e : n = n') :
    Cont p l main n' i k := e ▸ h

theorem length_evalAll {es : List Exp} (h : evalAll ls μ es = .ok vs) : vs.length = es.length := by
  induction es generalizing vs with
  | nil => cases h; rfl
  | cons e es ih =>
    simp only [evalAll] at h
    cases he : e.eval ls μ with
    | error => simp [he, bind, Except.bind] at h
    | ok v =>
      cases hes : evalAll ls μ es with
      | error => simp [he, hes, bind, Except.bind] at h
      | ok ws =>
        simp only [he, hes, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp [ih hes]

/-- The machine follows a step that does the first thing there is to do. -/
theorem item_goes (ok : p.Ok) {s : Conf} {m : Mem} (h : Same p.compile p s m) (hs : s.todo = i :: k) :
    Goes p.compile room p s m (i.next p s k) := by
  obtain ⟨todo, ls, calls, μ, os⟩ := s
  obtain ⟨pc, st, fp, fr, out, mem, heap, made⟩ := m
  obtain ⟨main, below, hc, hu, h1, h2, hm, h3⟩ := h
  simp only at hs hc hu h1 h2 hm h3
  subst hs h1 h2 h3
  have value (e : Exp) (hk : e.ok ls.length) {pc : Nat} (ts : List Value)
      (h : Has p.compile.toList pc e.code) :=
    Exp.does (room := room) (fr := fr) (out := out) (heap := heap) (made := made) (below := below) (ts := ts)
      hm e hk h
  have le {ts : List Value} := below_le (ts := ts) (below := below) (ls := ls)
  cases hc with
  | run hj hh hk c =>
    rename_i j s
    refine Goes.after hj (Cont.run .here hh hk c).lt ?_
    clear hj
    cases s with
    | skip => exact .inr (.inr ⟨⟨main, below, c, hu, rfl, rfl, hm, rfl⟩, by simp [Conf.weight, Item.weight, Stmt.weight]⟩)
    | seq s t =>
      simp only [Stmt.ok, Bool.and_eq_true] at hk
      refine .inr (.inr ⟨⟨main, below, ?_, hu, rfl, rfl, hm, rfl⟩,
        by simp [Conf.weight, Item.weight, Stmt.weight]; omega⟩)
      exact .run .here hh.left hk.1 (.run .here (hh.right (by simp)) hk.2
        (c.to (by simp [Stmt.size, Nat.add_assoc])))
    | doLoop s e =>
      simp only [Stmt.ok, Bool.and_eq_true] at hk
      refine .inr (.inr ⟨⟨main, below, ?_, hu, rfl, rfl, hm, rfl⟩,
        by simp [Conf.weight, Item.weight, Stmt.weight]; omega⟩)
      simp only [Stmt.code, List.append_assoc] at hh
      exact .run .here hh.left hk.2 (.test .here (hh.right (by simp)) hh.left rfl hk.1 hk.2
        (c.to (by simp [Stmt.size, Nat.add_assoc])))
    | ret =>
      refine .inr (.inr ⟨⟨main, below, .done .here hh, hu, rfl, rfl, hm, rfl⟩,
        by simp [Conf.weight, Item.weight, Stmt.weight]; omega⟩)
    | setLoc v e =>
      simp only [Stmt.ok, Bool.and_eq_true, decide_eq_true_eq] at hk
      have h2 := hh.right (n := e.size) (by simp)
      refine Does.goes (Does.bind (value e hk.2 [] hh.left) (fun _ => rfl)
        (g := fun x => .ok _) fun x => does_store h2.at h2.at' hk.1) ?_
      simp only [Item.next]
      cases e.eval ls μ with
      | error => rfl
      | ok x => exact .ok ⟨main, below, by simpa using c.to (by simp [Stmt.size]; omega), hu, rfl, rfl, hm, rfl⟩
    | setMem a e =>
      simp only [Stmt.code, List.append_assoc] at hh
      simp only [Item.next]
      generalize (a : Int) = b at hh ⊢
      simp only [store]
      have h1 := hh.right (n := 2) rfl
      have h2 := h1.right (n := e.size) (by simp)
      refine Does.goes ((does_push hh.left.at hh.left.at').trans rfl
        (Does.bind (value e hk [.num b] h1.left) (fun _ => rfl) (g := fun x => _)
          fun x => does_storem h2.at (le (ts := [])))) ?_
      cases e.eval ls μ with
      | error => rfl
      | ok x =>
        split
        · exact .ok ⟨main, below, c.to (by simp [Stmt.size]; omega), hu, rfl, rfl, hm.insert, rfl⟩
        · rfl
    | setElt a i e =>
      simp only [Stmt.ok, Bool.and_eq_true] at hk
      simp only [Stmt.code, List.append_assoc] at hh
      have h1 := hh.right (n := 2) rfl
      have h2 := h1.right (n := i.size) (by simp)
      have h3 := h2.right (n := 1) rfl
      have h4 := h3.right (n := e.size) (by simp)
      refine Does.goes ((does_push hh.left.at hh.left.at').trans rfl
        (Does.bind (value i hk.1 [.num a] h1.left) (fun _ => rfl) (g := fun x => _)
          fun x => (does_bin (o := .add) h2.at (le (ts := []))).trans rfl
            (Does.bind (value e hk.2 [.num (wrap (a + x))] h3.left) (fun _ => rfl) (g := fun x => _)
              fun y => does_storem h4.at (le (ts := []))))) ?_
      simp only [Item.next, store]
      cases i.eval ls μ with
      | error => rfl
      | ok x =>
        cases e.eval ls μ with
        | error => rfl
        | ok y =>
          simp only [bind, Except.bind, pure, Except.pure]
          split
          · exact .ok ⟨main, below, c.to (by simp [Stmt.size]; omega), hu, rfl, rfl, hm.insert, rfl⟩
          · rfl
    | print e =>
      have h2 := hh.right (n := e.size) (by simp)
      refine Does.goes (Does.bind (value e hk [] hh.left) (fun _ => rfl)
        (g := fun x => .ok _) fun x => does_print h2.at (le (ts := []))) ?_
      simp only [Item.next]
      cases e.eval ls μ with
      | error => rfl
      | ok x => exact .ok ⟨main, below, c, hu, rfl, rfl, hm, rfl⟩
    | emit e =>
      have h2 := hh.right (n := e.size) (by simp)
      refine Does.goes (Does.bind (value e hk [] hh.left) (fun _ => rfl)
        (g := fun x => _) fun x => does_emit h2.at (le (ts := []))) ?_
      simp only [Item.next]
      cases e.eval ls μ with
      | error => rfl
      | ok x =>
        simp only [bind, Except.bind]
        split
        · exact .ok ⟨main, below, c, hu, rfl, rfl, hm, rfl⟩
        · rfl
    | give e =>
      simp only [Stmt.code, List.append_assoc] at hh
      have h1 := hh.right (n := 2) rfl
      have h2 := h1.right (n := e.size) (by simp)
      refine Does.goes ((does_push hh.left.at hh.left.at').trans rfl
        (Does.bind (value e hk [.num 0] h1.left) (fun _ => rfl) (g := fun x => _)
          fun x => does_storem h2.at (le (ts := [])))) ?_
      simp only [Item.next, store]
      cases e.eval ls μ with
      | error => rfl
      | ok x =>
        simp only [bind, Except.bind, pure, Except.pure]
        split
        · exact .ok ⟨main, below, .done .here (h2.right (n := 1) rfl), hu, rfl, rfl, hm.insert, rfl⟩
        · rfl
    | when e s =>
      simp only [Stmt.ok, Bool.and_eq_true] at hk
      simp only [Stmt.code, List.append_assoc] at hh
      have h2 := hh.right (n := e.size) (by simp)
      have c' := c.to (j := j + e.size + 2 + s.size main) (by simp [Stmt.size]; omega)
      refine Does.goes (Does.bind (value e hk.1 [] hh.left) (fun _ => rfl)
        (g := fun x => .ok _) fun x => does_jz h2.at h2.at' c'.lt (le (ts := []))) ?_
      simp only [Item.next]
      cases e.eval ls μ with
      | error => rfl
      | ok x =>
        refine .ok ⟨main, below, ?_, hu, rfl, rfl, hm, rfl⟩
        simp only
        split
        · exact c'
        · exact .run .here (h2.right (n := 2) rfl) hk.2 c'
    | ite e s t =>
      simp only [Stmt.ok, Bool.and_eq_true] at hk
      simp only [Stmt.code, List.append_assoc] at hh
      have h2 := hh.right (n := e.size) (by simp)
      have h3 := h2.right (n := 2) rfl
      have h4 := h3.right (n := s.size main) (by simp)
      have c' := c.to (j := j + e.size + 2 + s.size main + 2 + t.size main) (by simp [Stmt.size]; omega)
      have ct := Cont.run .here (h4.right (n := 2) rfl) hk.2 c'
      refine Does.goes (Does.bind (value e hk.1.1 [] hh.left) (fun _ => rfl)
        (g := fun x => .ok _) fun x => does_jz h2.at h2.at' ct.lt (le (ts := []))) ?_
      simp only [Item.next]
      cases e.eval ls μ with
      | error => rfl
      | ok x =>
        refine .ok ⟨main, below, ?_, hu, rfl, rfl, hm, rfl⟩
        simp only
        split
        · exact ct
        · exact .run .here h3.left hk.1.2 (.jump h4.left c')
    | loop e s =>
      have again := Cont.run .here hh hk c
      simp only [Stmt.ok, Bool.and_eq_true] at hk
      simp only [Stmt.code, List.append_assoc] at hh
      have h2 := hh.right (n := e.size) (by simp)
      have h3 := h2.right (n := 2) rfl
      have c' := c.to (j := j + e.size + 2 + s.size main + 2) (by simp [Stmt.size]; omega)
      refine Does.goes (Does.bind (value e hk.1 [] hh.left) (fun _ => rfl)
        (g := fun x => .ok _) fun x => does_jz h2.at h2.at' c'.lt (le (ts := []))) ?_
      simp only [Item.next]
      cases e.eval ls μ with
      | error => rfl
      | ok x =>
        refine .ok ⟨main, below, ?_, hu, rfl, rfl, hm, rfl⟩
        simp only
        split
        · exact c'
        · exact .run .here h3.left hk.2 (.jump (h3.right (by simp)) again)
    | call f es =>
      simp only [Stmt.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
      obtain ⟨⟨hf, hn⟩, hk⟩ := hk
      have hq := Program.proc_eq hf
      have h2 := hh.right (n := sizeAll es) (by simp)
      have hb := p.has_proc hq
      have cb : Cont p p.compile.toList false ((p.proc f).params + (p.proc f).locals)
          (p.pos f + 2 * (p.proc f).locals) [.run (p.proc f).body] :=
        .run .here (hb.left.right (by simp)) (ok.2 _ (List.mem_of_getElem? hq))
          (.done .here ((hb.right rfl).to (by simp; omega)))
      refine Does.goes (all_does (ts := []) hm es hk hh.left (r := fun vs => .ok _) fun vs hv =>
        zeros_does (p.proc f).locals hb.left.left
          (does_call h2.at h2.at' h2.tail.tail.at (by have := cb.lt; omega) (by simp [hv]; omega)) rfl) ?_
      simp only [Item.next]
      cases hv : evalAll ls μ es with
      | error => rfl
      | ok vs =>
        have hl := length_evalAll hv
        refine .ok ⟨false, frame ls below, cb.to' (by simp [hl, hn]), .call h2.tail.tail.tail
          (c.to (by simp [Stmt.size]; omega)) hu, ?_, ?_, hm, rfl⟩
        · simp [frame]
        · simp [hl]
  | test hj hh ht et hc hk c =>
    rename_i j s e top
    refine Goes.after hj (Cont.test .here hh ht et hc hk c).lt ?_
    clear hj
    have h2 := hh.right (n := e.size) (by simp)
    have ct := Cont.run (s := .doLoop s e) .here (l := p.compile.toList) (main := main) (n := ls.length) (j := top)
      (by
        simp only [Stmt.code, List.append_assoc]
        exact ht.append (by simpa [← et] using hh))
      (by simp [Stmt.ok, hc, hk]) (c.to (by simp [Stmt.size]; omega))
    refine Does.goes (Does.bind (value e hc [] hh.left) (fun _ => rfl) (g := fun x => .ok _) fun x =>
      ((does_push h2.at h2.at').trans rfl (does_eq h2.tail.tail.at (le (ts := [])))).trans rfl
        (does_jz h2.tail.tail.tail.at h2.tail.tail.tail.at' ct.lt (le (ts := [])))) ?_
    simp only [Item.next]
    cases e.eval ls μ with
    | error => rfl
    | ok x =>
      refine .ok ⟨main, below, ?_, hu, rfl, rfl, hm, rfl⟩
      by_cases hx : x = 0
      · simpa [hx, bit] using c
      · simpa [hx, bit] using ct

/-- The machine follows the return from a call. -/
theorem return_goes {s : Conf} {m : Mem} (h : Same code p s m) (hs : s.todo = []) (hc : s.calls = (k, ls) :: cs) :
    Goes code room p s m (.ok { s with todo := k, locs := ls, calls := cs }) := by
  obtain ⟨todo, vs, calls, μ, os⟩ := s
  obtain ⟨pc, st, fp, fr, out, mem, heap, made⟩ := m
  obtain ⟨main, below, c, hu, h1, h2, hm, h3⟩ := h
  simp only at hs hc c hu h1 h2 hm h3
  subst hs hc h1 h2 h3
  cases hu with
  | call hd c' hu =>
    cases c with
    | done hj hh =>
      refine Goes.after hj (Cont.done (p := p) (n := 0) .here hh).lt ?_
      refine Does.goes (y := .ok _) (((does_push hh.at hh.at').trans rfl (does_ret hh.tail.tail.at (by simp))).trans rfl
        (does_drop hd.at (by simp))) ?_
      refine .ok ⟨_, _, c', hu, ?_, rfl, hm, rfl⟩
      simp [frame]

/-- The machine stops when the program stops. -/
theorem halt_goes {s : Conf} {m : Mem} (h : Same code p s m) (hs : s.todo = []) (hc : s.calls = []) :
    ∃ m', Far (⟨m, .running⟩ : Grow.State code room true) ⟨m', .halted⟩ ∧ m'.out = m.out := by
  obtain ⟨todo, vs, calls, μ, os⟩ := s
  obtain ⟨pc, st, fp, fr, out, mem, heap, made⟩ := m
  obtain ⟨main, below, c, hu, h1, h2, hm, h3⟩ := h
  simp only at hs hc c hu
  subst hs hc
  cases hu
  cases c with
  | done hj hh =>
    rename_i j
    have hl := (Cont.done (p := p) (n := 0) .here hh).lt
    refine ⟨⟨j, st, fp, [], out, mem, heap, made⟩, Far.after (hj.reach hl) ⟨_, ?_, .refl⟩, rfl⟩
    show Grow.next _ = _
    simp [Grow.next, cycle, word, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, set, StateT.set, Op.exec, Nat.ne_of_lt hl, hh.at, throw, throwThe,
      MonadExceptOf.throw, StateT.lift]

/-! ## From the program to the machine -/

/-- The machine has stopped because it was full. -/
def Full (m : Grow.State code room c) : Prop :=
  ∃ w, m.status = .trapped w ∧ w.full

/-- The machine has printed the same as the program, and is running, or has stopped for the same reason. -/
def Alike (s : State p) (m : Grow.State code room c) : Prop :=
  m.status = s.status ∧ m.mem.out = s.conf.out

variable (room) in
/-- What the machine does when the program goes from `s` to `s'`. -/
def Follows (s s' : State p) (m : Mem) : Prop :=
    (∃ m', Far (⟨m, .running⟩ : Grow.State p.compile room true) m' ∧ m'.mem.out = m.out ∧ Full m') ∨
    (∃ m', Far (⟨m, .running⟩ : Grow.State p.compile room true) m' ∧ Alike s' m' ∧
      (s'.status = .running → Same p.compile p s'.conf m'.mem)) ∨
    s'.status = .running ∧ Same p.compile p s'.conf m ∧ s'.conf.weight < s.conf.weight

theorem step_goes (ok : p.Ok) {s s' : State p} {m : Mem} (h : Same p.compile p s.conf m)
    (hs : Enkel.next s = some s') : Follows room s s' m := by
  have ho := h
  obtain ⟨_, _, _, _, _, _, _, ho⟩ := ho
  have from_goes {c : Conf} (g : Goes p.compile room p s.conf m (.ok c)) (e : s' = ⟨c, .running⟩) :
      Follows room s s' m := by
    subst e
    rcases g with ⟨m', w, h1, h2, h3⟩ | ⟨m', h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨_, h1, h2, w, rfl, h3⟩
    · exact .inr (.inl ⟨_, h1, ⟨rfl, h2.out⟩, fun _ => h2⟩)
    · exact .inr (.inr ⟨rfl, h1, h2⟩)
  obtain ⟨s, status⟩ := s
  unfold Enkel.next at hs
  split at hs
  · split at hs
    · next h1 h2 =>
      cases hs
      obtain ⟨m', h3, h4⟩ := halt_goes (room := room) h h1 h2
      exact .inr (.inl ⟨_, h3, ⟨rfl, h4.trans ho⟩, nofun⟩)
    · next h1 h2 => exact from_goes (return_goes h h1 h2) (Option.some.inj hs).symm
    · next i k _ h1 =>
      have g := item_goes (room := room) ok h h1
      split at hs
      · next h2 => rw [h2] at g; exact from_goes g (Option.some.inj hs).symm
      · next w h2 =>
        rw [h2] at g
        cases hs
        rcases g with ⟨m', w, h1, h2, h3⟩ | ⟨m', h1, h2⟩
        · exact .inl ⟨_, h1, h2, w, rfl, h3⟩
        · exact .inr (.inl ⟨_, h1, ⟨rfl, h2.trans ho⟩, nofun⟩)
  · cases hs

theorem same_start (p : Program) (ok : p.Ok) : Same p.compile p (start p).conf {} := by
  refine ⟨true, [], ?_, .none, rfl, rfl, fun _ => ?_, rfl⟩
  · exact .run .here p.has_main.left ok.1 (.done .here (p.has_main.right (by simp)))
  · simp [start]

theorem bind_ok {x : Except ε α} {f : α → Except ε β} (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A step prints at most one thing. -/
theorem Item.next_out {i : Item} {c c' : Conf} (h : i.next p c k = .ok c') :
    c'.out = c.out ∨ ∃ x, c'.out = x :: c.out := by
  cases i with
  | test s c =>
    unfold Item.next at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals cases h
    all_goals exact .inl rfl
  | run s =>
    cases s
    case setMem a e =>
      obtain ⟨v, -, h⟩ := bind_ok h
      obtain ⟨μ, -, h⟩ := bind_ok h
      cases h
      exact .inl rfl
    all_goals
      simp only [Item.next, bind, Except.bind, pure, Except.pure] at h
      repeat' split at h
    all_goals cases h
    all_goals first | exact .inl rfl | exact .inr ⟨_, rfl⟩

theorem next_out {s s' : State p} (hs : Enkel.next s = some s') :
    s'.conf.out = s.conf.out ∨ ∃ x, s'.conf.out = x :: s.conf.out := by
  unfold Enkel.next at hs
  split at hs
  · split at hs
    · cases hs; exact .inl rfl
    · cases hs; exact .inl rfl
    · split at hs
      · next i _ _ _ _ h =>
        cases hs
        exact Item.next_out h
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
      (Alike s m ∧ (s.status = .running → Same p.compile p s.conf m.mem) ∨ Full m ∧ m.mem.out <:+ s.conf.out)) ?_
    ⟨_, .refl, .inl ⟨⟨rfl, rfl⟩, fun _ => same_start p ok⟩⟩
  · obtain ⟨m, h, h'⟩ := key
    exact ⟨m, h, h'.imp And.left id⟩
  · rintro s s' hs ⟨⟨m, st⟩, hr, h⟩
    rcases h with ⟨⟨h1, h2⟩, h⟩ | ⟨h1, h2⟩
    · have hrun : s.status = .running := Classical.byContradiction fun h => Language.final_stops h hs
      simp only [hrun] at h1
      subst h1
      rcases step_goes (room := room) ok (h hrun) hs with ⟨m', g1, g2, g3⟩ | ⟨m', g1, g2, g3⟩ | ⟨g1, g2, g3⟩
      · exact ⟨m', hr.trans g1.reach, .inr ⟨g3, g2 ▸ h2 ▸ Steps.out (.step hs .refl)⟩⟩
      · exact ⟨m', hr.trans g1.reach, .inl ⟨g2, g3⟩⟩
      · exact ⟨_, hr, .inl ⟨⟨g1.symm, g2.out⟩, fun _ => g2⟩⟩
    · exact ⟨_, hr, .inr ⟨h1, h2.trans (Steps.out (.step hs .refl))⟩⟩

/-! ## From the machine to the program -/

/-- A step of the machine prints at most one thing, and takes nothing back. -/
theorem machine_out {m m' : Grow.State code room true} (h : Grow.next m = some m') : m.mem.out <:+ m'.mem.out := by
  have key : Ends (fun _ => True) (cycle code room true) m.mem fun _ m' => m.mem.out <:+ m'.out := by
    unfold cycle
    simp only [ends_bind, ends_get, ends_ite, ends_trap, ends_word, implies_true, true_and, and_true]
    intro _ z _
    split
    · trivial
    · next o _ =>
      cases o <;> simp only [Op.exec, binary, divide, operand, location, field, enter, check, ends_bind, ends_word,
        ends_address, ends_push, ends_pop, ends_place, ends_number, ends_block, ends_get, ends_set, ends_ite,
        ends_trap, ends_throw, ends_pure, ends_modify, implies_true, and_true, true_and, forall_const] <;>
        (try split) <;> simp [ends_pop, ends_push]
  unfold Grow.next at h
  split at h
  · unfold Ends at key
    split at h
    · next h' => rw [h'] at key; cases h; exact key
    · cases h; exact List.suffix_refl _
    · cases h; exact List.suffix_refl _
    · cases h
  · cases h

theorem machine_outs {m m' : Grow.State code room true} (r : Reach m m') : m.mem.out <:+ m'.mem.out :=
  r.keeps (I := fun x => m.mem.out <:+ x.mem.out) (fun h i => i.trans (machine_out h)) (List.suffix_refl _)

/-- Two computations from the same state: one of them is the beginning of the other. -/
theorem _root_.Proof.Steps.split {S : Type u} [Language S] {a b c : S} (h : Steps n a b) (h' : Steps k a c) :
    (k ≤ n ∧ Steps (n - k) c b) ∨ (n < k ∧ ∃ d, Language.Step b d ∧ Reach d c) := by
  induction h' generalizing n with
  | refl => exact .inl ⟨Nat.zero_le _, h⟩
  | cons s r ih =>
    cases h with
    | refl => exact .inr ⟨Nat.succ_pos _, _, s, _, r⟩
    | cons s' r' =>
      cases Language.det s s'
      rcases ih r' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨Nat.succ_le_succ h1, by rwa [Nat.add_sub_add_right]⟩
      · exact .inr ⟨Nat.succ_lt_succ h1, h2⟩

/-- What the machine does, the program does too: it prints the same, and if the machine stops, the
program stops for the same reason, unless the machine is full. -/
theorem compile_backward (ok : p.Ok) {m : Grow.State p.compile room true} (r : Reach (Grow.start p.compile room true) m) :
    ∃ s, Reach (start p) s ∧ m.mem.out = s.conf.out ∧ (m.status = .running ∨ m.status = s.status ∨ Full m) := by
  obtain ⟨n, r⟩ := r
  suffices ∀ n w (s : State p) m₀, Steps n (⟨m₀, .running⟩ : Grow.State p.compile room true) m → s.status = .running →
      Same p.compile p s.conf m₀ → s.conf.weight = w →
      ∃ s', Reach s s' ∧ m.mem.out = s'.conf.out ∧ (m.status = .running ∨ m.status = s'.status ∨ Full m) from
    this n _ _ _ r rfl (same_start p ok) rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
  intro w
  induction w using Nat.strongRecOn with
  | ind w ihw =>
  intro s m₀ r hs h hw
  obtain ⟨s', hn⟩ : ∃ s', Enkel.next s = some s' := by
    unfold Enkel.next
    rw [hs]
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩
  have running {a b : Grow.State p.compile room true} (h : Language.Step a b) : a.status = .running :=
    Classical.byContradiction fun h' => Language.final_stops h' h
  rcases step_goes (room := room) ok h hn with ⟨m', ⟨c, g1, k, g2⟩, g3, g4⟩ | ⟨m', ⟨c, g1, k, g2⟩, g3, g4⟩ | ⟨g1, g2, g3⟩
  · refine ⟨s, .refl, ?_⟩
    rcases r.split (.cons g1 g2) with ⟨_, r'⟩ | ⟨_, d, h1, h2⟩
    · cases hk : n - (k + 1) with
      | zero => rw [hk] at r'; cases r'; exact ⟨g3.trans h.out, .inr (.inr g4)⟩
      | succ =>
        rw [hk] at r'
        cases r' with
        | cons h _ => obtain ⟨w, hw, _⟩ := g4; cases hw.symm.trans (running h)
    · refine ⟨?_, .inl (running h1)⟩
      have h3 := machine_outs ⟨_, r⟩
      have h4 := machine_outs (.step h1 h2)
      rw [g3] at h4
      exact (h4.eq_of_length_le h3.length_le).trans h.out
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
    · have h3 := machine_outs ⟨_, r⟩
      have h4 := machine_outs (.step h1 h2)
      have h5 := h.out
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

/-! ## Without the checks -/

theorem _root_.Proof.Reach.run {m m' : Grow.State code room c} (r : Reach m m') : ∃ k, Grow.run k m = m' := by
  obtain ⟨k, r⟩ := r
  refine ⟨k, ?_⟩
  induction r with
  | refl => rfl
  | cons h _ ih =>
    have h : Grow.next _ = some _ := h
    simp only [Grow.run, h]
    exact ih

/-- The machine without checks goes through the same states, if the verifier accepts the code. -/
theorem reach_unchecked (h : verify code = .ok t) {m : Grow.State code room true}
    (r : Reach (Grow.start code room true) m) : Reach (Grow.start code room false) m.unchecked := by
  obtain ⟨k, hk⟩ := r.run
  rw [← hk, ← verified_same h k]
  exact run_reach _ _

theorem reach_checked (h : verify code = .ok t) {m : Grow.State code room false}
    (r : Reach (Grow.start code room false) m) : ∃ m', Reach (Grow.start code room true) m' ∧ m = m'.unchecked := by
  obtain ⟨k, hk⟩ := r.run
  exact ⟨_, run_reach k _, hk ▸ verified_same h k⟩

theorem unchecked_forward (ok : p.Ok) (hv : verify p.compile = .ok t) {s : State p} (r : Reach (start p) s) :
    ∃ m, Reach (Grow.start p.compile room false) m ∧ (Alike s m ∨ Full m ∧ m.mem.out <:+ s.conf.out) := by
  obtain ⟨m, h1, h2⟩ := compile_forward (room := room) ok r
  exact ⟨_, reach_unchecked hv h1, h2⟩

theorem unchecked_backward (ok : p.Ok) (hv : verify p.compile = .ok t) {m : Grow.State p.compile room false}
    (r : Reach (Grow.start p.compile room false) m) :
    ∃ s, Reach (start p) s ∧ m.mem.out = s.conf.out ∧ (m.status = .running ∨ m.status = s.status ∨ Full m) := by
  obtain ⟨m, h, rfl⟩ := reach_checked hv r
  exact compile_backward ok h

end

end Proof.Enkel
