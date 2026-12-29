import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A small programming language with an explicit running time

Data are finite binary trees.  A program is a finite term of the inductive type `Prog`; nothing in
Lean's own function space can be called from a program.  `Prog.eval` gives its value and
`Prog.time` its running time.  Every instruction is charged at least the full size of its input
plus the full size of its output, as if all data were copied, and a loop is charged for every
passage through its body.

`PolyTime f` says that one program computes `f` on the encoded arguments and that its running time
is bounded by a fixed polynomial in the size of the encoded argument.  Natural numbers are encoded
in unary.  The remaining lemmas are closure properties of `PolyTime`.
-/

namespace ConstantWeightStrongWom

/-- Data: finite binary trees without labels. -/
inductive Data
  | leaf : Data
  | node : Data → Data → Data
  deriving DecidableEq

namespace Data

/-- Number of vertices. -/
def size : Data → ℕ
  | leaf => 1
  | node a b => size a + size b + 1

/-- Left subtree (a leaf has the leaf as its left subtree). -/
def fst : Data → Data
  | leaf => leaf
  | node a _ => a

/-- Right subtree (a leaf has the leaf as its right subtree). -/
def snd : Data → Data
  | leaf => leaf
  | node _ b => b

lemma size_pos (x : Data) : 0 < x.size := by cases x <;> simp [size]

lemma size_fst_le (x : Data) : x.fst.size ≤ x.size := by cases x <;> simp [size, fst]; omega

lemma size_snd_le (x : Data) : x.snd.size ≤ x.size := by cases x <;> simp [size, snd]; omega

/-- Loop along the right spine of the third argument.  The body `f` receives the
fixed environment `e`, the current state, and the current left subtree. -/
def loop (f : Data → Data) (e : Data) : Data → Data → Data
  | s, leaf => s
  | s, node h t => loop f e (f (node e (node s h))) t

/-- Total time of the loop when one passage through the body costs `c`. -/
def loopTime (f : Data → Data) (c : Data → ℕ) (e : Data) : Data → Data → ℕ
  | _, leaf => 1
  | s, node h t =>
      (node e (node s h)).size + c (node e (node s h)) +
        loopTime f c e (f (node e (node s h))) t

end Data

open Data

/-- Programs.  Each program maps trees to trees. -/
inductive Prog
  /-- return the input -/
  | id : Prog
  /-- return the leaf -/
  | leaf : Prog
  /-- return the left subtree -/
  | fst : Prog
  /-- return the right subtree -/
  | snd : Prog
  /-- compare the two subtrees of the input -/
  | eq : Prog
  /-- run two programs on the input and join the results -/
  | pair : Prog → Prog → Prog
  /-- `comp p q` runs `q`, then `p` on the result -/
  | comp : Prog → Prog → Prog
  /-- `cond c p q` runs the test `c`, then `q` if it returned the leaf and `p` otherwise -/
  | cond : Prog → Prog → Prog → Prog
  /-- on input `node e (node s l)`, loop along the right spine of `l` with state `s` -/
  | loop : Prog → Prog

namespace Prog

/-- The value computed by a program. -/
def eval : Prog → Data → Data
  | id, x => x
  | leaf, _ => .leaf
  | fst, x => x.fst
  | snd, x => x.snd
  | eq, x => if x.fst = x.snd then .node .leaf .leaf else .leaf
  | pair p q, x => .node (eval p x) (eval q x)
  | comp p q, x => eval p (eval q x)
  | cond c p q, x => if eval c x = .leaf then eval q x else eval p x
  | loop p, x => Data.loop (eval p) x.fst x.snd.fst x.snd.snd

/-- The running time of a program: every instruction pays for its whole input and its whole
output, in addition to the time of the subprograms that are run. -/
def time : Prog → Data → ℕ
  | pair p q, x => x.size + (eval (pair p q) x).size + time p x + time q x
  | comp p q, x => x.size + (eval (comp p q) x).size + time q x + time p (eval q x)
  | cond c p q, x => x.size + (eval (cond c p q) x).size + time c x +
      if eval c x = .leaf then time q x else time p x
  | loop p, x => x.size + (eval (loop p) x).size +
      Data.loopTime (eval p) (time p) x.fst x.snd.fst x.snd.snd
  | p, x => x.size + (eval p x).size

lemma size_eval_le_time (p : Prog) (x : Data) : (eval p x).size ≤ time p x := by
  cases p <;> simp only [time] <;> omega

end Prog

/-! ### Encodings -/

/-- An injective encoding of a type by trees. -/
class Enc (α : Type) where
  enc : α → Data
  inj : Function.Injective enc

open Enc (enc)

/-- Size of the encoded argument. -/
def esize {α : Type} [Enc α] (a : α) : ℕ := (enc a).size

/-- `false` is the leaf, `true` is the tree with three vertices. -/
instance : Enc Bool where
  enc b := bif b then .node .leaf .leaf else .leaf
  inj := by intro a b; cases a <;> cases b <;> simp

/-- Unary encoding of the natural numbers. -/
def encNat : ℕ → Data
  | 0 => .leaf
  | n + 1 => .node .leaf (encNat n)

instance : Enc ℕ where
  enc := encNat
  inj := by
    intro a
    induction a with
    | zero => intro b h; cases b <;> simp_all [encNat]
    | succ a ih =>
      intro b h
      cases b with
      | zero => simp [encNat] at h
      | succ b => simp only [encNat, Data.node.injEq, true_and] at h; rw [ih h]

/-- Lists are right spines. -/
def encList {α : Type} [Enc α] : List α → Data
  | [] => .leaf
  | a :: l => .node (enc a) (encList l)

instance {α : Type} [Enc α] : Enc (List α) where
  enc := encList
  inj := by
    intro a
    induction a with
    | nil => intro b h; cases b <;> simp_all [encList]
    | cons a l ih =>
      intro b h
      cases b with
      | nil => simp [encList] at h
      | cons b m =>
        simp only [encList, Data.node.injEq] at h
        rw [Enc.inj h.1, ih h.2]

instance {α β : Type} [Enc α] [Enc β] : Enc (α × β) where
  enc a := .node (enc a.1) (enc a.2)
  inj := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Data.node.injEq] at h
    rw [Enc.inj h.1, Enc.inj h.2]

section Sizes
variable {α β : Type} [Enc α] [Enc β]

@[simp] lemma esize_nat (n : ℕ) : esize n = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : esize (n + 1) = 1 + esize n + 1 := rfl
    omega

lemma esize_bool_le (b : Bool) : esize b ≤ 3 := by cases b <;> decide

@[simp] lemma esize_prod (a : α × β) : esize a = esize a.1 + esize a.2 + 1 := rfl
@[simp] lemma esize_nil : esize ([] : List α) = 1 := rfl
@[simp] lemma esize_cons (a : α) (l : List α) : esize (a :: l) = esize a + esize l + 1 := rfl

lemma esize_pos (a : α) : 0 < esize a := size_pos _

lemma esize_append (l m : List α) : esize (l ++ m) + 1 = esize l + esize m := by
  induction l with
  | nil => simp; omega
  | cons a l ih => simp; omega

lemma esize_reverse (l : List α) : esize l.reverse = esize l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := esize_append l.reverse [a]
    simp at this ⊢; omega

lemma length_le_esize (l : List α) : l.length ≤ esize l := by
  induction l with
  | nil => simp
  | cons a l ih => simp; omega

lemma esize_le_of_mem {a : α} {l : List α} (h : a ∈ l) : esize a ≤ esize l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp; omega
    · have := ih h; simp; omega

lemma esize_list_le {l : List α} {M : ℕ} (h : ∀ a ∈ l, esize a ≤ M) :
    esize l ≤ l.length * (M + 1) + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    simp only [esize_cons, List.length_cons]
    nlinarith

lemma esize_sublist {l m : List α} (h : l.Sublist m) : esize l ≤ esize m := by
  induction h with
  | slnil => rfl
  | cons a _ ih => simp; omega
  | cons_cons a _ ih => simp; omega

lemma esize_bits_le (l : List Bool) : esize l ≤ 4 * l.length + 1 := by
  have := esize_list_le (l := l) (M := 3) fun b _ => esize_bool_le b
  omega

end Sizes

/-! ### Polynomial bounds -/

/-- `B` is bounded by a polynomial in the size of its argument. -/
def PolyBound {α : Type} [Enc α] (B : α → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ a, B a ≤ C * (esize a + 1) ^ d

section Bounds
variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]

lemma PolyBound.mono {A B : α → ℕ} (h : PolyBound B) (hAB : ∀ a, A a ≤ B a) : PolyBound A := by
  obtain ⟨C, d, h⟩ := h
  exact ⟨C, d, fun a => (hAB a).trans (h a)⟩

lemma PolyBound.const (c : ℕ) : PolyBound fun _ : α => c := ⟨c, 0, fun _ => by simp⟩

lemma PolyBound.esize : PolyBound (esize : α → ℕ) := ⟨1, 1, fun _ => by simp⟩

lemma PolyBound.add {A B : α → ℕ} (hA : PolyBound A) (hB : PolyBound B) :
    PolyBound fun a => A a + B a := by
  obtain ⟨C, d, h⟩ := hA
  obtain ⟨C', d', h'⟩ := hB
  refine ⟨C + C', d + d', fun a => ?_⟩
  have h1 : (ConstantWeightStrongWom.esize a + 1) ^ d ≤
      (ConstantWeightStrongWom.esize a + 1) ^ (d + d') :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (ConstantWeightStrongWom.esize a + 1) ^ d' ≤
      (ConstantWeightStrongWom.esize a + 1) ^ (d + d') :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have := h a
  have := h' a
  nlinarith

lemma PolyBound.mul {A B : α → ℕ} (hA : PolyBound A) (hB : PolyBound B) :
    PolyBound fun a => A a * B a := by
  obtain ⟨C, d, h⟩ := hA
  obtain ⟨C', d', h'⟩ := hB
  refine ⟨C * C', d + d', fun a => (Nat.mul_le_mul (h a) (h' a)).trans (le_of_eq ?_)⟩
  ring

lemma PolyBound.pow {A : α → ℕ} (hA : PolyBound A) (d : ℕ) : PolyBound fun a => A a ^ d := by
  induction d with
  | zero => exact (PolyBound.const 1).mono fun a => by simp
  | succ d ih => exact (ih.mul hA).mono fun a => by rw [pow_succ]

lemma PolyBound.comp {B : β → ℕ} {f : α → β} (hB : PolyBound B)
    (hf : PolyBound fun a => ConstantWeightStrongWom.esize (f a)) : PolyBound fun a => B (f a) := by
  obtain ⟨C, d, h⟩ := hB
  obtain ⟨C', d', h'⟩ := hf
  refine ⟨C * (C' + 1) ^ d, d' * d, fun a => (h _).trans ?_⟩
  have h1 : 1 ≤ (ConstantWeightStrongWom.esize a + 1) ^ d' := Nat.one_le_pow _ _ (by omega)
  have h2 : ConstantWeightStrongWom.esize (f a) + 1 ≤
      (C' + 1) * (ConstantWeightStrongWom.esize a + 1) ^ d' := by
    have := h' a; nlinarith
  calc C * (ConstantWeightStrongWom.esize (f a) + 1) ^ d
      ≤ C * ((C' + 1) * (ConstantWeightStrongWom.esize a + 1) ^ d') ^ d := by gcongr
    _ = _ := by rw [mul_pow, pow_mul, mul_assoc]

/-! ### Polynomial-time functions -/

/-- `f` is computed by one program whose running time on every argument is at most a fixed
polynomial in the size of the encoded argument. -/
@[fun_prop]
def PolyTime (f : α → β) : Prop :=
  ∃ p : Prog, (∀ a, p.eval (enc a) = enc (f a)) ∧ PolyBound fun a : α => p.time (enc a)

lemma PolyTime.bound {f : α → β} (h : PolyTime f) : PolyBound fun a => esize (f a) := by
  obtain ⟨p, hp, hb⟩ := h
  refine hb.mono fun a => ?_
  have := p.size_eval_le_time (enc a)
  rwa [hp] at this

lemma PolyTime.boundNat {f : α → ℕ} (h : PolyTime f) : PolyBound f :=
  h.bound.mono fun a => by simp; omega

lemma PolyTime.congr {f g : α → β} (h : PolyTime f) (e : ∀ a, g a = f a) : PolyTime g := by
  rwa [show g = f from funext e]

@[fun_prop]
lemma PolyTime.id : PolyTime fun a : α => a :=
  ⟨.id, fun _ => rfl, (PolyBound.esize.add PolyBound.esize).mono fun _ => le_rfl⟩

@[fun_prop]
lemma PolyTime.comp {f : β → γ} {g : α → β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => f (g a) := by
  have hb := (hf.bound).comp hg.bound
  have hb' := hg.bound
  obtain ⟨p, hp, hpt⟩ := hf
  obtain ⟨q, hq, hqt⟩ := hg
  refine ⟨.comp p q, fun a => by simp [Prog.eval, hp, hq], ?_⟩
  refine (((PolyBound.esize.add hb).add hqt).add (hpt.comp hb')).mono fun a => ?_
  simp only [Prog.time, Prog.eval, hq, hp]
  exact le_rfl

@[fun_prop]
lemma PolyTime.prodMk {f : α → β} {g : α → γ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a, g a) := by
  have hb := (hf.bound.add hg.bound).add (PolyBound.const 1)
  obtain ⟨p, hp, hpt⟩ := hf
  obtain ⟨q, hq, hqt⟩ := hg
  refine ⟨.pair p q, fun a => by simp only [Prog.eval, hp, hq]; rfl, ?_⟩
  refine (((PolyBound.esize.add hb).add hpt).add hqt).mono fun a => ?_
  simp only [Prog.time, Prog.eval, hq, hp]
  exact le_rfl

/-- Any single tree is produced by a program. -/
lemma exists_const_prog (x : Data) : ∃ p : Prog, ∃ c : ℕ, ∀ y : Data,
    p.eval y = x ∧ p.time y ≤ c * y.size := by
  induction x with
  | leaf =>
    refine ⟨.leaf, 2, fun y => ⟨rfl, ?_⟩⟩
    have := y.size_pos
    simp only [Prog.time, Prog.eval, Data.size]; omega
  | node a b iha ihb =>
    obtain ⟨p, c, hp⟩ := iha
    obtain ⟨q, d, hq⟩ := ihb
    refine ⟨.pair p q, 1 + (Data.node a b).size + c + d, fun y => ⟨?_, ?_⟩⟩
    · simp [Prog.eval, hp, hq]
    · have := y.size_pos
      have h1 := (hp y).2
      have h2 := (hq y).2
      simp only [Prog.time, Prog.eval, (hp y).1, (hq y).1]
      nlinarith

@[fun_prop]
lemma PolyTime.const (b : β) : PolyTime fun _ : α => b := by
  obtain ⟨p, c, hp⟩ := exists_const_prog (enc b)
  exact ⟨p, fun a => (hp _).1, c, 1, fun a => (hp _).2.trans (by unfold esize; gcongr; simp)⟩

@[fun_prop]
lemma PolyTime.fst : PolyTime fun a : α × β => a.1 := by
  refine ⟨.fst, fun a => rfl, (PolyBound.esize.add PolyBound.esize).mono fun a => ?_⟩
  exact Nat.add_le_add_left (size_fst_le _) _

@[fun_prop]
lemma PolyTime.snd : PolyTime fun a : α × β => a.2 := by
  refine ⟨.snd, fun a => rfl, (PolyBound.esize.add PolyBound.esize).mono fun a => ?_⟩
  exact Nat.add_le_add_left (size_snd_le _) _

@[fun_prop]
lemma PolyTime.fst' {f : α → β × γ} (h : PolyTime f) : PolyTime fun a => (f a).1 :=
  PolyTime.fst.comp h

@[fun_prop]
lemma PolyTime.snd' {f : α → β × γ} (h : PolyTime f) : PolyTime fun a => (f a).2 :=
  PolyTime.snd.comp h

/-- The equality test. -/
@[fun_prop]
lemma PolyTime.decideEq [DecidableEq β] {f g : α → β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => decide (f a = g a) := by
  have h : PolyTime fun x : β × β => decide (x.1 = x.2) := by
    refine ⟨.eq, fun a => ?_, (PolyBound.esize.add (PolyBound.const 3)).mono fun a => ?_⟩
    · by_cases h : a.1 = a.2
      · simp [Prog.eval, h, enc, Data.fst, Data.snd]
      · have : enc a.1 ≠ enc a.2 := fun e => h (Enc.inj e)
        simp only [Prog.eval, decide_eq_false h]
        exact ite_eq_right this
    · refine Nat.add_le_add_left ?_ _
      simp only [Prog.eval]
      split_ifs <;> simp [Data.size]
  exact h.comp (hf.prodMk hg)

@[fun_prop]
lemma PolyTime.cond {c : α → Bool} {f g : α → β} (hc : PolyTime c) (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime fun a => bif c a then f a else g a := by
  have hb := hf.bound.add hg.bound
  obtain ⟨r, hr, hrt⟩ := hc
  obtain ⟨p, hp, hpt⟩ := hf
  obtain ⟨q, hq, hqt⟩ := hg
  have key : ∀ a, r.eval (enc a) = .leaf ↔ c a = false := by
    intro a; rw [hr]; cases c a <;> simp [enc]
  refine ⟨.cond r p q, fun a => ?_, ?_⟩
  · by_cases h : c a <;> simp [Prog.eval, key, h, hp, hq]
  · refine ((((PolyBound.esize.add hb).add hrt).add hpt).add hqt).mono fun a => ?_
    simp only [Prog.time, Prog.eval, key, hp, hq]
    by_cases h : c a <;> simp [h, esize] <;> omega

lemma loop_enc {g : α × γ × β → γ} {p : Prog} (hp : ∀ a, p.eval (enc a) = enc (g a)) (a : α)
    (s : γ) (l : List β) :
    Data.loop p.eval (enc a) (enc s) (enc l) = enc (l.foldl (fun s x => g (a, s, x)) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    have := hp (a, s, x)
    change Data.loop p.eval (enc a) (p.eval (enc (a, s, x))) (enc l) = _
    rw [this, ih, List.foldl_cons]

lemma loopTime_enc {g : α × γ × β → γ} {p : Prog} (hp : ∀ a, p.eval (enc a) = enc (g a)) (a : α)
    {C d B X : ℕ} (hC : ∀ y : α × γ × β, p.time (enc y) ≤ C * (esize y + 1) ^ d) (l : List β) (s : γ)
    (hX : ∀ x ∈ l, esize x ≤ X)
    (hB : ∀ m : List β, m <+: l → esize (m.foldl (fun s x => g (a, s, x)) s) ≤ B) :
    Data.loopTime p.eval p.time (enc a) (enc s) (enc l) ≤
      l.length * ((esize a + B + X + 2) + C * ((esize a + B + X + 2) + 1) ^ d) + 1 := by
  induction l generalizing s with
  | nil => simp [enc, encList, Data.loopTime]
  | cons x l ih =>
    have h1 := ih (g (a, s, x)) (fun y hy => hX y (by simp [hy])) fun m hm => by
      simpa using hB (x :: m) (List.cons_prefix_cons.2 ⟨rfl, hm⟩)
    have h2 : esize (a, s, x) ≤ esize a + B + X + 2 := by
      have := hB [] (List.nil_prefix)
      have := hX x (by simp)
      simp at *; omega
    have h3 : p.time (enc (a, s, x)) ≤ C * ((esize a + B + X + 2) + 1) ^ d :=
      (hC _).trans (by gcongr)
    change esize (a, s, x) + p.time (enc (a, s, x)) +
      Data.loopTime p.eval p.time (enc a) (p.eval (enc (a, s, x))) (enc l) ≤ _
    rw [hp, List.length_cons, add_one_mul]
    omega

/-- The loop rule: a left fold is polynomial-time when its body is, provided that all intermediate
states have polynomially bounded size. -/
lemma PolyTime.foldl {l : α → List β} {i : α → γ} {g : α × γ × β → γ} (hl : PolyTime l)
    (hi : PolyTime i) (hg : PolyTime g) {B : α → ℕ} (hB : PolyBound B)
    (h : ∀ a (m : List β), m <+: l a →
      esize (m.foldl (fun s x => g (a, s, x)) (i a)) ≤ B a) :
    PolyTime fun a => (l a).foldl (fun s x => g (a, s, x)) (i a) := by
  obtain ⟨q, hq, hqt⟩ := PolyTime.id.prodMk (hi.prodMk hl)
  have hib := (PolyTime.id.prodMk (hi.prodMk hl)).bound
  have hlb := hl.bound
  obtain ⟨p, hp, C, d, hpt⟩ := hg
  refine ⟨.comp (.loop p) q, fun a => ?_, ?_⟩
  · simp only [Prog.eval, hq]
    exact loop_enc hp a _ _
  have hM := ((PolyBound.esize (α := α).add hB).add hlb).add (PolyBound.const 2)
  have hT := (hlb.mul (hM.add ((PolyBound.const C).mul ((hM.add (PolyBound.const 1)).pow d)))).add
    (PolyBound.const 1)
  refine ((((PolyBound.esize.add hB).add hqt).add (hib.add hB)).add hT).mono fun a => ?_
  have h1 := loopTime_enc hp a hpt (l a) (i a) (fun x hx => esize_le_of_mem hx) (h a)
  have h2 := h a _ List.prefix_rfl
  have h3 : (Data.loop p.eval (enc a) (enc (i a)) (enc (l a))).size ≤ B a := by
    rw [loop_enc hp a]; exact h2
  have h4 : (l a).length ≤ esize (l a) := length_le_esize _
  have h5 := Nat.mul_le_mul_right ((esize a + B a + esize (l a) + 2) +
    C * ((esize a + B a + esize (l a) + 2) + 1) ^ d) h4
  simp only [Prog.time, Prog.eval, hq]
  change esize a + (Data.loop p.eval (enc a) (enc (i a)) (enc (l a))).size + q.time (enc a) +
    (esize (a, i a, l a) + (Data.loop p.eval (enc a) (enc (i a)) (enc (l a))).size +
      Data.loopTime p.eval p.time (enc a) (enc (i a)) (enc (l a))) ≤ _
  omega

end Bounds

/-! ### Lists -/

section Lists
variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]

@[fun_prop]
lemma PolyTime.cons {f : α → β} {l : α → List β} (hf : PolyTime f) (hl : PolyTime l) :
    PolyTime fun a => f a :: l a := by
  obtain ⟨p, hp, hb⟩ := hf.prodMk hl
  exact ⟨p, hp, hb⟩

@[fun_prop]
lemma PolyTime.tail {l : α → List β} (hl : PolyTime l) : PolyTime fun a => (l a).tail := by
  have : PolyTime fun m : List β => m.tail :=
    ⟨.snd, fun a => by cases a <;> rfl, (PolyBound.esize.add PolyBound.esize).mono fun a =>
      Nat.add_le_add_left (size_snd_le _) _⟩
  exact this.comp hl

@[fun_prop]
lemma PolyTime.isEmpty {l : α → List β} (hl : PolyTime l) : PolyTime fun a => (l a).isEmpty := by
  have : PolyTime fun m : List β => m.isEmpty := by
    refine ⟨.cond .id .leaf (.pair .leaf .leaf), fun a => by cases a <;> rfl,
      ((PolyBound.esize.add PolyBound.esize).add
        (((PolyBound.const 10).mul PolyBound.esize).add (PolyBound.const 20))).mono fun a => ?_⟩
    cases a <;> simp [Prog.time, Prog.eval, enc, encList, Data.size, esize]
    omega
  exact this.comp hl

@[fun_prop]
lemma PolyTime.headD {l : α → List β} {f : α → β} (hl : PolyTime l) (hf : PolyTime f) :
    PolyTime fun a => (l a).headD (f a) := by
  have : PolyTime fun x : List β × β => x.1.headD x.2 := by
    refine ⟨.cond .fst (.comp .fst .fst) .snd, ?_,
      (((PolyBound.const 20).mul PolyBound.esize).add (PolyBound.const 20)).mono fun a => ?_⟩
    · rintro ⟨_ | ⟨b, l⟩, c⟩ <;> rfl
    · obtain ⟨_ | ⟨b, l⟩, c⟩ := a <;>
        simp [Prog.time, Prog.eval, enc, encList, Data.size, Data.fst, Data.snd, esize] <;> omega
  exact this.comp (hl.prodMk hf)

omit [Enc β] in
lemma foldl_cons_rev (m s : List β) : m.foldl (fun s x => x :: s) s = m.reverse ++ s := by
  induction m generalizing s with
  | nil => rfl
  | cons x m ih => simp [ih]

@[fun_prop]
lemma PolyTime.reverse {l : α → List β} (hl : PolyTime l) :
    PolyTime fun a => (l a).reverse := by
  have h := PolyTime.foldl (α := List β) (l := fun a => a) (i := fun _ => ([] : List β))
    (g := fun x => x.2.2 :: x.2.1) (by fun_prop) (by fun_prop) (by fun_prop) PolyBound.esize
    (fun a m hm => by
      simp only [foldl_cons_rev, List.append_nil]
      simpa [esize_reverse] using esize_sublist hm.sublist)
  exact (h.congr fun a => by simp).comp hl

@[fun_prop]
lemma PolyTime.append {l m : α → List β} (hl : PolyTime l) (hm : PolyTime m) :
    PolyTime fun a => l a ++ m a := by
  have h := PolyTime.foldl (α := List β × List β) (l := fun a => a.1.reverse) (i := fun a => a.2)
    (g := fun x => x.2.2 :: x.2.1) (by fun_prop) (by fun_prop) (by fun_prop) PolyBound.esize
    (fun a m hm => by
      simp only [foldl_cons_rev]
      have h1 := esize_append m.reverse a.2
      have h2 := esize_sublist hm.sublist
      rw [esize_reverse] at h1 h2
      simp; omega)
  exact (h.congr (g := fun a => a.1 ++ a.2) fun a => by simp).comp (hl.prodMk hm)

/-- Mapping a polynomial-time function over a list. -/
@[fun_prop]
lemma PolyTime.map {l : α → List β} {f : α → β → γ} (hl : PolyTime l)
    (hf : PolyTime fun x : α × β => f x.1 x.2) : PolyTime fun a => (l a).map (f a) := by
  obtain ⟨C, d, hC⟩ := hf.bound
  have hb := (hl.bound.mul (((PolyBound.const C).mul
    (((PolyBound.esize.add hl.bound).add (PolyBound.const 2)).pow d)).add (PolyBound.const 1))).add
    (PolyBound.const 1)
  have h := PolyTime.foldl (l := l) (i := fun _ => ([] : List γ))
    (g := fun x => f x.1 x.2.2 :: x.2.1) hl (by fun_prop) (by fun_prop) hb
    (fun a m hm => by
      have e : m.foldl (fun s x => f a x :: s) [] = (m.map (f a)).reverse := by
        rw [← List.foldl_map (f := f a) (g := fun s x => x :: s)]; simp
      simp only [e, esize_reverse]
      refine (esize_list_le (M := C * (esize a + esize (l a) + 2) ^ d) ?_).trans ?_
      · simp only [List.mem_map]
        rintro _ ⟨x, hx, rfl⟩
        have := esize_le_of_mem (hm.subset hx)
        refine (hC (a, x)).trans ?_
        have h2 : esize (a, x) + 1 ≤ esize a + esize (l a) + 2 := by
          rw [esize_prod]; dsimp only; omega
        gcongr
      · rw [List.length_map]
        have := hm.length_le.trans (length_le_esize (l a))
        gcongr)
  refine h.reverse.congr fun a => ?_
  rw [← List.foldl_map (f := f a) (g := fun s x => x :: s)]; simp

@[fun_prop]
lemma PolyTime.filter {l : α → List β} {f : α → β → Bool} (hl : PolyTime l)
    (hf : PolyTime fun x : α × β => f x.1 x.2) : PolyTime fun a => (l a).filter (f a) := by
  have e : ∀ a (m s : List β), m.foldl (fun s x => bif f a x then x :: s else s) s =
      (m.filter (f a)).reverse ++ s := by
    intro a m
    induction m with
    | nil => simp
    | cons x m ih => intro s; rw [List.foldl_cons, ih]; cases h : f a x <;> simp [h]
  have h := PolyTime.foldl (l := l) (i := fun _ => ([] : List β))
    (g := fun x => bif f x.1 x.2.2 then x.2.2 :: x.2.1 else x.2.1) hl (by fun_prop) (by fun_prop)
    hl.bound (fun a m hm => by
      simp only [e, List.append_nil, esize_reverse]
      exact esize_sublist (List.filter_sublist.trans hm.sublist))
  exact h.reverse.congr fun a => by simp only [e]; simp

@[fun_prop]
lemma PolyTime.succ {n : α → ℕ} (hn : PolyTime n) : PolyTime fun a => n a + 1 := by
  have : PolyTime fun n : ℕ => n + 1 := by
    obtain ⟨p, hp, hb⟩ := (PolyTime.const (α := ℕ) false).prodMk PolyTime.id
    exact ⟨p, hp, hb⟩
  exact this.comp hn

@[fun_prop]
lemma PolyTime.length {l : α → List β} (hl : PolyTime l) : PolyTime fun a => (l a).length := by
  have h := PolyTime.foldl (α := List β) (l := fun a => a) (i := fun _ => 0)
    (g := fun x => x.2.1 + 1) (by fun_prop) (by fun_prop) (by fun_prop)
    ((PolyBound.esize.add PolyBound.esize).add (PolyBound.const 1)) (fun a m hm => by
      have : m.foldl (fun s _ => s + 1) 0 = m.length := by
        rw [List.foldl_add_const]; simp
      simp only [this, esize_nat]
      have := hm.length_le.trans (length_le_esize a); omega)
  exact (h.congr fun a => by rw [List.foldl_add_const]; simp).comp hl

@[fun_prop]
lemma PolyTime.flatten {l : α → List (List β)} (hl : PolyTime l) :
    PolyTime fun a => (l a).flatten := by
  have e : ∀ m : List (List β), m.foldl (fun s x => s ++ x) [] = m.flatten := by
    have : ∀ (m : List (List β)) s, m.foldl (fun s x => s ++ x) s = s ++ m.flatten := by
      intro m
      induction m with
      | nil => simp
      | cons x m ih => intro s; simp [ih]
    exact fun m => this m []
  have hs : ∀ m : List (List β), esize m.flatten ≤ esize m := by
    intro m
    induction m with
    | nil => simp
    | cons x m ih =>
      have := esize_append x m.flatten
      simp only [List.flatten_cons, esize_cons]; omega
  have h := PolyTime.foldl (α := List (List β)) (l := fun a => a) (i := fun _ => ([] : List β))
    (g := fun x => x.2.1 ++ x.2.2) (by fun_prop) (by fun_prop) (by fun_prop) PolyBound.esize
    (fun a m hm => by simp only [e]; exact (hs m).trans (esize_sublist hm.sublist))
  exact (h.congr fun a => (e a).symm).comp hl

@[fun_prop]
lemma PolyTime.flatMap {l : α → List β} {f : α → β → List γ} (hl : PolyTime l)
    (hf : PolyTime fun x : α × β => f x.1 x.2) : PolyTime fun a => (l a).flatMap (f a) := by
  exact (hl.map hf).flatten.congr fun a => List.flatMap_def

end Lists

/-! ### Natural numbers -/

section Naturals
variable {α β : Type} [Enc α] [Enc β]

/-- Recursion on a natural number whose intermediate values have polynomially bounded size. -/
lemma PolyTime.natRec {F : α → ℕ → β} {n : α → ℕ} {i : α → β} {g : α × ℕ × β → β}
    (hn : PolyTime n) (hi : PolyTime i) (hg : PolyTime g) (h0 : ∀ a, F a 0 = i a)
    (hs : ∀ a k, F a (k + 1) = g (a, k, F a k)) {B : α → ℕ} (hB : PolyBound B)
    (h : ∀ a k, k ≤ n a → esize (F a k) ≤ B a) : PolyTime fun a => F a (n a) := by
  have hr : PolyTime fun a => List.replicate (n a) false := by
    have : PolyTime fun n : ℕ => List.replicate n false := by
      obtain ⟨p, hp, hb⟩ := PolyTime.id (α := ℕ)
      refine ⟨p, fun n => (hp n).trans ?_, hb⟩
      change encNat n = encList _
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (Data.node .leaf) ih
    exact this.comp hn
  have e : ∀ a (m : List Bool), m.foldl (fun (s : ℕ × β) _ => (s.1 + 1, g (a, s.1, s.2)))
      (0, i a) = (m.length, F a m.length) := by
    intro a m
    induction m using List.reverseRecOn with
    | nil => simp [h0]
    | append_singleton m x ih => simp [ih, hs]
  have h := PolyTime.foldl (l := fun a => List.replicate (n a) false) (i := fun a => (0, i a))
    (g := fun x : α × (ℕ × β) × Bool => (x.2.1.1 + 1, g (x.1, x.2.1.1, x.2.1.2)))
    hr (by fun_prop) (by fun_prop)
    ((((PolyBound.const 2).mul hn.boundNat).add hB).add (PolyBound.const 2)) (fun a m hm => by
      have h1 := hm.length_le
      rw [List.length_replicate] at h1
      have := h a _ h1
      simp only [e, esize_prod, esize_nat]; omega)
  exact h.snd'.congr fun a => by simp only [e]; simp

@[fun_prop]
lemma PolyTime.add {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => f a + g a := by
  have h := PolyTime.natRec (α := ℕ × ℕ) (F := fun a k => a.1 + k) (n := fun a => a.2)
    (i := fun a => a.1) (g := fun x => x.2.2 + 1) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ => rfl) (fun _ _ => rfl) PolyBound.esize (fun a k hk => by simp; omega)
  exact h.comp (hf.prodMk hg)

@[fun_prop]
lemma PolyTime.sub {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => f a - g a := by
  have hp : PolyTime fun n : ℕ => n - 1 :=
    ⟨.snd, fun n => by cases n <;> rfl, (PolyBound.esize.add PolyBound.esize).mono fun a =>
      Nat.add_le_add_left (size_snd_le _) _⟩
  have h := PolyTime.natRec (α := ℕ × ℕ) (F := fun a k => a.1 - k) (n := fun a => a.2)
    (i := fun a => a.1) (g := fun x => x.2.2 - 1) (by fun_prop) (by fun_prop)
    (hp.comp (by fun_prop))
    (fun _ => rfl) (fun _ _ => rfl) PolyBound.esize (fun a k hk => by simp; omega)
  exact h.comp (hf.prodMk hg)

@[fun_prop]
lemma PolyTime.mul {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => f a * g a := by
  have h := PolyTime.natRec (α := ℕ × ℕ) (F := fun a k => a.1 * k) (n := fun a => a.2)
    (i := fun _ => 0) (g := fun x => x.2.2 + x.1.1) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ => rfl) (fun _ _ => rfl) (PolyBound.esize.mul PolyBound.esize) (fun a k hk => by
      have := Nat.mul_le_mul_left a.1 hk
      simp only [esize_prod, esize_nat]; nlinarith)
  exact h.comp (hf.prodMk hg)

@[fun_prop]
lemma PolyTime.decideLe {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => decide (f a ≤ g a) := by
  have h : PolyTime fun a => decide (f a - g a = 0) := by fun_prop
  exact h.congr fun a => by simp only [Nat.sub_eq_zero_iff_le]

@[fun_prop]
lemma PolyTime.decideLt {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => decide (f a < g a) := (hf.succ).decideLe hg

@[fun_prop]
lemma PolyTime.and {f g : α → Bool} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a && g a) := by
  have h : PolyTime fun a => bif f a then g a else false := by fun_prop
  exact h.congr fun a => by cases f a <;> rfl

@[fun_prop]
lemma PolyTime.or {f g : α → Bool} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a || g a) := by
  have h : PolyTime fun a => bif f a then true else g a := by fun_prop
  exact h.congr fun a => by cases f a <;> rfl

@[fun_prop]
lemma PolyTime.not {f : α → Bool} (hf : PolyTime f) : PolyTime fun a => !f a := by
  have h : PolyTime fun a => bif f a then false else true := by fun_prop
  exact h.congr fun a => by cases f a <;> rfl

@[fun_prop]
lemma PolyTime.natMin {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => min (f a) (g a) := by
  have h : PolyTime fun a => bif decide (f a ≤ g a) then f a else g a := by fun_prop
  exact h.congr fun a => by by_cases h : f a ≤ g a <;> simp [h]; omega

@[fun_prop]
lemma PolyTime.natMax {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => max (f a) (g a) := by
  have h : PolyTime fun a => bif decide (f a ≤ g a) then g a else f a := by fun_prop
  exact h.congr fun a => by by_cases h : f a ≤ g a <;> simp [h]; omega

@[fun_prop]
lemma PolyTime.range {n : α → ℕ} (hn : PolyTime n) : PolyTime fun a => List.range (n a) := by
  have h := PolyTime.natRec (α := ℕ) (F := fun _ k => List.range k) (n := fun a => a)
    (i := fun _ => []) (g := fun x => x.2.2 ++ [x.2.1]) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ => rfl) (fun _ _ => List.range_succ)
    ((PolyBound.esize.mul PolyBound.esize).add (PolyBound.const 1)) (fun a k hk => by
      refine (esize_list_le (M := 2 * a) fun x hx => ?_).trans ?_
      · have := List.mem_range.1 hx; simp; omega
      · simp only [List.length_range, esize_nat]
        gcongr; omega)
  exact h.comp hn

@[fun_prop]
lemma PolyTime.div {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => f a / g a := by
  have h : PolyTime fun x : ℕ × ℕ => ((List.range x.1).filter
      fun i => decide (0 < x.2) && decide ((i + 1) * x.2 ≤ x.1)).length := by fun_prop
  refine (h.congr (g := fun x => x.1 / x.2) ?_).comp (hf.prodMk hg)
  rintro ⟨a, b⟩
  dsimp only
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have e : ∀ m, ((List.range m).filter fun i => decide (0 < b) && decide ((i + 1) * b ≤ a)).length
      = min m (a / b) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      by_cases h : (m + 1) * b ≤ a
      · have := (Nat.le_div_iff_mul_le hb).2 h
        simp [hb, h]; omega
      · have : ¬ m + 1 ≤ a / b := fun h' => h ((Nat.le_div_iff_mul_le hb).1 h')
        simp [hb, h]; omega
  rw [e]; exact (min_eq_right (Nat.div_le_self _ _)).symm

/-- The base-two logarithm, rounded down.  Powers of two are cut off at `m + 1`. -/
@[fun_prop]
lemma PolyTime.log2 {f : α → ℕ} (hf : PolyTime f) : PolyTime fun a => Nat.log 2 (f a) := by
  have hc : PolyTime fun x : ℕ × ℕ => min (2 ^ x.2) (x.1 + 1) := by
    refine PolyTime.natRec (α := ℕ × ℕ) (F := fun a k => min (2 ^ k) (a.1 + 1))
      (n := fun a => a.2) (i := fun a => 1)
      (g := fun x => min (2 * x.2.2) (x.1.1 + 1)) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun a => by simp) (fun a k => by dsimp only; rw [pow_succ]; omega)
      ((PolyBound.const 3).mul PolyBound.esize) (fun a k _ => by
        simp only [esize_prod, esize_nat]; omega)
  have h : PolyTime fun m : ℕ => ((List.range m).filter
      fun i => decide (min (2 ^ (i + 1)) (m + 1) ≤ m)).length := by
    have := hc.comp (f := fun x : ℕ × ℕ => min (2 ^ x.2) (x.1 + 1))
      (g := fun x : ℕ × ℕ => (x.1, x.2 + 1)) (by fun_prop)
    fun_prop
  refine (h.congr (g := fun m => Nat.log 2 m) fun m => ?_).comp hf
  have e : ∀ k, ((List.range k).filter fun i => decide (min (2 ^ (i + 1)) (m + 1) ≤ m)).length
      = min k (Nat.log 2 m) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      by_cases h : 2 ^ (k + 1) ≤ m
      · have := (Nat.le_log_iff_pow_le (by norm_num) hm.ne').2 h
        simp [h]; omega
      · have : ¬ k + 1 ≤ Nat.log 2 m :=
          fun h' => h ((Nat.le_log_iff_pow_le (by norm_num) hm.ne').1 h')
        simp [h]; omega
  rw [e]; exact (min_eq_right (Nat.log_le_self _ _)).symm

@[fun_prop]
lemma PolyTime.drop {l : α → List β} {n : α → ℕ} (hl : PolyTime l) (hn : PolyTime n) :
    PolyTime fun a => (l a).drop (n a) := by
  have h := PolyTime.natRec (α := List β × ℕ) (F := fun a k => a.1.drop k) (n := fun a => a.2)
    (i := fun a => a.1) (g := fun x => x.2.2.tail) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ => rfl) (fun _ _ => by simp) PolyBound.esize (fun a k _ => by
      have := esize_sublist (List.drop_sublist k a.1)
      simp only [esize_prod]; omega)
  exact h.comp (hl.prodMk hn)

@[fun_prop]
lemma PolyTime.take {l : α → List β} {n : α → ℕ} (hl : PolyTime l) (hn : PolyTime n) :
    PolyTime fun a => (l a).take (n a) := by
  have h : PolyTime fun a => ((l a).reverse.drop ((l a).length - n a)).reverse := by fun_prop
  refine h.congr fun a => ?_
  rw [List.drop_reverse, List.reverse_reverse]
  rcases le_total (n a) (l a).length with h | h
  · rw [Nat.sub_sub_self h]
  · rw [List.take_of_length_le h, List.take_of_length_le (by omega)]

@[fun_prop]
lemma PolyTime.getD {l : α → List β} {n : α → ℕ} {d : α → β} (hl : PolyTime l) (hn : PolyTime n)
    (hd : PolyTime d) : PolyTime fun a => (l a).getD (n a) (d a) := by
  have h : PolyTime fun a => ((l a).drop (n a)).headD (d a) := by fun_prop
  refine h.congr fun a => ?_
  rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

@[fun_prop]
lemma PolyTime.replicate {n : α → ℕ} {f : α → β} (hn : PolyTime n) (hf : PolyTime f) :
    PolyTime fun a => List.replicate (n a) (f a) := by
  have h : PolyTime fun a => (List.range (n a)).map fun _ => f a := by fun_prop
  exact h.congr fun a => by simp

@[fun_prop]
lemma PolyTime.sum {l : α → List ℕ} (hl : PolyTime l) : PolyTime fun a => (l a).sum := by
  have e : ∀ m : List ℕ, m.foldl (fun s x => s + x) 0 = m.sum := fun m => by
    rw [List.sum_eq_foldl]
  have hs : ∀ m : List ℕ, 2 * m.sum + 1 ≤ esize m := by
    intro m
    induction m with
    | nil => simp
    | cons x m ih => simp only [List.sum_cons, esize_cons, esize_nat]; omega
  have h := PolyTime.foldl (α := List ℕ) (l := fun a => a) (i := fun _ => 0)
    (g := fun x => x.2.1 + x.2.2) (by fun_prop) (by fun_prop) (by fun_prop) PolyBound.esize
    (fun a m hm => by
      simp only [e, esize_nat]; exact (hs m).trans (esize_sublist hm.sublist))
  exact (h.congr fun a => (e a).symm).comp hl

@[fun_prop]
lemma PolyTime.any {l : α → List β} {f : α → β → Bool} (hl : PolyTime l)
    (hf : PolyTime fun x : α × β => f x.1 x.2) : PolyTime fun a => (l a).any (f a) := by
  have h : PolyTime fun a => !((l a).filter (f a)).isEmpty := by fun_prop
  refine h.congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp

@[fun_prop]
lemma PolyTime.all {l : α → List β} {f : α → β → Bool} (hl : PolyTime l)
    (hf : PolyTime fun x : α × β => f x.1 x.2) : PolyTime fun a => (l a).all (f a) := by
  have h : PolyTime fun a => ((l a).filter fun x => !f a x).isEmpty := by fun_prop
  refine h.congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp

@[fun_prop]
lemma PolyTime.countTrue {l : α → List Bool} (hl : PolyTime l) :
    PolyTime fun a => (l a).count true := by
  have h : PolyTime fun a => ((l a).filter fun b => b).length := by fun_prop
  refine h.congr fun a => ?_
  rw [List.count_eq_length_filter]; simp

end Naturals

end ConstantWeightStrongWom
