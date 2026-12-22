import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Function.DependsOn
import Mathlib.Tactic

/-! # Finite product laws

Expectations here are finite weighted sums. The two main facts are the product
rule for functions of disjoint coordinates and a tail bound that uses joint
moments on separated sets of indices only.

The tail bound is Lemma 4 of Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), a case of the
scattered moments lemma in OpenAI's hypercube Ramsey paper.
-/

noncomputable section
open scoped Classical
open Finset

namespace SpanningCube

variable {Ω Y ι κ α : Type*}

def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_pos {p : Prop} (h : p) : ind p = 1 := ite_eq_left h
lemma ind_neg {p : Prop} (h : ¬p) : ind p = 0 := ite_eq_right h
lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_mono {p r : Prop} (h : p → r) : ind p ≤ ind r := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h hp)]
  · rw [ind_neg hp]; exact ind_nonneg r
lemma ind_and (p r : Prop) : ind (p ∧ r) = ind p * ind r := by
  unfold ind; split_ifs <;> simp_all
lemma ind_forall (J : Finset Y) (p : Y → Prop) : ind (∀ y ∈ J, p y) = ∏ y ∈ J, ind (p y) := by
  by_cases h : ∀ y ∈ J, p y
  · rw [ind_pos h, prod_congr rfl fun y hy => ind_pos (h y hy), prod_const_one]
  · rw [ind_neg h]
    push Not at h
    obtain ⟨y, hy, hn⟩ := h
    exact (prod_eq_zero hy (ind_neg hn)).symm
lemma sum_ind (s : Finset Y) (p : Y → Prop) [DecidablePred p] :
    ∑ y ∈ s, ind (p y) = #{y ∈ s | p y} := by
  rw [card_filter]
  push_cast
  exact sum_congr rfl fun y _ => by by_cases h : p y <;> simp [ind, h]

/-- Monotonicity of finite products of nonnegative numbers. -/
lemma prod_mono {s : Finset Y} {f g : Y → ℝ} (h0 : ∀ y ∈ s, 0 ≤ f y) (h : ∀ y ∈ s, f y ≤ g y) :
    ∏ y ∈ s, f y ≤ ∏ y ∈ s, g y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul_le_mul (h a (mem_insert_self _ _))
      (ih (fun y hy => h0 y (mem_insert_of_mem hy)) fun y hy => h y (mem_insert_of_mem hy))
      (prod_nonneg fun y hy => h0 y (mem_insert_of_mem hy))
      ((h0 a (mem_insert_self _ _)).trans (h a (mem_insert_self _ _)))

structure Weight [Fintype Ω] (w : Ω → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

def E [Fintype Ω] (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x
def Pr [Fintype Ω] (w : Ω → ℝ) (A : Ω → Prop) : ℝ := E w fun x => ind (A x)

section basic
variable [Fintype Ω] {w f g : Ω → ℝ}

lemma E_mono (hw : Weight w) (h : ∀ x, f x ≤ g x) : E w f ≤ E w g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw.nonneg x)

/-- It is enough to compare on the support. -/
lemma E_mono_supp (hw : Weight w) (h : ∀ x, 0 < w x → f x ≤ g x) : E w f ≤ E w g := by
  refine sum_le_sum fun x _ => ?_
  rcases (hw.nonneg x).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (h x h0) h0.le

lemma E_nonneg (hw : Weight w) (h : ∀ x, 0 ≤ f x) : 0 ≤ E w f :=
  sum_nonneg fun x _ => mul_nonneg (hw.nonneg x) (h x)

lemma E_const (hw : Weight w) (c : ℝ) : E w (fun _ => c) = c := by
  rw [E, ← sum_mul, hw.total, one_mul]

lemma E_mul (c : ℝ) : E w (fun x => c * f x) = c * E w f := by
  simp only [E, mul_sum]; exact sum_congr rfl fun x _ => by ring

lemma E_add : E w (fun x => f x + g x) = E w f + E w g := by
  simp only [E, mul_add, sum_add_distrib]

lemma E_sum (s : Finset Y) (f : Y → Ω → ℝ) :
    E w (fun x => ∑ y ∈ s, f y x) = ∑ y ∈ s, E w (f y) := by
  simp only [E, mul_sum]; exact sum_comm

lemma E_comm [Fintype Y] (u : Y → ℝ) (f : Ω → Y → ℝ) :
    E w (fun x => E u (f x)) = E u (fun y => E w fun x => f x y) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

lemma Pr_nonneg (hw : Weight w) (A : Ω → Prop) : 0 ≤ Pr w A :=
  E_nonneg hw fun _ => ind_nonneg _

lemma Pr_mono (hw : Weight w) {A B : Ω → Prop} (h : ∀ x, 0 < w x → A x → B x) :
    Pr w A ≤ Pr w B := E_mono_supp hw fun x hx => ind_mono (h x hx)

lemma Pr_le_one (hw : Weight w) (A : Ω → Prop) : Pr w A ≤ 1 :=
  (E_mono hw fun _ => ind_le_one _).trans (E_const hw 1).le

lemma markov (hw : Weight w) (hf : ∀ x, 0 ≤ f x) (c : ℝ) :
    c * Pr w (fun x => c ≤ f x) ≤ E w f := by
  rw [Pr, ← E_mul]
  refine E_mono hw fun x => ?_
  by_cases h : c ≤ f x
  · rw [ind_pos h, mul_one]; exact h
  · rw [ind_neg h, mul_zero]; exact hf x

lemma markov' (hw : Weight w) (hf : ∀ x, 0 ≤ f x) {c b : ℝ} (hc : 0 < c)
    (h : E w f ≤ c * b) : Pr w (fun x => c ≤ f x) ≤ b :=
  le_of_mul_le_mul_left ((markov hw hf c).trans h) hc

lemma Pr_or (hw : Weight w) (A B : Ω → Prop) : Pr w (fun x => A x ∨ B x) ≤ Pr w A + Pr w B := by
  rw [Pr, Pr, Pr, ← E_add]
  refine E_mono hw fun x => ?_
  by_cases ha : A x
  · rw [ind_pos ha, ind_pos (Or.inl ha)]; linarith [ind_nonneg (B x)]
  · rw [ind_neg ha, zero_add]; exact ind_mono fun h => h.resolve_left ha

lemma Pr_exists (hw : Weight w) (s : Finset Y) (A : Y → Ω → Prop) :
    Pr w (fun x => ∃ y ∈ s, A y x) ≤ ∑ y ∈ s, Pr w (A y) := by
  simp only [Pr]
  rw [← E_sum]
  refine E_mono hw fun x => ?_
  by_cases h : ∃ y ∈ s, A y x
  · obtain ⟨y, hy, ha⟩ := h
    rw [ind_pos ⟨y, hy, ha⟩, ← ind_pos ha]
    exact single_le_sum (f := fun y => ind (A y x)) (fun _ _ => ind_nonneg _) hy
  · rw [ind_neg h]; exact sum_nonneg fun _ _ => ind_nonneg _

lemma Pr_exists_le [Fintype Y] (hw : Weight w) (A : Y → Ω → Prop) {c : ℝ}
    (h : ∀ y, Pr w (A y) ≤ c) : Pr w (fun x => ∃ y, A y x) ≤ Fintype.card Y * c := by
  have := Pr_exists hw univ A
  simp only [mem_univ, true_and] at this
  refine this.trans ((sum_le_sum fun y _ => h y).trans_eq ?_)
  simp

lemma exists_good (hw : Weight w) {A : Ω → Prop} (h : Pr w A < 1) : ∃ x, 0 < w x ∧ ¬A x := by
  by_contra hn
  push Not at hn
  have : (1 : ℝ) ≤ Pr w A := by
    rw [← E_const hw 1]
    exact E_mono_supp hw fun x hx => (ind_pos (hn x hx)).ge
  linarith

/-- A second draw whose law depends on the first. -/
lemma Weight.bind [Fintype Y] {k : Ω → Y → ℝ} (hw : Weight w) (hk : ∀ x, Weight (k x)) :
    Weight fun p : Ω × Y => w p.1 * k p.1 p.2 := by
  refine ⟨fun p => mul_nonneg (hw.nonneg _) ((hk _).nonneg _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, (hk _).total, mul_one, hw.total]

lemma E_bind [Fintype Y] (k : Ω → Y → ℝ) (f : Ω × Y → ℝ) :
    E (fun p : Ω × Y => w p.1 * k p.1 p.2) f = E w fun x => E (k x) fun y => f (x, y) := by
  simp only [E, Fintype.sum_prod_type, mul_sum, mul_assoc]

end basic

section uniform
variable [Fintype α]

def unif (S : Finset α) (a : α) : ℝ := if a ∈ S then (#S : ℝ)⁻¹ else 0

lemma unif_weight {S : Finset α} (h : S.Nonempty) : Weight (unif S) := by
  constructor
  · intro a; unfold unif; split_ifs <;> positivity
  · have : (#S : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
    simp only [unif, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ this

lemma E_unif (S : Finset α) (f : α → ℝ) : E (unif S) f = (∑ a ∈ S, f a) / #S := by
  simp only [E, unif, ite_mul, zero_mul, sum_ite_mem, univ_inter]
  rw [← mul_sum, div_eq_inv_mul]

lemma Pr_unif (S : Finset α) (A : α → Prop) [DecidablePred A] :
    Pr (unif S) A = #{a ∈ S | A a} / (#S : ℝ) := by
  rw [Pr, E_unif, sum_ind]

omit [Fintype α] in
lemma unif_pos {S : Finset α} {a : α} (h : 0 < unif S a) : a ∈ S := by
  by_contra hn; simp [unif, hn] at h

end uniform

section product
variable [Fintype ι] [DecidableEq ι] [Fintype α] {q : ι → α → ℝ}

def law (q : ι → α → ℝ) (x : ι → α) : ℝ := ∏ i, q i (x i)

lemma law_weight (hq : ∀ i, Weight (q i)) : Weight (law q) := by
  refine ⟨fun x => prod_nonneg fun i _ => (hq i).nonneg _, ?_⟩
  have := prod_univ_sum (fun _ : ι => (univ : Finset α)) q
  simp only [Fintype.piFinset_univ] at this
  unfold law
  rw [← this]
  exact prod_eq_one fun i _ => (hq i).total

omit [DecidableEq ι] in
lemma law_pos (hq : ∀ i, Weight (q i)) {x : ι → α} (h : 0 < law q x) (i : ι) : 0 < q i (x i) :=
  ((hq i).nonneg _).lt_of_ne' fun h0 => h.ne' (prod_eq_zero (mem_univ i) h0)

lemma E_mul_of_disjoint {A : Set ι} (hq : ∀ i, Weight (q i)) {f g : (ι → α) → ℝ}
    (hf : DependsOn f A) (hg : DependsOn g Aᶜ) :
    E (law q) (fun x => f x * g x) = E (law q) f * E (law q) g := by
  let mix (x y : ι → α) : ι → α := fun i => if i ∈ A then x i else y i
  have mm (x y) : mix (mix x y) (mix y x) = x := by
    funext i; by_cases hi : i ∈ A <;> simp [mix, hi]
  let σ : ((ι → α) × (ι → α)) ≃ ((ι → α) × (ι → α)) :=
    { toFun := fun p => (mix p.1 p.2, mix p.2 p.1)
      invFun := fun p => (mix p.1 p.2, mix p.2 p.1)
      left_inv := fun p => by simp [mm]
      right_inv := fun p => by simp [mm] }
  have lm (x y) : law q (mix x y) * law q (mix y x) = law q x * law q y := by
    simp only [law, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [mix, hi, mul_comm]
  have fm (x y) : f (mix x y) = f x := hf fun i hi => by simp [mix, hi]
  have gm (x y) : g (mix x y) = g y := hg fun i hi => by
    have hi : i ∉ A := hi
    simp [mix, hi]
  have one := (law_weight hq).total
  calc
    _ = (∑ x, law q x * (f x * g x)) * ∑ y, law q y := by rw [one, mul_one]; rfl
    _ = ∑ p : (ι → α) × (ι → α), law q p.1 * (f p.1 * g p.1) * law q p.2 := by
      rw [sum_mul_sum, ← sum_product']; rfl
    _ = ∑ p : (ι → α) × (ι → α), law q p.1 * f p.1 * (law q p.2 * g p.2) := by
      rw [← σ.sum_comp]
      refine sum_congr rfl fun p _ => ?_
      change law q (mix p.1 p.2) * (f (mix p.1 p.2) * g (mix p.1 p.2)) * law q (mix p.2 p.1) = _
      rw [fm, gm]
      linear_combination (f p.1 * g p.2) * lm p.1 p.2
    _ = _ := by rw [E, E, sum_mul_sum, ← sum_product']; rfl

omit [Fintype ι] [DecidableEq ι] [Fintype α] in
lemma dependsOn_prod (J : Finset Y) (f : Y → (ι → α) → ℝ) (A : Y → Set ι) (B : Set ι)
    (hf : ∀ y ∈ J, DependsOn (f y) (A y)) (h : ∀ y ∈ J, A y ⊆ B) :
    DependsOn (fun x => ∏ y ∈ J, f y x) B :=
  fun _ _ hx => prod_congr rfl fun y hy => hf y hy fun i hi => hx i (h y hy hi)

lemma E_prod (hq : ∀ i, Weight (q i)) (J : Finset Y) (f : Y → (ι → α) → ℝ) (A : Y → Set ι)
    (hf : ∀ y ∈ J, DependsOn (f y) (A y))
    (hd : ∀ y ∈ J, ∀ z ∈ J, y ≠ z → Disjoint (A y) (A z)) :
    E (law q) (fun x => ∏ y ∈ J, f y x) = ∏ y ∈ J, E (law q) (f y) := by
  induction J using Finset.induction_on with
  | empty => simpa using E_const (law_weight hq) 1
  | insert a J ha ih =>
    simp only [prod_insert ha]
    rw [E_mul_of_disjoint (A := A a) hq (hf a (mem_insert_self _ _))
      (dependsOn_prod J f A _ (fun y hy => hf y (mem_insert_of_mem hy)) fun y hy =>
        (hd y (mem_insert_of_mem hy) a (mem_insert_self _ _)
          (fun e => ha (e ▸ hy))).subset_compl_right),
      ih (fun y hy => hf y (mem_insert_of_mem hy)) fun y hy z hz =>
        hd y (mem_insert_of_mem hy) z (mem_insert_of_mem hz)]

lemma E_coord (hq : ∀ i, Weight (q i)) (i : ι) (g : α → ℝ) :
    E (law q) (fun x => g (x i)) = E (q i) g := by
  have h := prod_univ_sum (fun _ : ι => (univ : Finset α))
    (fun j a => if j = i then q j a * g a else q j a)
  simp only [Fintype.piFinset_univ] at h
  have l : ∏ j, ∑ a, (if j = i then q j a * g a else q j a) = E (q i) g := by
    rw [prod_eq_single i]
    · simp [E]
    · intro j _ hj; simp [hj, (hq j).total]
    · simp
  rw [← l, h]
  refine sum_congr rfl fun x _ => ?_
  rw [law, ← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase univ (fun j => if j = i then _ else _) (mem_univ i)]
  simp only [ite_true]
  rw [prod_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj)]
  ring

lemma E_coords (hq : ∀ i, Weight (q i)) (J : Finset ι) (g : ι → α → ℝ) :
    E (law q) (fun x => ∏ i ∈ J, g i (x i)) = ∏ i ∈ J, E (q i) (g i) := by
  rw [E_prod hq J (fun i x => g i (x i)) (fun i => {i})
    (fun i _ x y h => congrArg (g i) (h i rfl)) (fun i _ j _ h => by simpa using h)]
  exact prod_congr rfl fun i _ => E_coord hq i (g i)

/-- Marginals of a product law. -/
lemma E_emb [Fintype κ] [DecidableEq κ] (hq : ∀ i, Weight (q i)) (e : κ → ι) (he : Function.Injective e)
    (f : (κ → α) → ℝ) :
    E (law q) (fun x => f fun k => x (e k)) = E (law fun k => q (e k)) f := by
  have h (x : ι → α) : f (fun k => x (e k)) =
      ∑ z : κ → α, f z * ∏ k, ind (x (e k) = z k) := by
    rw [sum_eq_single fun k => x (e k)]
    · simp [ind]
    · intro z _ hz
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
      rw [prod_eq_zero (mem_univ k) (ind_neg fun e => hk e.symm), mul_zero]
    · simp
  simp only [h]
  rw [E_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [E_mul, mul_comm, law]
  congr 1
  rw [E_prod hq univ (fun k x => ind (x (e k) = z k)) (fun k => {e k})
    (fun k _ x y h => congrArg (fun a => ind (a = z k)) (h (e k) rfl)) (fun j _ k _ h => by simpa using he.ne h)]
  refine prod_congr rfl fun k _ => ?_
  rw [E_coord hq (e k) fun a => ind (a = z k)]
  simp [E, ind]

/-- Only the laws of the coordinates that are read matter. -/
lemma E_congr_law {r : ι → α → ℝ} (hq : ∀ i, Weight (q i)) (hr : ∀ i, Weight (r i))
    (J : Finset ι) (h : ∀ i ∈ J, q i = r i) {f : (ι → α) → ℝ} (hf : DependsOn f (J : Set ι)) :
    E (law q) f = E (law r) f := by
  by_cases ne : Nonempty (ι → α)
  · obtain ⟨x₀⟩ := ne
    let g : ({i // i ∈ J} → α) → ℝ := fun z => f fun i => if hi : i ∈ J then z ⟨i, hi⟩ else x₀ i
    have hg (x : ι → α) : f x = g fun k => x k.val := hf fun i hi => by
      have hi : i ∈ J := hi
      simp [hi]
    have a := E_emb hq (fun k : {i // i ∈ J} => k.val) Subtype.val_injective g
    have b := E_emb hr (fun k : {i // i ∈ J} => k.val) Subtype.val_injective g
    simp only [← hg] at a b
    rw [a, b]
    congr 2
    funext k
    exact h k.val k.property
  · rw [not_nonempty_iff] at ne
    simp [E]

/-- Comparison of two product laws with bounded densities. -/
lemma E_law_le {r g : ι → α → ℝ} {c : ι → ℝ} (hq : ∀ i, Weight (q i))
    (h : ∀ i a, q i a ≤ c i * (r i a * g i a)) {f : (ι → α) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    E (law q) f ≤ (∏ i, c i) * E (law r) fun x => f x * ∏ i, g i (x i) := by
  rw [E, E, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have : law q x ≤ (∏ i, c i) * (law r x * ∏ i, g i (x i)) := by
    rw [law, law, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_mono (fun i _ => (hq i).nonneg _) fun i _ => h i _
  calc
    _ ≤ (∏ i, c i) * (law r x * ∏ i, g i (x i)) * f x := mul_le_mul_of_nonneg_right this (hf x)
    _ = _ := by ring

end product

section tail
variable [Fintype Ω] [Fintype Y] {w : Ω → ℝ} (X : Y → Ω → ℝ) (conf : Y → Y → Prop)

private def free (J : Finset Y) : Finset Y := univ.filter fun y => ∀ z ∈ J, ¬conf z y

private def tuples : ℕ → Finset Y → Ω → ℝ
  | 0, _, _ => 1
  | k + 1, J, x => ∑ y ∈ free conf J, X y x * tuples k (insert y J) x

private def Apart (J : Finset Y) : Prop := ∀ y ∈ J, ∀ z ∈ J, y ≠ z → ¬conf y z

/-- Joint moments on separated sets of at most `K` indices control the upper
tail of the sum. -/
theorem separated_tail [Nonempty Y] (hw : Weight w) (p : Y → ℝ) (K : ℕ) (Δ : ℝ)
    (hX : ∀ y x, 0 ≤ X y x) (hX' : ∀ y x, X y x ≤ 1) (hp : ∀ y, 0 ≤ p y)
    (hr : ∀ y, conf y y) (hs : ∀ y z, conf y z → conf z y) (hΔ : 0 < Δ)
    (hd : ∀ y, (#{z | conf y z} : ℝ) * K ≤ Δ * (Fintype.card Y : ℝ))
    (joint : ∀ J : Finset Y, #J ≤ K → (∀ y ∈ J, ∀ z ∈ J, y ≠ z → ¬conf y z) →
      E w (fun x => ∏ y ∈ J, X y x) ≤ ∏ y ∈ J, p y) :
    Pr w (fun x => ∑ y, p y + 2 * Δ * (Fintype.card Y : ℝ) ≤ ∑ y, X y x) ≤ Real.exp (-(Δ * K)) := by
  set m : ℝ := (Fintype.card Y : ℝ) with hm
  have m1 : 0 < m := Nat.cast_pos.mpr (Fintype.card_pos (α := Y))
  set S := ∑ y, p y
  have S0 : 0 ≤ S := sum_nonneg fun y _ => hp y
  set L := S + Δ * m
  have tn (k : ℕ) (J : Finset Y) (x) : 0 ≤ tuples X conf k J x := by
    induction k generalizing J with
    | zero => exact zero_le_one
    | succ k ih => exact sum_nonneg fun y _ => mul_nonneg (hX y x) (ih _)
  have notmem {J : Finset Y} {y} (h : y ∈ free conf J) : y ∉ J := fun hy =>
    (mem_filter.mp h).2 y hy (hr y)
  have low (k : ℕ) (J : Finset Y) (x) (hx : S + 2 * Δ * m ≤ ∑ y, X y x) (hk : #J + k ≤ K) :
      L ^ k ≤ tuples X conf k J x := by
    induction k generalizing J with
    | zero => exact le_rfl
    | succ k ih =>
      have mass : L ≤ ∑ y ∈ free conf J, X y x := by
        have cover : ∑ y ∈ (free conf J)ᶜ, X y x ≤ Δ * m := by
          have sub : (free conf J)ᶜ ⊆ J.biUnion fun z => {y | conf z y} := by
            intro y hy
            simp only [free, compl_filter, mem_filter, mem_univ, true_and] at hy
            push Not at hy
            simpa using hy
          have c1 : ∑ y ∈ (free conf J)ᶜ, X y x ≤ #((free conf J)ᶜ) := by
            simpa using sum_le_sum (s := (free conf J)ᶜ) fun y _ => hX' y x
          have c2 : (#((free conf J)ᶜ) : ℝ) ≤ ∑ z ∈ J, (#{y | conf z y} : ℝ) := by
            exact_mod_cast (card_le_card sub).trans card_biUnion_le
          have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
          have c3 : ∑ z ∈ J, (#{y | conf z y} : ℝ) ≤ #J * (Δ * m / K) := by
            rw [← nsmul_eq_mul]
            exact sum_le_card_nsmul _ _ _ fun z _ => (le_div_iff₀ K0).mpr (hd z)
          have c4 : (#J : ℝ) * (Δ * m / K) ≤ Δ * m := by
            have : (#J : ℝ) ≤ K := by exact_mod_cast (by omega : #J ≤ K)
            calc _ ≤ (K : ℝ) * (Δ * m / K) := by gcongr
              _ = _ := by field_simp
          linarith
        have := sum_add_sum_compl (free conf J) fun y => X y x
        linarith
      calc
        L ^ (k + 1) = L * L ^ k := by ring
        _ ≤ (∑ y ∈ free conf J, X y x) * L ^ k := by gcongr
        _ ≤ _ := by
          rw [sum_mul]
          refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (ih _ ?_) (hX y x)
          rw [card_insert_of_notMem (notmem hy)]; omega
  have up (k : ℕ) (J : Finset Y) (hJ : Apart conf J) (hk : #J + k ≤ K) :
      E w (fun x => (∏ y ∈ J, X y x) * tuples X conf k J x) ≤ (∏ y ∈ J, p y) * S ^ k := by
    induction k generalizing J with
    | zero => simpa [tuples] using joint J (by omega) hJ
    | succ k ih =>
      calc
        _ = ∑ y ∈ free conf J, E w (fun x =>
            (∏ z ∈ insert y J, X z x) * tuples X conf k (insert y J) x) := by
          rw [← E_sum]
          congr 1; funext x
          rw [tuples, mul_sum]
          refine sum_congr rfl fun y hy => ?_
          rw [prod_insert (notmem hy)]; ring
        _ ≤ ∑ y ∈ free conf J, (∏ z ∈ insert y J, p z) * S ^ k := by
          refine sum_le_sum fun y hy => ih _ ?_ ?_
          · have hy' := (mem_filter.mp hy).2
            intro a ha b hb hab
            rw [mem_insert] at ha hb
            rcases ha with rfl | ha <;> rcases hb with rfl | hb
            · exact (hab rfl).elim
            · exact fun h => hy' b hb (hs _ _ h)
            · exact hy' a ha
            · exact hJ a ha b hb hab
          · rw [card_insert_of_notMem (notmem hy)]; omega
        _ = (∏ z ∈ J, p z) * S ^ k * ∑ y ∈ free conf J, p y := by
          rw [mul_sum]
          refine sum_congr rfl fun y hy => ?_
          rw [prod_insert (notmem hy)]; ring
        _ ≤ (∏ z ∈ J, p z) * S ^ k * S := by
          refine mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hp y)
            (mul_nonneg (prod_nonneg fun z _ => hp z) (pow_nonneg S0 k))
        _ = _ := by ring
  by_cases big : m < L
  · have : Pr w (fun x => S + 2 * Δ * m ≤ ∑ y, X y x) ≤ 0 := by
      rw [← E_const hw 0]
      refine E_mono hw fun x => (ind_neg ?_).le
      intro hx
      have : ∑ y, X y x ≤ m := by simpa [hm] using sum_le_sum (s := univ) fun y _ => hX' y x
      have : 0 < Δ * m := by positivity
      linarith
    exact this.trans (Real.exp_pos _).le
  · push Not at big
    have L0 : 0 < L := by positivity
    have main : L ^ K * Pr w (fun x => S + 2 * Δ * m ≤ ∑ y, X y x) ≤ S ^ K := by
      calc
        _ ≤ E w (fun x => tuples X conf K ∅ x) := by
          rw [Pr, ← E_mul]
          refine E_mono hw fun x => ?_
          by_cases hx : S + 2 * Δ * m ≤ ∑ y, X y x
          · rw [ind_pos hx, mul_one]; exact low K ∅ x hx (by simp)
          · rw [ind_neg hx, mul_zero]; exact tn _ _ _
        _ ≤ _ := by
          have := up K ∅ (by intro y hy; simp at hy) (by simp)
          simpa using this
    have ratio : S / L ≤ Real.exp (-Δ) := by
      have : S / L ≤ 1 - Δ := by
        rw [div_le_iff₀ L0]
        have : Δ * L ≤ Δ * m := by gcongr
        change S ≤ (1 - Δ) * L
        have e : L = S + Δ * m := rfl
        linarith
      linarith [Real.add_one_le_exp (-Δ)]
    calc
      _ ≤ S ^ K / L ^ K := by rw [le_div_iff₀ (by positivity)]; linarith
      _ = (S / L) ^ K := (div_pow _ _ _).symm
      _ ≤ Real.exp (-Δ) ^ K := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

end tail

end SpanningCube
