import Mathlib.Tactic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Digit dependence in sets with bounded sum multiplicities

This module formalizes Theorem 1 of `results/erdos-158-two-representations/boxes.md` and the two
consequences stated after it. For a set `A` in which every integer has at most three
representations `a + b` with `a ≤ b`, `digit_restriction` bounds the sum over the scales
`J ≤ j ≤ 2J` of the supremum of `|S|² 2^(-j) 2^(-2 I)`. Here `S` is a nonempty part of
`A ∩ [0, 2^j)` and `I` is the mutual information in bits of its low and high digits at a cut from
a divisibility chain, after any integer translation. `exceptional_scales` counts the scales with
little dependence, and `counterexample_digit_dependence` applies this to a set of positive lower
density on the square-root scale.

The proof is the two-dimensional case of the written argument. The general box estimate
(Theorem 2 of `boxes.md`, for `k` coordinates and multiplicity `g`) is not formalized.
-/

set_option linter.style.header false

namespace Erdos158TwoRepresentations.Boxes

/-! ## Rectangle counts -/

section Rectangles

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The labelled rectangles `((x, x'), (y, y'))` whose four corners lie in `E`. Degenerate
rectangles are included. -/
def rects (E : Finset (α × β)) : Finset ((α × α) × (β × β)) :=
  ((E.image Prod.fst ×ˢ E.image Prod.fst) ×ˢ (E.image Prod.snd ×ˢ E.image Prod.snd)).filter
    fun r => (r.1.1, r.2.1) ∈ E ∧ (r.1.2, r.2.1) ∈ E ∧ (r.1.1, r.2.2) ∈ E ∧ (r.1.2, r.2.2) ∈ E

lemma mem_rects {E : Finset (α × β)} {x x' : α} {y y' : β} : ((x, x'), (y, y')) ∈ rects E ↔
    (x, y) ∈ E ∧ (x', y) ∈ E ∧ (x, y') ∈ E ∧ (x', y') ∈ E := by
  simp only [rects, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists,
    exists_and_right, exists_eq_right, and_iff_right_iff_imp]
  rintro ⟨h1, h2, h3, h4⟩
  exact ⟨⟨⟨y, h1⟩, ⟨y, h2⟩⟩, ⟨x, h1⟩, ⟨x, h3⟩⟩

lemma rects_mono {E E' : Finset (α × β)} (h : E ⊆ E') : rects E ⊆ rects E' := by
  rintro ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ hr
  rw [mem_rects] at hr ⊢
  exact ⟨h hr.1, h hr.2.1, h hr.2.2.1, h hr.2.2.2⟩

/-- The rectangle form of a real matrix. -/
def form (U : Finset α) (V : Finset β) (F : α → β → ℝ) : ℝ :=
  ∑ p ∈ U ×ˢ U, (∑ y ∈ V, F p.1 y * F p.2 y) ^ 2

/-- The indicator matrix of a set of cells. -/
def ind (E : Finset (α × β)) (x : α) (y : β) : ℝ := if (x, y) ∈ E then 1 else 0

lemma ind_nonneg (E : Finset (α × β)) (x : α) (y : β) : 0 ≤ ind E x y := by
  unfold ind; split_ifs <;> norm_num

lemma card_rects {E : Finset (α × β)} {U : Finset α} {V : Finset β}
    (hU : E.image Prod.fst ⊆ U) (hV : E.image Prod.snd ⊆ V) :
    ((rects E).card : ℝ) = form U V (ind E) := by
  have h1 : rects E = ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter fun r =>
      (r.1.1, r.2.1) ∈ E ∧ (r.1.2, r.2.1) ∈ E ∧ (r.1.1, r.2.2) ∈ E ∧ (r.1.2, r.2.2) ∈ E := by
    ext ⟨⟨x, x'⟩, ⟨y, y'⟩⟩
    rw [mem_rects, Finset.mem_filter, iff_and_self]
    rintro ⟨h1, h2, h3, h4⟩
    simp only [Finset.mem_product]
    exact ⟨⟨hU (Finset.mem_image_of_mem Prod.fst h1), hU (Finset.mem_image_of_mem Prod.fst h2)⟩,
      hV (Finset.mem_image_of_mem Prod.snd h1), hV (Finset.mem_image_of_mem Prod.snd h3)⟩
  rw [h1, Finset.card_filter, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold ind
  split_ifs <;> simp_all

omit [DecidableEq α] [DecidableEq β] in
lemma sqrt_sum_add_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    √(∑ i ∈ s, (f i + g i) ^ 2) ≤ √(∑ i ∈ s, f i ^ 2) + √(∑ i ∈ s, g i ^ 2) := by
  have hf : 0 ≤ ∑ i ∈ s, f i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : 0 ≤ ∑ i ∈ s, g i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt s f g
  have h2 : ∑ i ∈ s, (f i + g i) ^ 2 =
      ∑ i ∈ s, f i ^ 2 + 2 * ∑ i ∈ s, f i * g i + ∑ i ∈ s, g i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, add_sq, Real.sq_sqrt hf, Real.sq_sqrt hg]
  linarith

omit [DecidableEq α] [DecidableEq β] in
/-- Summing a product over rows or over columns gives the same mixed form. -/
lemma mixed_eq (U : Finset α) (V : Finset β) (F G : α → β → ℝ) :
    ∑ p ∈ U ×ˢ U, (∑ y ∈ V, F p.1 y * G p.2 y) ^ 2 =
      ∑ r ∈ V ×ˢ V, (∑ x ∈ U, F x r.1 * F x r.2) * (∑ x ∈ U, G x r.1 * G x r.2) := by
  simp_rw [sq, Finset.sum_mul_sum, Finset.sum_product]
  calc ∑ x ∈ U, ∑ x' ∈ U, ∑ y ∈ V, ∑ y' ∈ V, F x y * G x' y * (F x y' * G x' y')
      = ∑ x ∈ U, ∑ y ∈ V, ∑ y' ∈ V, ∑ x' ∈ U, F x y * G x' y * (F x y' * G x' y') := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y ∈ V, ∑ y' ∈ V, ∑ x ∈ U, ∑ x' ∈ U, F x y * G x' y * (F x y' * G x' y') := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring

omit [DecidableEq α] [DecidableEq β] in
lemma form_transpose (U : Finset α) (V : Finset β) (F : α → β → ℝ) :
    form U V F = ∑ r ∈ V ×ˢ V, (∑ x ∈ U, F x r.1 * F x r.2) ^ 2 := by
  rw [form, mixed_eq]; exact Finset.sum_congr rfl fun _ _ => (sq _).symm

omit [DecidableEq α] [DecidableEq β] in
/-- Cauchy–Schwarz for the mixed form. -/
lemma mixed_le (U : Finset α) (V : Finset β) (F G : α → β → ℝ) :
    √(∑ p ∈ U ×ˢ U, (∑ y ∈ V, F p.1 y * G p.2 y) ^ 2) ≤ √√(form U V F) * √√(form U V G) := by
  rw [mixed_eq, ← Real.sqrt_mul (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [form_transpose U V F, form_transpose U V G]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

omit [DecidableEq α] [DecidableEq β] in
/-- The fourth root of the rectangle form obeys the triangle inequality. -/
lemma form_add_le (U : Finset α) (V : Finset β) (F G : α → β → ℝ) :
    √√(form U V fun x y => F x y + G x y) ≤ √√(form U V F) + √√(form U V G) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : form U V (fun x y => F x y + G x y) = ∑ p ∈ U ×ˢ U,
      ((∑ y ∈ V, F p.1 y * F p.2 y + ∑ y ∈ V, F p.1 y * G p.2 y) +
        (∑ y ∈ V, G p.1 y * F p.2 y + ∑ y ∈ V, G p.1 y * G p.2 y)) ^ 2 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h1]
  refine (sqrt_sum_add_le _ _ _).trans ?_
  refine (add_le_add (sqrt_sum_add_le _ _ _) (sqrt_sum_add_le _ _ _)).trans ?_
  have hFG := mixed_le U V F G
  have hGF := mixed_le U V G F
  have hFF := mixed_le U V F F
  have hGG := mixed_le U V G G
  calc _ ≤ (√√(form U V F) * √√(form U V F) + √√(form U V F) * √√(form U V G)) +
        (√√(form U V G) * √√(form U V F) + √√(form U V G) * √√(form U V G)) := by gcongr
    _ = _ := by ring

omit [DecidableEq α] [DecidableEq β] in
lemma form_mono {U : Finset α} {V : Finset β} {F G : α → β → ℝ} (h0 : ∀ x y, 0 ≤ F x y)
    (h : ∀ x y, F x y ≤ G x y) : form U V F ≤ form U V G := by
  refine Finset.sum_le_sum fun p _ => ?_
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun y _ => mul_nonneg (h0 _ _) (h0 _ _)) ?_ 2
  exact Finset.sum_le_sum fun y _ => mul_le_mul (h _ _) (h _ _) (h0 _ _) ((h0 _ _).trans (h _ _))

/-- The fourth root of the number of rectangles. -/
noncomputable def root (E : Finset (α × β)) : ℝ := √√((rects E).card : ℝ)

lemma root_nonneg (E : Finset (α × β)) : 0 ≤ root E := Real.sqrt_nonneg _

lemma root_pow (E : Finset (α × β)) : root E ^ 4 = (rects E).card := by
  rw [root, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]

lemma root_union_le (E E' : Finset (α × β)) : root (E ∪ E') ≤ root E + root E' := by
  set U := (E ∪ E').image Prod.fst
  set V := (E ∪ E').image Prod.snd
  have h1 : E ⊆ E ∪ E' := Finset.subset_union_left
  have h2 : E' ⊆ E ∪ E' := Finset.subset_union_right
  rw [root, root, root, card_rects (U := U) (V := V) subset_rfl subset_rfl,
    card_rects (U := U) (V := V) (Finset.image_subset_image h1) (Finset.image_subset_image h1),
    card_rects (U := U) (V := V) (Finset.image_subset_image h2) (Finset.image_subset_image h2)]
  refine le_trans ?_ (form_add_le U V (ind E) (ind E'))
  refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (form_mono (ind_nonneg _) fun x y => ?_))
  unfold ind
  simp only [Finset.mem_union]
  split_ifs <;> simp_all

lemma root_mono {E E' : Finset (α × β)} (h : E ⊆ E') : root E ≤ root E' :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast Finset.card_le_card (rects_mono h)))

lemma root_biUnion_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (E : ι → Finset (α × β)) :
    root (s.biUnion E) ≤ ∑ i ∈ s, root (E i) := by
  induction s using Finset.induction_on with
  | empty => simp [root, rects]
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (root_union_le _ _).trans (add_le_add le_rfl ih)

/-! ## From entropy to rectangles -/

/-- The entropy in bits of `f` at a uniform point of `S`. -/
noncomputable def entropy {γ δ : Type*} [DecidableEq δ] (S : Finset γ) (f : γ → δ) : ℝ :=
  -∑ v ∈ S.image f, ((S.filter fun a => f a = v).card / S.card : ℝ) *
    Real.logb 2 ((S.filter fun a => f a = v).card / S.card : ℝ)

omit [DecidableEq α] [DecidableEq β] in
lemma sum_logb_eq {γ δ : Type*} [DecidableEq δ] (S : Finset γ) (hS : S.Nonempty) (f : γ → δ) :
    ∑ a ∈ S, Real.logb 2 ((S.filter fun a' => f a' = f a).card / S.card : ℝ) =
      -(S.card * entropy S f) := by
  have hm : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [Finset.sum_comp (fun v => Real.logb 2 ((S.filter fun a' => f a' = v).card / S.card : ℝ)) f,
    entropy, mul_neg, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul]; field_simp

/-- Rectangles are at least as frequent as the entropies of the two coordinates require. -/
lemma entropy_le_rects (E : Finset (α × β)) (hE : E.Nonempty) :
    (E.card : ℝ) ^ 2 * (2 : ℝ) ^ (-2 * (entropy E Prod.fst + entropy E Prod.snd -
      Real.logb 2 E.card)) ≤ (rects E).card := by
  set m : ℝ := (E.card : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast hE.card_pos
  set U := E.image Prod.fst
  set V := E.image Prod.snd
  let μ : α → ℝ := fun x => (E.filter fun p => p.1 = x).card / m
  let ν : β → ℝ := fun y => (E.filter fun p => p.2 = y).card / m
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => by positivity
  have hν0 : ∀ y, 0 ≤ ν y := fun y => by positivity
  have hμpos : ∀ p ∈ E, 0 < μ p.1 := fun p hp => div_pos
    (Nat.cast_pos.2 (Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩)) hm0
  have hνpos : ∀ p ∈ E, 0 < ν p.2 := fun p hp => div_pos
    (Nat.cast_pos.2 (Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩)) hm0
  have hμ1 : ∑ x ∈ U, μ x = 1 := by
    rw [← Finset.sum_div, div_eq_one_iff_eq hm0.ne', hm,
      Finset.card_eq_sum_card_image Prod.fst E]
    push_cast; rfl
  have hν1 : ∑ y ∈ V, ν y = 1 := by
    rw [← Finset.sum_div, div_eq_one_iff_eq hm0.ne', hm,
      Finset.card_eq_sum_card_image Prod.snd E]
    push_cast; rfl
  set T : ℝ := ∑ p ∈ E, √(μ p.1) * √(ν p.2) with hT
  -- the lower bound by the arithmetic and geometric means
  have hlow : m * (2 : ℝ) ^ (-(entropy E Prod.fst + entropy E Prod.snd) / 2) ≤ T := by
    set h : ℝ := -(entropy E Prod.fst + entropy E Prod.snd) / 2 with hh
    let ℓ : α × β → ℝ := fun p => (Real.logb 2 (μ p.1) + Real.logb 2 (ν p.2)) / 2
    have hsum : ∑ p ∈ E, ℓ p = m * h := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, sum_logb_eq E hE Prod.fst,
        sum_logb_eq E hE Prod.snd, hh]
      ring
    have hterm : ∀ p ∈ E, √(μ p.1) * √(ν p.2) = 2 ^ ℓ p := by
      intro p hp
      have h1 : (2 : ℝ) ^ ℓ p = ((2 : ℝ) ^ Real.logb 2 (μ p.1) * 2 ^ Real.logb 2 (ν p.2)) ^
          (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [h1, Real.rpow_logb (by norm_num) (by norm_num) (hμpos p hp),
        Real.rpow_logb (by norm_num) (by norm_num) (hνpos p hp), ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (hμ0 _)]
    have hconv : ∀ p, (2 : ℝ) ^ h * (1 + Real.log 2 * (ℓ p - h)) ≤ 2 ^ ℓ p := by
      intro p
      rw [show (2 : ℝ) ^ ℓ p = 2 ^ h * 2 ^ (ℓ p - h) by
        rw [← Real.rpow_add (by norm_num)]; ring_nf]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.rpow_def_of_pos (by norm_num)]
      linarith [Real.add_one_le_exp (Real.log 2 * (ℓ p - h))]
    calc m * (2 : ℝ) ^ h = ∑ p ∈ E, (2 : ℝ) ^ h * (1 + Real.log 2 * (ℓ p - h)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
            hsum]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← hm]
          ring
      _ ≤ ∑ p ∈ E, (2 : ℝ) ^ ℓ p := Finset.sum_le_sum fun p _ => hconv p
      _ = T := (Finset.sum_congr rfl hterm).symm
  -- the upper bound by two applications of Cauchy-Schwarz
  have hT2 : T = ∑ x ∈ U, √(μ x) * ∑ y ∈ V, ind E x y * √(ν y) := by
    have hEsub : E ⊆ U ×ˢ V := fun p hp => Finset.mem_product.2
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product', hT, ← Finset.sum_subset hEsub]
    · exact Finset.sum_congr rfl fun p hp => by simp [ind, hp]
    · intro p _ hp; simp [ind, hp]
  have hstep1 : T ^ 2 ≤ ∑ x ∈ U, (∑ y ∈ V, ind E x y * √(ν y)) ^ 2 := by
    rw [hT2]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hμ0 x), hμ1, one_mul]
  have hstep2 : ∑ x ∈ U, (∑ y ∈ V, ind E x y * √(ν y)) ^ 2 =
      ∑ r ∈ V ×ˢ V, (√(ν r.1) * √(ν r.2)) * ∑ x ∈ U, ind E x r.1 * ind E x r.2 := by
    simp_rw [sq, Finset.sum_mul_sum, Finset.sum_product, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x _ => by ring
  have hstep3 : (∑ r ∈ V ×ˢ V, (√(ν r.1) * √(ν r.2)) * ∑ x ∈ U, ind E x r.1 * ind E x r.2) ^ 2 ≤
      (rects E).card := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [card_rects (U := U) (V := V) subset_rfl subset_rfl, form_transpose]
    have : ∑ r ∈ V ×ˢ V, (√(ν r.1) * √(ν r.2)) ^ 2 = 1 := by
      simp_rw [mul_pow, Real.sq_sqrt (hν0 _)]
      rw [Finset.sum_product, ← Finset.sum_mul_sum, hν1, one_mul]
    rw [this, one_mul]
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun p _ => by positivity
  calc m ^ 2 * (2 : ℝ) ^ (-2 * (entropy E Prod.fst + entropy E Prod.snd - Real.logb 2 m))
      = (m * (2 : ℝ) ^ (-(entropy E Prod.fst + entropy E Prod.snd) / 2)) ^ 4 := by
        have h1 : (2 : ℝ) ^ (-2 * (entropy E Prod.fst + entropy E Prod.snd - Real.logb 2 m)) =
            2 ^ (-(entropy E Prod.fst + entropy E Prod.snd) / 2 * (4 : ℕ)) *
              2 ^ (Real.logb 2 m * (2 : ℕ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
        rw [h1, Real.rpow_mul (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast,
          Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hm0]
        ring
    _ ≤ T ^ 4 := pow_le_pow_left₀ (by positivity) hlow 4
    _ = (T ^ 2) ^ 2 := pow_mul T 2 2
    _ ≤ (∑ x ∈ U, (∑ y ∈ V, ind E x y * √(ν y)) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg T) hstep1 2
    _ ≤ _ := by rw [hstep2]; exact hstep3

/-! ## Restricting pairs of coordinates -/

omit [DecidableEq α] in
lemma sq_sum_le_classes {ι : Type*} [DecidableEq ι] (U : Finset α) (φ : α → ι) (g : α → ℕ) :
    (∑ x ∈ U, g x) ^ 2 ≤ (U.image φ).card *
      ∑ p ∈ U ×ˢ U, if φ p.1 = φ p.2 then g p.1 * g p.2 else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := U) (t := U.image φ) (g := φ)
    (fun x hx => Finset.mem_image_of_mem φ hx) g]
  refine sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
  simp_rw [sq, Finset.sum_mul_sum, Finset.sum_filter, Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_eq_single_of_mem (φ x) (Finset.mem_image_of_mem φ hx)]
  · simp [eq_comm]
  · intro a _ ha; simp [ha.symm]

/-- Requiring opposite corners to share a class on each axis costs at most the numbers of
classes. -/
lemma rects_le_restrict {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (E : Finset (α × β))
    (φ : α → ι) (ψ : β → κ) :
    (rects E).card ≤ ((E.image Prod.fst).image φ).card * (((E.image Prod.snd).image ψ).card *
      ((rects E).filter fun r => φ r.1.1 = φ r.1.2 ∧ ψ r.2.1 = ψ r.2.2).card) := by
  set U := E.image Prod.fst with hU
  set V := E.image Prod.snd with hV
  let G : α × α → β × β → ℕ := fun p r =>
    if (p.1, r.1) ∈ E ∧ (p.2, r.1) ∈ E ∧ (p.1, r.2) ∈ E ∧ (p.2, r.2) ∈ E then 1 else 0
  let g : β × β → α → ℕ := fun r x => if (x, r.1) ∈ E ∧ (x, r.2) ∈ E then 1 else 0
  let h : α × α → β → ℕ := fun p y => if (p.1, y) ∈ E ∧ (p.2, y) ∈ E then 1 else 0
  have hg : ∀ p r, g r p.1 * g r p.2 = G p r := by
    intro p r; simp only [g, G]; split_ifs <;> simp_all
  have hh : ∀ p r, h p r.1 * h p r.2 = G p r := by
    intro p r; simp only [h, G]; split_ifs <;> simp_all
  have e1 : (rects E).card = ∑ r ∈ V ×ˢ V, ∑ p ∈ U ×ˢ U, G p r := by
    rw [rects, Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  have e2 : ((rects E).filter fun r => φ r.1.1 = φ r.1.2 ∧ ψ r.2.1 = ψ r.2.2).card =
      ∑ p ∈ U ×ˢ U, if φ p.1 = φ p.2 then
        ∑ r ∈ V ×ˢ V, (if ψ r.1 = ψ r.2 then G p r else 0) else 0 := by
    rw [rects, Finset.filter_filter, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp only [G]; split_ifs <;> simp_all
    · exact Finset.sum_eq_zero fun r _ => by simp [hp]
  rw [e1, e2]
  calc ∑ r ∈ V ×ˢ V, ∑ p ∈ U ×ˢ U, G p r = ∑ r ∈ V ×ˢ V, (∑ x ∈ U, g r x) ^ 2 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
        exact Finset.sum_congr rfl fun p _ => (hg p r).symm
    _ ≤ ∑ r ∈ V ×ˢ V, (U.image φ).card *
          ∑ p ∈ U ×ˢ U, if φ p.1 = φ p.2 then g r p.1 * g r p.2 else 0 :=
        Finset.sum_le_sum fun r _ => sq_sum_le_classes U φ (g r)
    _ = (U.image φ).card * ∑ p ∈ U ×ˢ U,
          if φ p.1 = φ p.2 then (∑ y ∈ V, h p y) ^ 2 else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
          exact Finset.sum_congr rfl fun r _ => by rw [hg, hh]
        · simp
    _ ≤ (U.image φ).card * ∑ p ∈ U ×ˢ U, if φ p.1 = φ p.2 then (V.image ψ).card *
          ∑ r ∈ V ×ˢ V, (if ψ r.1 = ψ r.2 then G p r else 0) else 0 := by
        refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun p _ => ?_)
        split_ifs
        · refine (sq_sum_le_classes V ψ (h p)).trans (le_of_eq ?_)
          simp_rw [hh]
        · exact le_rfl
    _ = _ := by
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp

end Rectangles

/-! ## Sums and shapes in a set with bounded multiplicities -/

/-- Every integer has at most `g` representations `a + b` with `a, b ∈ A` and `a ≤ b`. -/
def AtMost (g : ℕ) (A : Set ℕ) : Prop :=
  ∀ n : ℕ, {x : ℕ × ℕ | x.1 ∈ A ∧ x.2 ∈ A ∧ x.1 ≤ x.2 ∧ x.1 + x.2 = n}.encard ≤ g

/-- A finite list of sorted representations of one integer has at most `g` entries. -/
lemma AtMost.card_le {g : ℕ} {A : Set ℕ} (hA : AtMost g A) (R : Finset (ℕ × ℕ)) (n : ℕ)
    (hR : ∀ x ∈ R, x.1 ∈ A ∧ x.2 ∈ A ∧ x.1 ≤ x.2 ∧ x.1 + x.2 = n) : R.card ≤ g := by
  have h1 : (R : Set (ℕ × ℕ)) ⊆ {x | x.1 ∈ A ∧ x.2 ∈ A ∧ x.1 ≤ x.2 ∧ x.1 + x.2 = n} :=
    fun x hx => hR x (Finset.mem_coe.1 hx)
  have h2 := (Set.encard_le_encard h1).trans (hA n)
  rw [Set.encard_coe_eq_coe_finsetCard] at h2
  exact_mod_cast h2

lemma AtMost.mono {g g' : ℕ} {A : Set ℕ} (hA : AtMost g A) (h : g ≤ g') : AtMost g' A :=
  fun n => (hA n).trans (by exact_mod_cast h)

/-- The sum bound: a finite subset has at most `√(6 |T|)` elements if its sums lie in `T`. -/
lemma AtMost.sq_card_le {A : Set ℕ} (hA : AtMost 3 A) {F T : Finset ℕ} (hF : ∀ a ∈ F, a ∈ A)
    (hT : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ T) : F.card ^ 2 ≤ 6 * T.card := by
  rw [sq, ← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun x : ℕ × ℕ => x.1 + x.2)
    (fun x hx => hT _ (Finset.mem_product.1 hx).1 _ (Finset.mem_product.1 hx).2) 6 fun n _ => ?_
  set S := (F ×ˢ F).filter fun x : ℕ × ℕ => x.1 + x.2 = n with hS
  have h1 : (S.filter fun x => x.1 ≤ x.2).card ≤ 3 := hA.card_le _ n fun x hx => by
    have h := Finset.mem_filter.1 hx
    have h' := Finset.mem_filter.1 h.1
    have h'' := Finset.mem_product.1 h'.1
    exact ⟨hF _ h''.1, hF _ h''.2, h.2, h'.2⟩
  have h2 : (S.filter fun x => ¬ x.1 ≤ x.2).card ≤ 3 := by
    rw [← Finset.card_image_of_injective _ Prod.swap_injective]
    refine hA.card_le _ n fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have h := Finset.mem_filter.1 hy
    have h' := Finset.mem_filter.1 h.1
    have h'' := Finset.mem_product.1 h'.1
    exact ⟨hF _ h''.2, hF _ h''.1, (not_le.1 h.2).le, (add_comm _ _).trans h'.2⟩
  have := Finset.card_filter_add_card_filter_not (s := S) (fun x : ℕ × ℕ => x.1 ≤ x.2)
  omega

/-- A shape `{0, d, e, d + e}` with four distinct points has at most nine translates in `A`. -/
lemma AtMost.card_translates {A : Set ℕ} (hA : AtMost 3 A) {Z : Finset ℕ} {d e : ℕ} (hd : 0 < d)
    (hde : d < e) (hZ : ∀ z ∈ Z, z ∈ A ∧ z + d ∈ A ∧ z + e ∈ A ∧ z + d + e ∈ A) :
    Z.card ≤ 9 := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  have hsub : Z ⊆ {z, z + d, z - d, z + e, z - e, z + (e - d), z - (e - d), z + (d + e),
      z - (d + e)} := by
    intro w hw
    by_contra hcon
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcon
    obtain ⟨z1, z2, z3, z4⟩ := hZ z hz
    obtain ⟨w1, w2, w3, w4⟩ := hZ w hw
    let s : ℕ → ℕ → ℕ × ℕ := fun a b => (min a b, max a b)
    have hs : ∀ a b, a ∈ A → b ∈ A → a + b = z + w + d + e →
        (s a b).1 ∈ A ∧ (s a b).2 ∈ A ∧ (s a b).1 ≤ (s a b).2 ∧
          (s a b).1 + (s a b).2 = z + w + d + e := by
      intro a b ha hb hab
      simp only [s]
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right h]; exact ⟨ha, hb, h, hab⟩
      · rw [min_eq_right h, max_eq_left h]; exact ⟨hb, ha, h, by omega⟩
    have h4 := hA.card_le {s z (w + d + e), s (z + d) (w + e), s (z + e) (w + d),
      s (z + d + e) w} (z + w + d + e) (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hs _ _ z1 w4 (by omega)
        · exact hs _ _ z2 w3 (by omega)
        · exact hs _ _ z3 w2 (by omega)
        · exact hs _ _ z4 w1 (by omega))
    have ne : ∀ a b a' b', a + b = a' + b' → a ≠ a' → a ≠ b' → s a b ≠ s a' b' := by
      intro a b a' b' h h1 h2 h3
      have := (Prod.mk.inj h3).1
      omega
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] at h4
    · omega
    · simp only [Finset.mem_singleton]
      exact ne _ _ _ _ (by omega) (by omega) (by omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne _ _ _ _ (by omega) (by omega) (by omega),
        ne _ _ _ _ (by omega) (by omega) (by omega)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne _ _ _ _ (by omega) (by omega) (by omega),
        ne _ _ _ _ (by omega) (by omega) (by omega),
        ne _ _ _ _ (by omega) (by omega) (by omega)⟩
  refine (Finset.card_le_card hsub).trans ?_
  iterate 8 refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

/-! ## Charts -/

/-- The low and high parts of `n + t` at the place value `M`. -/
def chart (M : ℕ) (t : ℤ) (n : ℕ) : ℤ × ℤ := (((n : ℤ) + t) % M, ((n : ℤ) + t) / M)

lemma chart_eq {M : ℕ} {t : ℤ} {n : ℕ} {x y : ℤ} (h : chart M t n = (x, y)) :
    (n : ℤ) = x + M * y - t := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  have := Int.emod_add_mul_ediv ((n : ℤ) + t) M
  linarith

lemma chart_injective (M : ℕ) (t : ℤ) : Function.Injective (chart M t) := by
  intro n n' h
  have h1 := chart_eq (n := n) (x := (chart M t n).1) (y := (chart M t n).2) rfl
  have h2 := chart_eq (n := n') (x := (chart M t n).1) (y := (chart M t n).2) h.symm
  exact_mod_cast h1.trans h2.symm

open Classical in
/-- The elements of `A` in `[2^(i-1), 2^i)`. -/
noncomputable def blk (A : Set ℕ) (i : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ (i - 1)) (2 ^ i)).filter fun n => n ∈ A

lemma mem_blk {A : Set ℕ} {i n : ℕ} : n ∈ blk A i ↔ (2 ^ (i - 1) ≤ n ∧ n < 2 ^ i) ∧ n ∈ A := by
  classical
  rw [blk, Finset.mem_filter, Finset.mem_Ico]

/-- The occupied cells of one block in a chart. -/
noncomputable def cells (A : Set ℕ) (i M : ℕ) (t : ℤ) : Finset (ℤ × ℤ) :=
  (blk A i).image (chart M t)

lemma mem_cells {A : Set ℕ} {i M : ℕ} {t : ℤ} {p : ℤ × ℤ} :
    p ∈ cells A i M t ↔ ∃ n ∈ blk A i, chart M t n = p := Finset.mem_image

lemma card_prefix {A : Set ℕ} (hA : AtMost 3 A) {F : Finset ℕ} {K : ℕ} (hF : ∀ a ∈ F, a ∈ A)
    (hK : ∀ a ∈ F, a < K) : F.card ^ 2 ≤ 12 * K := by
  have := hA.sq_card_le hF (T := Finset.range (2 * K)) fun a ha b hb => by
    have := hK a ha; have := hK b hb
    exact Finset.mem_range.2 (by omega)
  rw [Finset.card_range] at this
  omega

lemma card_cells_sq {A : Set ℕ} (hA : AtMost 3 A) (i M : ℕ) (t : ℤ) :
    (cells A i M t).card ^ 2 ≤ 12 * 2 ^ i := by
  rw [cells, Finset.card_image_of_injective _ (chart_injective M t)]
  exact card_prefix hA (fun a ha => (mem_blk.1 ha).2) fun a ha => (mem_blk.1 ha).1.2

/-- The size of one column. -/
lemma card_column {A : Set ℕ} (hA : AtMost 3 A) {i M : ℕ} (t x : ℤ) :
    ((cells A i M t).filter fun p => p.1 = x).card ^ 2 ≤ 6 * (2 ^ (i + 1) / M + 1) := by
  classical
  set F := (blk A i).filter fun n => (chart M t n).1 = x with hF
  have h1 : (cells A i M t).filter (fun p => p.1 = x) = F.image (chart M t) := by
    rw [cells, Finset.filter_image]
  rw [h1, Finset.card_image_of_injective _ (chart_injective M t)]
  set T := (F ×ˢ F).image fun p => p.1 + p.2 with hT
  have h2 := hA.sq_card_le (F := F) (T := T)
    (fun a ha => (mem_blk.1 (Finset.mem_filter.1 ha).1).2)
    (fun a ha b hb => Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩)
  refine h2.trans (Nat.mul_le_mul_left _ ?_)
  rw [← Finset.card_range (2 ^ (i + 1) / M + 1)]
  have hmem : ∀ s ∈ T, s < 2 ^ (i + 1) ∧ ((s : ℤ) + 2 * t) % M = (2 * x) % M := by
    intro s hs
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
    have ha := Finset.mem_filter.1 ha
    have hb := Finset.mem_filter.1 hb
    have := (mem_blk.1 ha.1).1.2
    have := (mem_blk.1 hb.1).1.2
    have ha2 : ((a : ℤ) + t) % M = x := ha.2
    have hb2 : ((b : ℤ) + t) % M = x := hb.2
    refine ⟨by simp only [pow_succ]; omega, ?_⟩
    push_cast
    rw [show (a : ℤ) + b + 2 * t = (a + t) + (b + t) by ring, two_mul, Int.add_emod, ha2, hb2]
  refine Finset.card_le_card_of_injOn (fun s => s / M) ?_ ?_
  · intro s hs
    exact Finset.mem_coe.2 (Finset.mem_range_succ_iff.2
      (Nat.div_le_div_right (hmem s (Finset.mem_coe.1 hs)).1.le))
  · intro s hs s' hs' h
    have e : ((s : ℤ) + 2 * t) % M = ((s' : ℤ) + 2 * t) % M :=
      (hmem s (Finset.mem_coe.1 hs)).2.trans (hmem s' (Finset.mem_coe.1 hs')).2.symm
    have e1 : (s : ℤ) % M = (s' : ℤ) % M := Int.emod_add_cancel_right (2 * t) |>.1 e
    have e2 : s % M = s' % M := by exact_mod_cast e1
    simp only at h
    rw [← Nat.div_add_mod s M, ← Nat.div_add_mod s' M, h, e2]

/-- The size of one row. -/
lemma card_row {A : Set ℕ} (hA : AtMost 3 A) {i M : ℕ} (hM : 0 < M) (t y : ℤ) :
    ((cells A i M t).filter fun p => p.2 = y).card ^ 2 ≤ 12 * M := by
  classical
  set F := (blk A i).filter fun n => (chart M t n).2 = y with hF
  have h1 : (cells A i M t).filter (fun p => p.2 = y) = F.image (chart M t) := by
    rw [cells, Finset.filter_image]
  rw [h1, Finset.card_image_of_injective _ (chart_injective M t)]
  set T := (F ×ˢ F).image fun p => p.1 + p.2 with hT
  have h2 := hA.sq_card_le (F := F) (T := T)
    (fun a ha => (mem_blk.1 (Finset.mem_filter.1 ha).1).2)
    (fun a ha b hb => Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩)
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h3 : T.card ≤ 2 * M := by
    rw [← Finset.card_range (2 * M)]
    have hmem : ∀ s ∈ T, 0 ≤ (s : ℤ) + 2 * t - 2 * (M * y) ∧
        (s : ℤ) + 2 * t - 2 * (M * y) < 2 * M := by
      intro s hs
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
      have key : ∀ a ∈ F, 0 ≤ (a : ℤ) + t - M * y ∧ (a : ℤ) + t - M * y < M := by
        intro a ha
        have ha2 : ((a : ℤ) + t) / M = y := (Finset.mem_filter.1 ha).2
        have h1 := Int.emod_add_mul_ediv ((a : ℤ) + t) M
        have h2 := Int.emod_nonneg ((a : ℤ) + t) hM'.ne'
        have h3 := Int.emod_lt_of_pos ((a : ℤ) + t) hM'
        rw [ha2] at h1
        constructor <;> linarith
      have ha := key a ha
      have hb := key b hb
      push_cast
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    refine Finset.card_le_card_of_injOn (fun s => ((s : ℤ) + 2 * t - 2 * (M * y)).toNat) ?_ ?_
    · intro s hs
      have := hmem s (Finset.mem_coe.1 hs)
      refine Finset.mem_coe.2 (Finset.mem_range.2 ?_)
      change ((s : ℤ) + 2 * t - 2 * (M * y)).toNat < 2 * M
      omega
    · intro s hs s' hs' h
      have h1 := hmem s (Finset.mem_coe.1 hs)
      have h2 := hmem s' (Finset.mem_coe.1 hs')
      simp only at h
      omega
  omega

/-- The degenerate rectangles. -/
def flat (E : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (rects E).filter fun r => r.1.1 = r.1.2 ∨ r.2.1 = r.2.2

lemma card_flat_le {E : Finset (ℤ × ℤ)} {c r : ℕ} (hc : ∀ x, (E.filter fun p => p.1 = x).card ≤ c)
    (hr : ∀ y, (E.filter fun p => p.2 = y).card ≤ r) : (flat E).card ≤ E.card * c + E.card * r := by
  have h1 : flat E ⊆ ((rects E).filter fun q => q.1.1 = q.1.2) ∪
      ((rects E).filter fun q => q.2.1 = q.2.2) := by
    intro q hq
    have hq := Finset.mem_filter.1 hq
    exact Finset.mem_union.2 (hq.2.imp (fun h => Finset.mem_filter.2 ⟨hq.1, h⟩)
      fun h => Finset.mem_filter.2 ⟨hq.1, h⟩)
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · calc _ ≤ (E.sigma fun p => E.filter fun p' => p'.1 = p.1).card := by
          refine Finset.card_le_card_of_injOn (fun q => ⟨(q.1.1, q.2.1), (q.1.1, q.2.2)⟩) ?_ ?_
          · rintro ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ hq
            have hq := mem_rects.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).1
            exact Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨hq.1, Finset.mem_filter.2 ⟨hq.2.2.1, rfl⟩⟩)
          · rintro ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ hq ⟨⟨u, u'⟩, ⟨v, v'⟩⟩ hq' h
            have h1 : x = x' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
            have h2 : u = u' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq')).2
            simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
            simp only [Prod.mk.injEq]
            omega
      _ = ∑ p ∈ E, (E.filter fun p' => p'.1 = p.1).card := Finset.card_sigma _ _
      _ ≤ ∑ _p ∈ E, c := Finset.sum_le_sum fun p _ => hc p.1
      _ = _ := by simp
  · calc _ ≤ (E.sigma fun p => E.filter fun p' => p'.2 = p.2).card := by
          refine Finset.card_le_card_of_injOn (fun q => ⟨(q.1.1, q.2.1), (q.1.2, q.2.1)⟩) ?_ ?_
          · rintro ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ hq
            have hq := mem_rects.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).1
            exact Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨hq.1, Finset.mem_filter.2 ⟨hq.2.1, rfl⟩⟩)
          · rintro ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ hq ⟨⟨u, u'⟩, ⟨v, v'⟩⟩ hq' h
            have h1 : y = y' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
            have h2 : v = v' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq')).2
            simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
            simp only [Prod.mk.injEq]
            omega
      _ = ∑ p ∈ E, (E.filter fun p' => p'.2 = p.2).card := Finset.card_sigma _ _
      _ ≤ ∑ _p ∈ E, r := Finset.sum_le_sum fun p _ => hr p.2
      _ = _ := by simp

/-- Degenerate rectangles are rare when the cut stays away from both ends of the digits. -/
lemma card_flat_cells {A : Set ℕ} (hA : AtMost 3 A) {i M : ℕ} (t : ℤ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hM : 0 < M) (h1 : 1 ≤ τ ^ 2 * M) (h2 : (M : ℝ) ≤ τ ^ 2 * 2 ^ i) :
    ((flat (cells A i M t)).card : ℝ) ≤ 36 * (τ * 2 ^ i) := by
  set E := cells A i M t with hE
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hMi : (M : ℝ) ≤ 2 ^ i := h2.trans (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ hτ hτ1))
  set p : ℝ := √(2 ^ i) with hp
  have hp2 : p ^ 2 = 2 ^ i := Real.sq_sqrt (by positivity)
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hEc : (E.card : ℝ) ≤ 4 * p := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : (E.card : ℝ) ^ 2 ≤ 12 * 2 ^ i := by exact_mod_cast card_cells_sq hA i M t
    rw [mul_pow, hp2]; linarith [show (0 : ℝ) < 2 ^ i by positivity]
  have hcol : ∀ x, (E.filter fun q => q.1 = x).card ≤ ⌊5 * (τ * p)⌋₊ := by
    intro x
    refine Nat.le_floor (le_of_sq_le_sq ?_ (by positivity))
    have h3 : (((E.filter fun q => q.1 = x).card : ℕ) : ℝ) ^ 2 ≤
        6 * ((2 ^ (i + 1) / M : ℕ) + 1) := by exact_mod_cast card_column hA t x
    have h4 : ((2 ^ (i + 1) / M : ℕ) : ℝ) ≤ 2 ^ (i + 1) / M := by
      exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 2 ^ (i + 1)) (n := M)
    have h5 : (2 : ℝ) ^ i / M ≤ τ ^ 2 * 2 ^ i := by
      rw [div_le_iff₀ hM']
      nlinarith [show (0 : ℝ) < 2 ^ i by positivity]
    have h6 : (1 : ℝ) ≤ 2 ^ i / M := by rwa [le_div_iff₀ hM', one_mul]
    have h7 : (2 : ℝ) ^ (i + 1) / M = 2 * (2 ^ i / M) := by rw [pow_succ]; ring
    rw [mul_pow, mul_pow, hp2]
    linarith
  have hrow : ∀ y, (E.filter fun q => q.2 = y).card ≤ ⌊4 * (τ * p)⌋₊ := by
    intro y
    refine Nat.le_floor (le_of_sq_le_sq ?_ (by positivity))
    have h3 : (((E.filter fun q => q.2 = y).card : ℕ) : ℝ) ^ 2 ≤ 12 * M := by
      exact_mod_cast card_row hA hM t y
    rw [mul_pow, mul_pow, hp2]
    linarith [hM']
  have h3 : ((flat E).card : ℝ) ≤ E.card * ⌊5 * (τ * p)⌋₊ + E.card * ⌊4 * (τ * p)⌋₊ := by
    exact_mod_cast card_flat_le hcol hrow
  have h4 := Nat.floor_le (show 0 ≤ 5 * (τ * p) by positivity)
  have h5 := Nat.floor_le (show 0 ≤ 4 * (τ * p) by positivity)
  calc ((flat E).card : ℝ) ≤ E.card * ⌊5 * (τ * p)⌋₊ + E.card * ⌊4 * (τ * p)⌋₊ := h3
    _ ≤ (4 * p) * (5 * (τ * p)) + (4 * p) * (4 * (τ * p)) := by gcongr
    _ = 36 * (τ * p ^ 2) := by ring
    _ = _ := by rw [hp2]

/-! ## Rectangles whose steps lie on common lists -/

/-- The class of a vertical coordinate: its residue modulo `s` and its interval of length
`s * H`. -/
def yClass (s H : ℕ) (y : ℤ) : ℤ × ℤ := (y % s, y / ((s * H : ℕ) : ℤ))

/-- The nondegenerate rectangles that survive the restriction of both axes. -/
noncomputable def good (A : Set ℕ) (i M : ℕ) (t : ℤ) (s H₁ H₂ : ℕ) :
    Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (rects (cells A i M t)).filter fun r =>
    (r.1.1 / (H₁ : ℤ) = r.1.2 / (H₁ : ℤ) ∧ yClass s H₂ r.2.1 = yClass s H₂ r.2.2) ∧
      r.1.1 ≠ r.1.2 ∧ r.2.1 ≠ r.2.2

/-- The four corners of a rectangle, sorted. -/
lemma sorted_corners {E : Finset (ℤ × ℤ)} {x x' y y' : ℤ} (h : ((x, x'), (y, y')) ∈ rects E) :
    (min x x', min y y') ∈ E ∧ (max x x', min y y') ∈ E ∧ (min x x', max y y') ∈ E ∧
      (max x x', max y y') ∈ E := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_rects.1 h
  rcases le_total x x' with hx | hx <;> rcases le_total y y' with hy | hy <;>
    simp only [hx, hy, min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;> tauto

lemma dist_lt_of_div_eq {H : ℕ} (hH : 0 < H) {x x' : ℤ} (h : x / (H : ℤ) = x' / (H : ℤ)) :
    (x' - x).natAbs < H := by
  have hH' : (0 : ℤ) < H := by exact_mod_cast hH
  have h1 := Int.emod_add_mul_ediv x H
  have h2 := Int.emod_add_mul_ediv x' H
  have h3 := Int.emod_nonneg x hH'.ne'
  have h4 := Int.emod_nonneg x' hH'.ne'
  have h5 := Int.emod_lt_of_pos x hH'
  have h6 := Int.emod_lt_of_pos x' hH'
  rw [h] at h1
  generalize (H : ℤ) * (x' / (H : ℤ)) = w at h1 h2
  omega

/-- The vertical distance in a surviving rectangle is a short multiple of `s`. -/
lemma vertical_step {s H : ℕ} (hs : 0 < s) (hH : 0 < H) {y y' : ℤ}
    (h : yClass s H y = yClass s H y') :
    s * ((y' - y).natAbs / s) = (y' - y).natAbs ∧ (y' - y).natAbs / s < H := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h3 := dist_lt_of_div_eq (Nat.mul_pos hs hH) h2
  have h4 : (s : ℤ) ∣ y' - y := Int.ModEq.dvd h1
  exact ⟨Nat.mul_div_cancel' (Int.natCast_dvd.1 h4), Nat.div_lt_of_lt_mul h3⟩

lemma blk_index {A : Set ℕ} {i j n : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : n ∈ blk A i)
    (h' : n ∈ blk A j) : i = j := by
  have h1 := (mem_blk.1 h).1
  have h2 := (mem_blk.1 h').1
  have h3 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (h1.1.trans_lt h2.2)
  have h4 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (h2.1.trans_lt h1.2)
  omega

/-- The total number of surviving nondegenerate rectangles over a group of blocks. -/
lemma sum_good_le {A : Set ℕ} (hA : AtMost 3 A) (G : Finset ℕ) (hG : ∀ i ∈ G, 1 ≤ i)
    (M s : ℕ → ℕ) (t : ℕ → ℤ) {S H₁ H₂ : ℕ} (hS : 0 < S) (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    (hMs : ∀ i ∈ G, M i * s i = S) :
    ∑ i ∈ G, (good A i (M i) (t i) (s i) H₁ H₂).card ≤ 36 * (H₁ * H₂) := by
  classical
  rw [← Finset.card_sigma]
  let f : (_ : ℕ) × ((ℤ × ℤ) × (ℤ × ℤ)) → (ℕ × ℕ) × (Bool × Bool) := fun r =>
    (((r.2.1.2 - r.2.1.1).natAbs, (r.2.2.2 - r.2.2.1).natAbs / s r.1),
      (decide (r.2.1.1 ≤ r.2.1.2), decide (r.2.2.1 ≤ r.2.2.2)))
  let g : (_ : ℕ) × ((ℤ × ℤ) × (ℤ × ℤ)) → ℕ := fun r =>
    (min r.2.1.1 r.2.1.2 + M r.1 * min r.2.2.1 r.2.2.2 - t r.1).toNat
  -- properties of one surviving rectangle
  have key : ∀ i ∈ G, ∀ x x' y y' : ℤ, ((x, x'), (y, y')) ∈ good A i (M i) (t i) (s i) H₁ H₂ →
      (x' - x).natAbs < H₁ ∧ (y' - y).natAbs / s i < H₂ ∧
      s i * ((y' - y).natAbs / s i) = (y' - y).natAbs ∧ 0 < (x' - x).natAbs ∧
      (x' - x).natAbs < S * ((y' - y).natAbs / s i) ∧
      g ⟨i, ((x, x'), (y, y'))⟩ ∈ blk A i ∧
      chart (M i) (t i) (g ⟨i, ((x, x'), (y, y'))⟩) = (min x x', min y y') ∧
      g ⟨i, ((x, x'), (y, y'))⟩ + (x' - x).natAbs ∈ A ∧
      g ⟨i, ((x, x'), (y, y'))⟩ + S * ((y' - y).natAbs / s i) ∈ A ∧
      g ⟨i, ((x, x'), (y, y'))⟩ + (x' - x).natAbs + S * ((y' - y).natAbs / s i) ∈ A := by
    intro i hi x x' y y' hr
    obtain ⟨hr, ⟨hx, hy⟩, hne, hne'⟩ := Finset.mem_filter.1 hr
    simp only at hx hy hne hne'
    have hM0 : 0 < M i := Nat.pos_of_ne_zero fun h => by
      have := hMs i hi; rw [h, zero_mul] at this; omega
    have hs0 : 0 < s i := Nat.pos_of_ne_zero fun h => by
      have := hMs i hi; rw [h, mul_zero] at this; omega
    obtain ⟨v1, v2⟩ := vertical_step hs0 h₂ hy
    obtain ⟨c1, c2, c3, c4⟩ := sorted_corners hr
    obtain ⟨n1, m1, e1⟩ := mem_cells.1 c1
    obtain ⟨n2, m2, e2⟩ := mem_cells.1 c2
    obtain ⟨n3, m3, e3⟩ := mem_cells.1 c3
    obtain ⟨n4, m4, e4⟩ := mem_cells.1 c4
    have q1 := chart_eq e1
    have q2 := chart_eq e2
    have q3 := chart_eq e3
    have q4 := chart_eq e4
    have hg : g ⟨i, ((x, x'), (y, y'))⟩ = n1 := by
      simp only [g]; rw [← q1]; exact Int.toNat_natCast n1
    have hSk : S * ((y' - y).natAbs / s i) = M i * (y' - y).natAbs := by
      rw [← hMs i hi, mul_assoc, v1]
    have hdx : ((x' - x).natAbs : ℤ) = max x x' - min x x' := by omega
    have hdy : ((y' - y).natAbs : ℤ) = max y y' - min y y' := by omega
    have p2 : n1 + (x' - x).natAbs = n2 := by
      have : ((n1 + (x' - x).natAbs : ℕ) : ℤ) = n2 := by rw [Nat.cast_add, hdx, q1, q2]; ring
      exact_mod_cast this
    have p3 : n1 + M i * (y' - y).natAbs = n3 := by
      have : ((n1 + M i * (y' - y).natAbs : ℕ) : ℤ) = n3 := by
        rw [Nat.cast_add, Nat.cast_mul, hdy, q1, q3]; ring
      exact_mod_cast this
    have p4 : n1 + (x' - x).natAbs + M i * (y' - y).natAbs = n4 := by
      have : ((n1 + (x' - x).natAbs + M i * (y' - y).natAbs : ℕ) : ℤ) = n4 := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, hdx, hdy, q1, q4]; ring
      exact_mod_cast this
    have hxM : (x' - x).natAbs < M i := by
      have hM' : (0 : ℤ) < M i := by exact_mod_cast hM0
      have a1 : 0 ≤ min x x' := by
        have : ((n1 : ℤ) + t i) % M i = min x x' := congrArg Prod.fst e1
        rw [← this]; exact Int.emod_nonneg _ hM'.ne'
      have a2 : max x x' < M i := by
        have : ((n2 : ℤ) + t i) % M i = max x x' := congrArg Prod.fst e2
        rw [← this]; exact Int.emod_lt_of_pos _ hM'
      omega
    rw [hg, hSk, p2, p3]
    refine ⟨dist_lt_of_div_eq h₁ hx, v2, v1, by omega, ?_, m1, e1, (mem_blk.1 m2).2,
      (mem_blk.1 m3).2, ?_⟩
    · exact hxM.trans_le (Nat.le_mul_of_pos_right _ (by omega))
    · rw [← p2, p4]; exact (mem_blk.1 m4).2
  have hT : (((Finset.range H₁ ×ˢ Finset.range H₂) ×ˢ (Finset.univ : Finset (Bool × Bool))).card)
      = H₁ * H₂ * 4 := by
    simp [Finset.card_product]
  refine (Finset.card_le_mul_card_image_of_maps_to (f := f)
    (t := (Finset.range H₁ ×ˢ Finset.range H₂) ×ˢ (Finset.univ : Finset (Bool × Bool)))
    ?_ 9 ?_).trans (by rw [hT]; exact le_of_eq (by ring))
  · rintro ⟨i, ⟨x, x'⟩, ⟨y, y'⟩⟩ hr
    obtain ⟨hi, hr⟩ := Finset.mem_sigma.1 hr
    have k := key i hi x x' y y' hr
    exact Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 k.1,
      Finset.mem_range.2 k.2.1⟩, Finset.mem_univ _⟩
  · rintro ⟨⟨d, k⟩, ⟨u, v⟩⟩ -
    set R := (G.sigma fun i => good A i (M i) (t i) (s i) H₁ H₂).filter
      fun r => f r = ((d, k), (u, v)) with hR
    have hmem : ∀ i x x' y y', (⟨i, ((x, x'), (y, y'))⟩ : (_ : ℕ) × ((ℤ × ℤ) × (ℤ × ℤ))) ∈ R →
        i ∈ G ∧ ((x, x'), (y, y')) ∈ good A i (M i) (t i) (s i) H₁ H₂ ∧
        (x' - x).natAbs = d ∧ (y' - y).natAbs / s i = k ∧ decide (x ≤ x') = u ∧
          decide (y ≤ y') = v := by
      intro i x x' y y' hr
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hr
      obtain ⟨hi, h1⟩ := Finset.mem_sigma.1 h1
      simp only [f, Prod.mk.injEq] at h2
      exact ⟨hi, h1, h2.1.1, h2.1.2, h2.2.1, h2.2.2⟩
    rw [← Finset.card_image_of_injOn (f := g) (s := R)]
    · rcases R.eq_empty_or_nonempty with h0 | ⟨⟨i, ⟨x, x'⟩, ⟨y, y'⟩⟩, h0⟩
      · rw [h0]; simp
      · obtain ⟨hi, hr, hd, hk, -, -⟩ := hmem _ _ _ _ _ h0
        have K := key i hi x x' y y' hr
        rw [hd, hk] at K
        refine hA.card_translates (d := d) (e := S * k) K.2.2.2.1 K.2.2.2.2.1 fun z hz => ?_
        obtain ⟨⟨j, ⟨a, a'⟩, ⟨c, c'⟩⟩, hzR, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨hj, hr, hd, hk, -, -⟩ := hmem _ _ _ _ _ hzR
        have K := key j hj a a' c c' hr
        rw [hd, hk] at K
        exact ⟨(mem_blk.1 K.2.2.2.2.2.1).2, K.2.2.2.2.2.2.2⟩
    · rintro ⟨i, ⟨x, x'⟩, ⟨y, y'⟩⟩ hr ⟨j, ⟨a, a'⟩, ⟨c, c'⟩⟩ hr' h
      obtain ⟨hi, hr, hd, hk, hu, hv⟩ := hmem _ _ _ _ _ (Finset.mem_coe.1 hr)
      obtain ⟨hj, hr', hd', hk', hu', hv'⟩ := hmem _ _ _ _ _ (Finset.mem_coe.1 hr')
      have K := key i hi x x' y y' hr
      have K' := key j hj a a' c c' hr'
      rw [← h] at K'
      obtain rfl := blk_index (hG i hi) (hG j hj) K.2.2.2.2.2.1 K'.2.2.2.2.2.1
      have hc := K.2.2.2.2.2.2.1.symm.trans K'.2.2.2.2.2.2.1
      obtain ⟨hc1, hc2⟩ := Prod.mk.inj hc
      have e1 : (x ≤ x') ↔ (a ≤ a') := decide_eq_decide.1 (hu.trans hu'.symm)
      have e2 : (y ≤ y') ↔ (c ≤ c') := decide_eq_decide.1 (hv.trans hv'.symm)
      have e3 : (y' - y).natAbs = (c' - c).natAbs := by
        rw [← K.2.2.1, ← K'.2.2.1, hk, hk']
      have e4 : (x' - x).natAbs = (a' - a).natAbs := hd.trans hd'.symm
      have f1 : x = a := by omega
      have f2 : x' = a' := by omega
      have f3 : y = c := by omega
      have f4 : y' = c' := by omega
      rw [f1, f2, f3, f4]

/-- The number of classes on the first axis. -/
lemma card_xClass {A : Set ℕ} {i M H : ℕ} (t : ℤ) (hM : 0 < M) (hH : 0 < H) (hHM : H ≤ M) :
    (((cells A i M t).image Prod.fst).image fun x => x / (H : ℤ)).card * H ≤ 2 * M := by
  have hsub : (((cells A i M t).image Prod.fst).image fun x => x / (H : ℤ)) ⊆
      Finset.Icc (0 : ℤ) ((M / H : ℕ) : ℤ) := by
    intro c hc
    simp only [Finset.mem_image] at hc
    obtain ⟨x, ⟨p, hp, rfl⟩, rfl⟩ := hc
    obtain ⟨n, -, rfl⟩ := mem_cells.1 hp
    have hM' : (0 : ℤ) < M := by exact_mod_cast hM
    have h1 := Int.emod_nonneg ((n : ℤ) + t) hM'.ne'
    have h2 := Int.emod_lt_of_pos ((n : ℤ) + t) hM'
    refine Finset.mem_Icc.2 ⟨Int.ediv_nonneg h1 (Int.natCast_nonneg _), ?_⟩
    rw [Int.natCast_ediv]
    exact Int.ediv_le_ediv (by exact_mod_cast hH) h2.le
  have h1 := Finset.card_le_card hsub
  rw [Int.card_Icc] at h1
  have h2 := Nat.div_mul_le_self M H
  generalize M / H = w at h1 h2 ⊢
  calc _ ≤ (w + 1) * H := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 * M := by rw [add_mul]; omega

/-- The number of classes on the second axis. -/
lemma card_yClass {A : Set ℕ} {i M s H : ℕ} (t : ℤ) (hi : 1 ≤ i) (hM : 0 < M) (hs : 0 < s)
    (hH : 0 < H) (h : M * s * H ≤ 2 ^ i) :
    (((cells A i M t).image Prod.snd).image (yClass s H)).card * (M * H) ≤ 4 * 2 ^ i := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  set B : ℕ := s * H with hB
  have hB' : (0 : ℤ) < B := by exact_mod_cast Nat.mul_pos hs hH
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  set y₀ : ℤ := ((2 ^ j : ℕ) + t) / M with hy₀
  set y₁ : ℤ := ((2 ^ (j + 1) : ℕ) + t) / M with hy₁
  have hsub : (((cells A (j + 1) M t).image Prod.snd).image (yClass s H)) ⊆
      Finset.Ico (0 : ℤ) s ×ˢ Finset.Icc (y₀ / B) (y₁ / B) := by
    intro c hc
    simp only [Finset.mem_image] at hc
    obtain ⟨x, ⟨p, hp, rfl⟩, rfl⟩ := hc
    obtain ⟨n, hn, rfl⟩ := mem_cells.1 hp
    have hn := (mem_blk.1 hn).1
    rw [Nat.add_sub_cancel] at hn
    refine Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hs'.ne',
      Int.emod_lt_of_pos _ hs'⟩, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
    · refine Int.ediv_le_ediv hB' (Int.ediv_le_ediv hM' ?_)
      have : ((2 ^ j : ℕ) : ℤ) ≤ n := by exact_mod_cast hn.1
      linarith
    · refine Int.ediv_le_ediv hB' (Int.ediv_le_ediv hM' ?_)
      have : (n : ℤ) ≤ ((2 ^ (j + 1) : ℕ) : ℤ) := by exact_mod_cast hn.2.le
      linarith
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Ico, Int.card_Icc, sub_zero, Int.toNat_natCast] at hcard
  set K := (y₁ / B + 1 - y₀ / B).toNat with hK
  have hpow : ((2 ^ (j + 1) : ℕ) : ℤ) = 2 * ((2 ^ j : ℕ) : ℤ) := by push_cast; ring
  have hy : y₀ ≤ y₁ := Int.ediv_le_ediv hM' (by
    rw [hpow]; have : (0 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := Int.natCast_nonneg _; linarith)
  have hKz : (K : ℤ) = y₁ / B + 1 - y₀ / B := by
    have : y₀ / B ≤ y₁ / B := Int.ediv_le_ediv hB' hy
    omega
  have a1 := Int.emod_add_mul_ediv y₁ B
  have a2 := Int.emod_add_mul_ediv y₀ B
  have a3 := Int.emod_nonneg y₁ hB'.ne'
  have a4 := Int.emod_lt_of_pos y₀ hB'
  have hBK : (B : ℤ) * K ≤ y₁ - y₀ + 2 * B := by rw [hKz]; linarith
  have b1 := Int.emod_add_mul_ediv (((2 ^ (j + 1) : ℕ) : ℤ) + t) M
  have b2 := Int.emod_add_mul_ediv (((2 ^ j : ℕ) : ℤ) + t) M
  have b3 := Int.emod_nonneg (((2 ^ (j + 1) : ℕ) : ℤ) + t) hM'.ne'
  have b4 := Int.emod_lt_of_pos (((2 ^ j : ℕ) : ℤ) + t) hM'
  rw [← hy₁] at b1
  rw [← hy₀] at b2
  have hMy : (M : ℤ) * (y₁ - y₀) ≤ (2 ^ j : ℕ) + M := by
    rw [mul_sub]; linarith
  have hMB : (M : ℤ) * B ≤ ((2 ^ (j + 1) : ℕ) : ℤ) := by
    exact_mod_cast (by rw [hB, ← mul_assoc]; exact h : M * B ≤ 2 ^ (j + 1))
  have hMle : (M : ℤ) ≤ M * B := by
    have : (1 : ℤ) ≤ B := hB'
    nlinarith
  have hfin : (M : ℤ) * (B * K) ≤ 4 * ((2 ^ (j + 1) : ℕ) : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_left hBK hM'.le
    have h2 : (0 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := Int.natCast_nonneg _
    have h3 : (M : ℤ) * (y₁ - y₀ + 2 * B) = M * (y₁ - y₀) + 2 * (M * B) := by ring
    linarith
  calc _ ≤ s * K * (M * H) := Nat.mul_le_mul_right _ hcard
    _ = M * (B * K) := by rw [hB]; ring
    _ ≤ _ := by exact_mod_cast hfin

/-- The comparison of all rectangles with the surviving ones in one block. -/
lemma rects_le_good {A : Set ℕ} {i M s H₁ H₂ : ℕ} (t : ℤ) (hi : 1 ≤ i) (hM : 0 < M) (hs : 0 < s)
    (h₁ : 0 < H₁) (h₂ : 0 < H₂) (h₁M : H₁ ≤ M) (h : M * s * H₂ ≤ 2 ^ i) :
    (rects (cells A i M t)).card * (H₁ * H₂) ≤
      8 * 2 ^ i * ((good A i M t s H₁ H₂).card + (flat (cells A i M t)).card) := by
  set E := cells A i M t with hE
  have h1 := rects_le_restrict E (fun x : ℤ => x / (H₁ : ℤ)) (yClass s H₂)
  have h2 : ((rects E).filter fun r => r.1.1 / (H₁ : ℤ) = r.1.2 / (H₁ : ℤ) ∧
      yClass s H₂ r.2.1 = yClass s H₂ r.2.2).card ≤
      (good A i M t s H₁ H₂).card + (flat E).card := by
    refine (Finset.card_le_card fun r hr => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨hr, hc⟩ := Finset.mem_filter.1 hr
    by_cases hf : r.1.1 = r.1.2 ∨ r.2.1 = r.2.2
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hr, hf⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hr, hc, not_or.1 hf⟩)
  have h3 := card_xClass (A := A) (i := i) t hM h₁ h₁M
  have h4 := card_yClass (A := A) t hi hM hs h₂ h
  rw [← hE] at h3 h4
  set r₁ := ((E.image Prod.fst).image fun x => x / (H₁ : ℤ)).card
  set r₂ := ((E.image Prod.snd).image (yClass s H₂)).card
  set g := (good A i M t s H₁ H₂).card + (flat E).card
  refine Nat.le_of_mul_le_mul_left ?_ hM
  calc M * ((rects E).card * (H₁ * H₂)) ≤ M * ((r₁ * (r₂ * g)) * (H₁ * H₂)) := by
        gcongr; exact h1.trans (by gcongr)
    _ = (r₁ * H₁) * (r₂ * (M * H₂)) * g := by ring
    _ ≤ (2 * M) * (4 * 2 ^ i) * g := by gcongr
    _ = M * (8 * 2 ^ i * g) := by ring

/-- The rectangle bound for a group of blocks with comparable cuts. -/
lemma group_bound {A : Set ℕ} (hA : AtMost 3 A) (G : Finset ℕ) (hG : ∀ i ∈ G, 1 ≤ i)
    (M : ℕ → ℕ) (t : ℕ → ℤ) {S H₁ H₂ : ℕ} (hS : 0 < S) (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    (hMS : ∀ i ∈ G, M i ∣ S) (h₁M : ∀ i ∈ G, H₁ ≤ M i) (h₂S : ∀ i ∈ G, S * H₂ ≤ 2 ^ i) :
    ∑ i ∈ G, ((rects (cells A i (M i) (t i))).card : ℝ) / 2 ^ i ≤
      288 + 8 * (∑ i ∈ G, ((flat (cells A i (M i) (t i))).card : ℝ)) / (H₁ * H₂) := by
  have hdiv : ∀ i ∈ G, M i * (S / M i) = S := fun i hi => Nat.mul_div_cancel' (hMS i hi)
  have hsum := sum_good_le hA G hG M (fun i => S / M i) t hS h₁ h₂ hdiv
  have hW : (0 : ℝ) < H₁ * H₂ := by exact_mod_cast Nat.mul_pos h₁ h₂
  have hterm : ∀ i ∈ G, ((rects (cells A i (M i) (t i))).card : ℝ) / 2 ^ i ≤
      8 * ((good A i (M i) (t i) (S / M i) H₁ H₂).card +
        (flat (cells A i (M i) (t i))).card) / (H₁ * H₂) := by
    intro i hi
    have hM : 0 < M i := h₁.trans_le (h₁M i hi)
    have hs : 0 < S / M i := Nat.div_pos (Nat.le_of_dvd hS (hMS i hi)) hM
    have := rects_le_good (A := A) (t i) (hG i hi) hM hs h₁ h₂ (h₁M i hi)
      (by rw [hdiv i hi]; exact h₂S i hi)
    rw [div_le_div_iff₀ (by positivity) hW]
    calc _ ≤ (8 : ℝ) * 2 ^ i * ((good A i (M i) (t i) (S / M i) H₁ H₂).card +
          (flat (cells A i (M i) (t i))).card) := by exact_mod_cast this
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add, add_div]
  gcongr
  rw [div_le_iff₀ hW]
  have : (∑ i ∈ G, ((good A i (M i) (t i) (S / M i) H₁ H₂).card : ℝ)) ≤ 36 * (H₁ * H₂) := by
    exact_mod_cast hsum
  linarith

/-! ## One window of scales -/

/-- The cuts allowed at scale `i` with margin `η`. -/
def Allowed (D : Set ℕ) (η : ℝ) (i M : ℕ) : Prop :=
  M ∈ D ∧ (2 : ℝ) ^ (η * i) ≤ M ∧ (M : ℝ) ≤ 2 ^ ((1 - η) * i)

lemma card_rects_le_sq {α β : Type*} [DecidableEq α] [DecidableEq β] (E : Finset (α × β)) :
    (rects E).card ≤ E.card ^ 2 := by
  rw [sq, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun r => ((r.1.1, r.2.1), (r.1.2, r.2.2))) ?_ ?_
  · rintro ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ hr
    have hr := mem_rects.1 (Finset.mem_coe.1 hr)
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hr.1, hr.2.2.2⟩)
  · rintro ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ _ ⟨⟨u, u'⟩, ⟨v, v'⟩⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    tauto

lemma card_rects_cells {A : Set ℕ} (hA : AtMost 3 A) (i M : ℕ) (t : ℤ) :
    (rects (cells A i M t)).card ≤ 12 * 2 ^ i :=
  (card_rects_le_sq _).trans (card_cells_sq hA i M t)

/-- The common ratio in the sum of the degenerate contributions. -/
noncomputable def ratio (η : ℝ) : ℝ := (2 : ℝ) ^ (-(η / 4))

lemma ratio_pos (η : ℝ) : 0 < ratio η := Real.rpow_pos_of_pos (by norm_num) _

lemma ratio_lt {η : ℝ} (hη : 0 < η) : ratio η < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

/-- The rectangle bound for a nonempty group in which the cuts and the scales are comparable up to
the factor `2^w`. -/
lemma group_le {A : Set ℕ} (hA : AtMost 3 A) {D : Set ℕ}
    (hD : ∀ M ∈ D, ∀ M' ∈ D, M ∣ M' ∨ M' ∣ M) {η : ℝ} (hη : 0 < η) {J w : ℕ} (hJ : 1 ≤ J)
    (hw : 8 * (w : ℝ) ≤ η * J) {G : Finset ℕ} (hG : ∀ i ∈ G, J ≤ i) {M : ℕ → ℕ} (t : ℕ → ℤ)
    (hM : ∀ i ∈ G, Allowed D η i (M i)) (h1 : ∀ i ∈ G, ∀ j ∈ G, M i ≤ 2 ^ w * M j)
    (h2 : ∀ i ∈ G, ∀ j ∈ G, 2 ^ i ≤ 2 ^ w * 2 ^ j) :
    ∑ i ∈ G, ((rects (cells A i (M i) (t i))).card : ℝ) / 2 ^ i ≤
      288 + 576 / (1 - ratio η) := by
  have hr0 := ratio_pos η
  have hr1 := ratio_lt hη
  have hr1' : 0 < 1 - ratio η := by linarith
  rcases G.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]; positivity
  have hMpos : ∀ i ∈ G, 0 < M i := fun i hi => by
    have : (0 : ℝ) < M i := lt_of_lt_of_le (by positivity) (hM i hi).2.1
    exact_mod_cast this
  obtain ⟨a, ha, hamax⟩ := G.exists_max_image M hne
  obtain ⟨c, hc, hcmin⟩ := G.exists_min_image M hne
  obtain ⟨e, he, hemin⟩ := G.exists_min_image id hne
  simp only [id] at hemin
  have hSpos := hMpos a ha
  have hdvd : ∀ i ∈ G, M i ∣ M a := fun i hi => by
    rcases hD _ (hM i hi).1 _ (hM a ha).1 with h | h
    · exact h
    · rw [le_antisymm (hamax i hi) (Nat.le_of_dvd (hMpos i hi) h)]
  have hwη : (w : ℝ) ≤ η * a := by
    have : (J : ℝ) ≤ a := by exact_mod_cast hG a ha
    have h3 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    nlinarith
  have hSe : M a ≤ 2 ^ e := by
    have h3 : (2 : ℝ) ^ a ≤ 2 ^ w * 2 ^ e := by exact_mod_cast h2 a ha e he
    have h4 : (2 : ℝ) ^ ((1 - η) * a) * 2 ^ w ≤ 2 ^ a := by
      rw [← Real.rpow_natCast 2 w, ← Real.rpow_natCast 2 a, ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h5 : (M a : ℝ) * 2 ^ w ≤ 2 ^ e * 2 ^ w := by
      calc (M a : ℝ) * 2 ^ w ≤ 2 ^ ((1 - η) * a) * 2 ^ w := by gcongr; exact (hM a ha).2.2
        _ ≤ 2 ^ w * 2 ^ e := h4.trans h3
        _ = _ := mul_comm _ _
    exact_mod_cast le_of_mul_le_mul_right h5 (by positivity)
  set H₂ := 2 ^ e / M a with hH₂
  have hH₂pos : 0 < H₂ := Nat.div_pos hSe hSpos
  have hbound := group_bound hA G (fun i hi => hJ.trans (hG i hi)) M t hSpos (hMpos c hc) hH₂pos
    hdvd hcmin (fun i hi => (Nat.mul_div_le _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (hemin i hi)))
  refine hbound.trans ?_
  have hW : (0 : ℝ) < (M c : ℝ) * H₂ := by
    exact_mod_cast Nat.mul_pos (hMpos c hc) hH₂pos
  -- the product of the two list lengths is large
  have hWlow : ∀ i ∈ G, (2 : ℝ) ^ i ≤ 2 * (2 ^ w) ^ 2 * (M c * H₂) := by
    intro i hi
    have h3 : 2 ^ e ≤ 2 * (M a * H₂) := by
      have h4 := Nat.div_add_mod (2 ^ e) (M a)
      have h5 := Nat.mod_lt (2 ^ e) hSpos
      rw [← hH₂] at h4
      have h6 : M a ≤ M a * H₂ := Nat.le_mul_of_pos_right _ hH₂pos
      omega
    have h7 : 2 ^ i ≤ 2 * (2 ^ w) ^ 2 * (M c * H₂) := by
      calc 2 ^ i ≤ 2 ^ w * 2 ^ e := h2 i hi e he
        _ ≤ 2 ^ w * (2 * ((2 ^ w * M c) * H₂)) := by
            gcongr; exact h3.trans (by gcongr; exact h1 a ha c hc)
        _ = _ := by ring
    exact_mod_cast h7
  have hflat : ∀ i ∈ G, ((flat (cells A i (M i) (t i))).card : ℝ) ≤
      72 * (M c * H₂) * ratio η ^ i := by
    intro i hi
    have hiJ : (J : ℝ) ≤ i := by exact_mod_cast hG i hi
    set τ : ℝ := (2 : ℝ) ^ (-(η * i / 2)) with hτ
    have hτ0 : 0 < τ := by positivity
    have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by have : 0 ≤ η * i := by positivity
          linarith)
    have hτ2 : τ ^ 2 = 2 ^ (-(η * i)) := by
      rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
    have h3 := card_flat_cells hA (t i) hτ0.le hτ1 (hMpos i hi)
      (by rw [hτ2]
          calc (1 : ℝ) = 2 ^ (-(η * i)) * 2 ^ (η * i) := by
                rw [← Real.rpow_add (by norm_num)]; simp
            _ ≤ _ := by gcongr; exact (hM i hi).2.1)
      (by rw [hτ2, ← Real.rpow_natCast 2 i, ← Real.rpow_add (by norm_num)]
          exact (hM i hi).2.2.trans (le_of_eq (by congr 1; ring)))
    refine h3.trans ?_
    have h4 : τ * (2 ^ w) ^ 2 ≤ ratio η ^ i := by
      rw [← Real.rpow_natCast 2 w, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num), hτ,
        ← Real.rpow_add (by norm_num), ratio, ← Real.rpow_natCast _ i,
        ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      nlinarith
    calc 36 * (τ * 2 ^ i) ≤ 36 * (τ * (2 * (2 ^ w) ^ 2 * (M c * H₂))) := by
          gcongr; exact hWlow i hi
      _ = 72 * (M c * H₂) * (τ * (2 ^ w) ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hgeom : ∑ i ∈ G, ratio η ^ i ≤ 1 / (1 - ratio η) := by
    rw [one_div, ← tsum_geometric_of_lt_one hr0.le hr1]
    exact (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum G fun i _ => by positivity
  have hsum : ∑ i ∈ G, ((flat (cells A i (M i) (t i))).card : ℝ) ≤
      72 * (M c * H₂) * (1 / (1 - ratio η)) := by
    refine (Finset.sum_le_sum hflat).trans ?_
    rw [← Finset.mul_sum]
    gcongr
  have : 8 * (∑ i ∈ G, ((flat (cells A i (M i) (t i))).card : ℝ)) / (M c * H₂) ≤
      576 / (1 - ratio η) := by
    rw [div_le_iff₀ hW]
    calc _ ≤ 8 * (72 * (M c * H₂) * (1 / (1 - ratio η))) := by gcongr
      _ = _ := by ring
  linarith

/-- The constant for one window. -/
noncomputable def winConst (η : ℝ) : ℝ :=
  12 * (8 / η + 1) + (32 / η + 1) ^ 2 * (288 + 576 / (1 - ratio η))

lemma winConst_nonneg {η : ℝ} (hη : 0 < η) : 0 ≤ winConst η := by
  have := ratio_lt hη
  have : 0 < 1 - ratio η := by linarith
  unfold winConst; positivity

/-- The rectangle bound for one window of scales, with one chart for each block. -/
lemma window_le {A : Set ℕ} (hA : AtMost 3 A) {D : Set ℕ}
    (hD : ∀ M ∈ D, ∀ M' ∈ D, M ∣ M' ∨ M' ∣ M) {η : ℝ} (hη : 0 < η) {J : ℕ} (hJ : 1 ≤ J)
    {G : Finset ℕ} (hG : G ⊆ Finset.Icc J (2 * J)) (M : ℕ → ℕ) (t : ℕ → ℤ)
    (hM : ∀ i ∈ G, Allowed D η i (M i)) :
    ∑ i ∈ G, ((rects (cells A i (M i) (t i))).card : ℝ) / 2 ^ i ≤ winConst η := by
  classical
  have hr1 : 0 < 1 - ratio η := by linarith [ratio_lt hη]
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  set w := ⌊η * J / 8⌋₊ with hw
  have hw1 : 8 * (w : ℝ) ≤ η * J := by
    have := Nat.floor_le (show 0 ≤ η * J / 8 by positivity)
    linarith
  have hw2 : η * J / 8 < w + 1 := Nat.lt_floor_add_one _
  rcases Nat.eq_zero_or_pos w with h0 | hwpos
  · -- few scales
    have h1 : (J : ℝ) ≤ 8 / η := by
      rw [h0] at hw2
      rw [le_div_iff₀ hη]; push_cast at hw2; linarith
    have h2 : ∀ i ∈ G, ((rects (cells A i (M i) (t i))).card : ℝ) / 2 ^ i ≤ 12 := fun i _ => by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast card_rects_cells hA i (M i) (t i)
    have h3 : (G.card : ℝ) ≤ J + 1 := by
      have := Finset.card_le_card hG
      rw [Nat.card_Icc] at this
      exact_mod_cast this.trans (by omega)
    calc _ ≤ ∑ _i ∈ G, (12 : ℝ) := Finset.sum_le_sum h2
      _ = G.card * 12 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 12 * (8 / η + 1) := by linarith
      _ ≤ winConst η := le_add_of_nonneg_right (by positivity)
  · -- groups of comparable scales
    let c : ℕ → ℕ × ℕ := fun i => (Nat.log 2 (M i) / w, i / w)
    set R := Finset.range (2 * J / w + 1) with hR
    have hMpos : ∀ i ∈ G, M i ≠ 0 := fun i hi h => by
      have : (0 : ℝ) < M i := lt_of_lt_of_le (by positivity) (hM i hi).2.1
      rw [h] at this; simp at this
    have hmaps : ∀ i ∈ G, c i ∈ R ×ˢ R := by
      intro i hi
      have h1 := Finset.mem_Icc.1 (hG hi)
      have h2 : Nat.log 2 (M i) ≤ 2 * J := by
        have h3 : (M i : ℝ) ≤ 2 ^ i := by
          refine (hM i hi).2.2.trans ?_
          rw [← Real.rpow_natCast 2 i]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have : 0 ≤ η * i := by positivity
          linarith
        have h4 : M i ≤ 2 ^ i := by exact_mod_cast h3
        calc Nat.log 2 (M i) ≤ Nat.log 2 (2 ^ i) := Nat.log_mono_right h4
          _ = i := Nat.log_pow (by norm_num) i
          _ ≤ _ := h1.2
      exact Finset.mem_product.2 ⟨Finset.mem_range_succ_iff.2 (Nat.div_le_div_right h2),
        Finset.mem_range_succ_iff.2 (Nat.div_le_div_right h1.2)⟩
    have hdiv : ∀ a b : ℕ, a / w = b / w → a < b + w := by
      intro a b h
      have h1 := Nat.div_add_mod a w
      have h2 := Nat.div_add_mod b w
      have h3 := Nat.mod_lt a hwpos
      rw [h] at h1
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hgroup : ∀ p ∈ R ×ˢ R, ∑ i ∈ G.filter (fun i => c i = p),
        ((rects (cells A i (M i) (t i))).card : ℝ) / 2 ^ i ≤ 288 + 576 / (1 - ratio η) := by
      intro p _
      have hf : ∀ i ∈ G.filter (fun i => c i = p), i ∈ G ∧ c i = p := fun i hi =>
        Finset.mem_filter.1 hi
      refine group_le hA hD hη hJ hw1 (fun i hi => (Finset.mem_Icc.1 (hG (hf i hi).1)).1) t
        (fun i hi => hM i (hf i hi).1) ?_ ?_
      · intro i hi j hj
        have h1 := hdiv _ _ (congrArg Prod.fst ((hf i hi).2.trans (hf j hj).2.symm))
        have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (M i)
        have h3 := Nat.pow_log_le_self 2 (hMpos j (hf j hj).1)
        calc M i ≤ 2 ^ (Nat.log 2 (M i) + 1) := h2.le
          _ ≤ 2 ^ (w + Nat.log 2 (M j)) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 2 ^ w * 2 ^ Nat.log 2 (M j) := pow_add _ _ _
          _ ≤ _ := Nat.mul_le_mul_left _ h3
      · intro i hi j hj
        have h1 := hdiv _ _ (congrArg Prod.snd ((hf i hi).2.trans (hf j hj).2.symm))
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hRcard : ((R ×ˢ R).card : ℝ) ≤ (32 / η + 1) ^ 2 := by
      rw [Finset.card_product, hR, Finset.card_range, ← sq]
      push_cast
      have h1 : ((2 * J / w : ℕ) : ℝ) ≤ 2 * J / w := by
        exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 2 * J) (n := w)
      have h2 : (1 : ℝ) ≤ w := by exact_mod_cast hwpos
      have h3 : (2 * J / w : ℝ) ≤ 32 / η := by
        rw [div_le_div_iff₀ (by linarith) hη]; linarith
      gcongr
      exact h1.trans h3
    calc _ ≤ ∑ _p ∈ R ×ˢ R, (288 + 576 / (1 - ratio η)) := Finset.sum_le_sum hgroup
      _ = (R ×ˢ R).card * (288 + 576 / (1 - ratio η)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (32 / η + 1) ^ 2 * (288 + 576 / (1 - ratio η)) := by gcongr
      _ ≤ winConst η := le_add_of_nonneg_left (by positivity)

/-! ## Maximal rectangle counts on the blocks -/

/-- The rectangle counts of block `i` in the allowed charts. -/
def counts (A D : Set ℕ) (η : ℝ) (i : ℕ) : Set ℕ :=
  {c | ∃ (M : ℕ) (t : ℤ), Allowed D η i M ∧ c = (rects (cells A i M t)).card}

/-- The largest rectangle count of block `i`, or zero if no cut is allowed. -/
noncomputable def maxCount (A D : Set ℕ) (η : ℝ) (i : ℕ) : ℕ := sSup (counts A D η i)

lemma counts_bddAbove {A : Set ℕ} (hA : AtMost 3 A) (D : Set ℕ) (η : ℝ) (i : ℕ) :
    BddAbove (counts A D η i) := ⟨12 * 2 ^ i, by
  rintro c ⟨M, t, -, rfl⟩; exact card_rects_cells hA i M t⟩

lemma le_maxCount {A : Set ℕ} (hA : AtMost 3 A) {D : Set ℕ} {η : ℝ} {i M : ℕ} (t : ℤ)
    (h : Allowed D η i M) : (rects (cells A i M t)).card ≤ maxCount A D η i :=
  le_csSup (counts_bddAbove hA D η i) ⟨M, t, h, rfl⟩

lemma sum_maxCount_le {A : Set ℕ} (hA : AtMost 3 A) {D : Set ℕ}
    (hD : ∀ M ∈ D, ∀ M' ∈ D, M ∣ M' ∨ M' ∣ M) {η : ℝ} (hη : 0 < η) {J : ℕ} (hJ : 1 ≤ J) :
    ∑ i ∈ Finset.Icc J (2 * J), (maxCount A D η i : ℝ) / 2 ^ i ≤ winConst η := by
  classical
  set G := (Finset.Icc J (2 * J)).filter fun i => (counts A D η i).Nonempty with hG
  have h1 : ∀ i, ∃ (M : ℕ) (t : ℤ), i ∈ G → Allowed D η i M ∧
      maxCount A D η i = (rects (cells A i M t)).card := by
    intro i
    by_cases hi : i ∈ G
    · obtain ⟨M, t, h, h'⟩ := Nat.sSup_mem (Finset.mem_filter.1 hi).2 (counts_bddAbove hA D η i)
      exact ⟨M, t, fun _ => ⟨h, h'⟩⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose M t hMt using h1
  rw [← Finset.sum_subset (Finset.filter_subset _ _ : G ⊆ _)]
  · rw [Finset.sum_congr rfl fun i hi => by rw [(hMt i hi).2]]
    exact window_le hA hD hη hJ (Finset.filter_subset _ _) M t fun i hi => (hMt i hi).1
  · intro i hi hiG
    have : counts A D η i = ∅ := by
      by_contra h
      exact hiG (Finset.mem_filter.2 ⟨hi, Set.nonempty_iff_ne_empty.2 h⟩)
    rw [maxCount, this]; simp

/-! ## Prefixes -/

lemma sum_pow_four_le (s : Finset ℕ) (z c : ℕ → ℝ) (hz : ∀ i ∈ s, 0 ≤ z i) (hc : ∀ i, 0 < c i) :
    (∑ i ∈ s, z i) ^ 4 ≤ (∑ i ∈ s, c i) ^ 3 * ∑ i ∈ s, z i ^ 4 / c i ^ 3 := by
  have hC : 0 ≤ ∑ i ∈ s, c i := Finset.sum_nonneg fun i _ => (hc i).le
  have h1 : (∑ i ∈ s, z i) ^ 2 ≤ (∑ i ∈ s, c i) * ∑ i ∈ s, z i ^ 2 / c i :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => (hc i).le)
      (fun i _ => div_nonneg (sq_nonneg _) (hc i).le) fun i _ => by
        have := (hc i).ne'; exact le_of_eq (by field_simp)
  have h2 : (∑ i ∈ s, z i ^ 2 / c i) ^ 2 ≤ (∑ i ∈ s, c i) * ∑ i ∈ s, z i ^ 4 / c i ^ 3 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => (hc i).le)
      (fun i hi => div_nonneg (pow_nonneg (hz i hi) 4) (pow_nonneg (hc i).le 3)) fun i _ => by
        have := (hc i).ne'; exact le_of_eq (by field_simp)
  calc (∑ i ∈ s, z i) ^ 4 = ((∑ i ∈ s, z i) ^ 2) ^ 2 := pow_mul _ 2 2
    _ ≤ ((∑ i ∈ s, c i) * ∑ i ∈ s, z i ^ 2 / c i) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ i ∈ s, c i) ^ 2 * (∑ i ∈ s, z i ^ 2 / c i) ^ 2 := mul_pow _ _ _
    _ ≤ (∑ i ∈ s, c i) ^ 2 * ((∑ i ∈ s, c i) * ∑ i ∈ s, z i ^ 4 / c i ^ 3) := by gcongr
    _ = _ := by ring

/-- The first block used in the decomposition of the prefix at scale `j`. -/
noncomputable def start (ε : ℝ) (j : ℕ) : ℕ := ⌈(1 - ε / 2) * j⌉₊

/-- The majorant for all contributions at scale `j`. -/
noncomputable def majorant (A D : Set ℕ) (ε : ℝ) (j : ℕ) : ℝ :=
  96 * (2 : ℝ) ^ (-(ε / 2 * j)) + 8000 * ∑ i ∈ Finset.Icc (start ε j) j,
    (500 / 729 : ℝ) ^ (j - i) * ((maxCount A D (ε / 2) i : ℝ) / 2 ^ i)

lemma sum_pow_sub_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (s j : ℕ) :
    ∑ i ∈ Finset.Icc s j, r ^ (j - i) ≤ 1 / (1 - r) := by
  rw [one_div, ← tsum_geometric_of_lt_one hr hr1]
  rw [← Finset.sum_image (f := fun n => r ^ n) (s := Finset.Icc s j) (g := fun i => j - i)]
  · exact (summable_geometric_of_lt_one hr hr1).sum_le_tsum _ fun i _ => by positivity
  · intro a ha b hb h
    have ha := (Finset.mem_Icc.1 (Finset.mem_coe.1 ha)).2
    have hb := (Finset.mem_Icc.1 (Finset.mem_coe.1 hb)).2
    simp only at h
    omega

/-- Rectangles in any subset of a prefix are controlled by the maximal block counts. -/
lemma rects_prefix_le {A : Set ℕ} (hA : AtMost 3 A) {D : Set ℕ} {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1 / 2) {j : ℕ} (hj : 1 ≤ j) {S : Finset ℕ} (hS : ∀ n ∈ S, n ∈ A ∧ n < 2 ^ j)
    {M : ℕ} (hM : Allowed D ε j M) (t : ℤ) :
    ((rects (S.image (chart M t))).card : ℝ) / 2 ^ j ≤ majorant A D ε j := by
  classical
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  set s := start ε j with hs
  have hs1 : (1 - ε / 2) * j ≤ s := Nat.le_ceil _
  have hs2 : (s : ℝ) < (1 - ε / 2) * j + 1 := Nat.ceil_lt_add_one (by nlinarith)
  have hspos : 1 ≤ s := by
    have : (0 : ℝ) < s := lt_of_lt_of_le (by nlinarith) hs1
    exact_mod_cast this
  set F := S.filter fun n => n < 2 ^ (s - 1) with hF
  have hsub : S.image (chart M t) ⊆ F.image (chart M t) ∪
      (Finset.Icc s j).biUnion fun i => cells A i M t := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hp
    by_cases hlt : n < 2 ^ (s - 1)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hn, hlt⟩))
    · refine Finset.mem_union_right _ ?_
      have hn0 : n ≠ 0 := fun h => hlt (by rw [h]; positivity)
      have h1 := Nat.pow_log_le_self 2 hn0
      have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
      have h3 : Nat.log 2 n < j :=
        (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (h1.trans_lt (hS n hn).2)
      have h4 : s - 1 < Nat.log 2 n + 1 :=
        (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 ((not_lt.1 hlt).trans_lt h2)
      exact Finset.mem_biUnion.2 ⟨Nat.log 2 n + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩,
        Finset.mem_image_of_mem _ (mem_blk.2 ⟨⟨h1, h2⟩, (hS n hn).1⟩)⟩
  have h1 : root (S.image (chart M t)) ≤ root (F.image (chart M t)) +
      ∑ i ∈ Finset.Icc s j, root (cells A i M t) :=
    (root_mono hsub).trans ((root_union_le _ _).trans (add_le_add le_rfl (root_biUnion_le _ _)))
  -- the initial part
  have hinit : root (F.image (chart M t)) ^ 4 ≤ 12 * (2 : ℝ) ^ ((1 - ε / 2) * j) := by
    rw [root_pow]
    have h2 : (rects (F.image (chart M t))).card ≤ 12 * 2 ^ (s - 1) := by
      refine (card_rects_le_sq _).trans ?_
      rw [Finset.card_image_of_injective _ (chart_injective M t)]
      exact card_prefix hA (fun a ha => (hS a (Finset.mem_filter.1 ha).1).1)
        fun a ha => (Finset.mem_filter.1 ha).2
    calc ((rects (F.image (chart M t))).card : ℝ) ≤ 12 * 2 ^ (s - 1) := by exact_mod_cast h2
      _ ≤ _ := by
          rw [← Real.rpow_natCast 2 (s - 1), Nat.cast_sub hspos]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  -- the blocks
  let c : ℕ → ℝ := fun i => (9 / 10 : ℝ) ^ (j - i)
  have hblocks : (∑ i ∈ Finset.Icc s j, root (cells A i M t)) ^ 4 ≤
      1000 * ∑ i ∈ Finset.Icc s j, root (cells A i M t) ^ 4 / c i ^ 3 := by
    refine (sum_pow_four_le _ _ c (fun i _ => root_nonneg _) fun i => by positivity).trans ?_
    have h3 : ∑ i ∈ Finset.Icc s j, c i ≤ 10 :=
      (sum_pow_sub_le (by norm_num) (by norm_num) s j).trans (by norm_num)
    have h4 : 0 ≤ ∑ i ∈ Finset.Icc s j, c i := Finset.sum_nonneg fun i _ => by positivity
    have h5 : 0 ≤ ∑ i ∈ Finset.Icc s j, root (cells A i M t) ^ 4 / c i ^ 3 :=
      Finset.sum_nonneg fun i _ => by positivity
    calc _ ≤ (10 : ℝ) ^ 3 * ∑ i ∈ Finset.Icc s j, root (cells A i M t) ^ 4 / c i ^ 3 := by gcongr
      _ = _ := by norm_num
  have hterm : ∀ i ∈ Finset.Icc s j, root (cells A i M t) ^ 4 / c i ^ 3 / 2 ^ j ≤
      (500 / 729 : ℝ) ^ (j - i) * ((maxCount A D (ε / 2) i : ℝ) / 2 ^ i) := by
    intro i hi
    obtain ⟨hsi, hij⟩ := Finset.mem_Icc.1 hi
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hsi' : (1 - ε / 2) * j ≤ i := hs1.trans (by exact_mod_cast hsi)
    have hall : Allowed D (ε / 2) i M := by
      refine ⟨hM.1, le_trans ?_ hM.2.1, hM.2.2.trans ?_⟩
      · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      · refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h3 := mul_le_mul_of_nonneg_left hsi' (show 0 ≤ 1 - ε / 2 by linarith)
        nlinarith [mul_pos (mul_pos hε hε) hj0]
    have h3 : root (cells A i M t) ^ 4 ≤ maxCount A D (ε / 2) i := by
      rw [root_pow]; exact_mod_cast le_maxCount hA t hall
    have h4 : (2 : ℝ) ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← pow_add]; congr 1; omega
    have h5 : c i ^ 3 * 2 ^ (j - i) = ((500 / 729 : ℝ) ^ (j - i))⁻¹ := by
      simp only [c]
      rw [← pow_mul, mul_comm (j - i) 3, pow_mul, ← mul_pow, ← inv_pow]
      norm_num
    calc root (cells A i M t) ^ 4 / c i ^ 3 / 2 ^ j
        ≤ maxCount A D (ε / 2) i / c i ^ 3 / 2 ^ j := by gcongr
      _ = maxCount A D (ε / 2) i / 2 ^ i / (c i ^ 3 * 2 ^ (j - i)) := by
          rw [h4]; have : c i ≠ 0 := (by positivity : (0 : ℝ) < c i).ne'
          field_simp
      _ = _ := by rw [h5, div_inv_eq_mul, mul_comm]
  have hB : 0 ≤ ∑ i ∈ Finset.Icc s j, root (cells A i M t) :=
    Finset.sum_nonneg fun i _ => root_nonneg _
  have hfour : root (S.image (chart M t)) ^ 4 ≤ 8 * (root (F.image (chart M t)) ^ 4 +
      (∑ i ∈ Finset.Icc s j, root (cells A i M t)) ^ 4) := by
    refine (pow_le_pow_left₀ (root_nonneg _) h1 4).trans ?_
    set a := root (F.image (chart M t))
    set b := ∑ i ∈ Finset.Icc s j, root (cells A i M t)
    have e1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := pow_mul _ 2 2
      _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) e1 2
      _ ≤ _ := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  rw [← root_pow]
  calc root (S.image (chart M t)) ^ 4 / 2 ^ j
      ≤ 8 * (12 * (2 : ℝ) ^ ((1 - ε / 2) * j) +
          1000 * ∑ i ∈ Finset.Icc s j, root (cells A i M t) ^ 4 / c i ^ 3) / 2 ^ j := by
        gcongr; exact hfour.trans (by gcongr)
    _ = 96 * ((2 : ℝ) ^ ((1 - ε / 2) * j) / 2 ^ j) +
          8000 * ∑ i ∈ Finset.Icc s j, root (cells A i M t) ^ 4 / c i ^ 3 / 2 ^ j := by
        rw [← Finset.sum_div]; ring
    _ ≤ _ := by
        unfold majorant
        refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
          (by norm_num))
        rw [← Real.rpow_natCast 2 j, ← Real.rpow_sub (by norm_num)]
        congr 2; ring

/-- The constant in the digit restriction theorem. -/
noncomputable def boxConst (ε : ℝ) : ℝ :=
  96 / (1 - (2 : ℝ) ^ (-(ε / 2))) + 8000 * (1 / (1 - 500 / 729) * (2 * winConst (ε / 2)))

lemma majorant_nonneg (A D : Set ℕ) (ε : ℝ) (j : ℕ) : 0 ≤ majorant A D ε j := by
  have : 0 ≤ ∑ i ∈ Finset.Icc (start ε j) j,
      (500 / 729 : ℝ) ^ (j - i) * ((maxCount A D (ε / 2) i : ℝ) / 2 ^ i) :=
    Finset.sum_nonneg fun i _ => by positivity
  unfold majorant; positivity

lemma sum_majorant_le {A : Set ℕ} (hA : AtMost 3 A) {D : Set ℕ}
    (hD : ∀ M ∈ D, ∀ M' ∈ D, M ∣ M' ∨ M' ∣ M) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) {J : ℕ}
    (hJ : 1 ≤ J) : ∑ j ∈ Finset.Icc J (2 * J), majorant A D ε j ≤ boxConst ε := by
  set r : ℝ := (2 : ℝ) ^ (-(ε / 2)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let W : ℕ → ℝ := fun i => (maxCount A D (ε / 2) i : ℝ) / 2 ^ i
  have hW0 : ∀ i, 0 ≤ W i := fun i => by positivity
  set J₁ := J - J / 2 with hJ₁
  have hJ₁pos : 1 ≤ J₁ := by omega
  have hWsum : ∑ i ∈ Finset.Icc J₁ (2 * J), W i ≤ 2 * winConst (ε / 2) := by
    have h1 := sum_maxCount_le hA hD (show 0 < ε / 2 by linarith) hJ₁pos
    have h2 := sum_maxCount_le hA hD (show 0 < ε / 2 by linarith) hJ
    have h3 : Finset.Icc J₁ (2 * J) ⊆ Finset.Icc J₁ (2 * J₁) ∪ Finset.Icc J (2 * J) := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_Icc] at hi ⊢
      omega
    calc ∑ i ∈ Finset.Icc J₁ (2 * J), W i
        ≤ ∑ i ∈ Finset.Icc J₁ (2 * J₁) ∪ Finset.Icc J (2 * J), W i :=
          Finset.sum_le_sum_of_subset_of_nonneg h3 fun i _ _ => hW0 i
      _ ≤ ∑ i ∈ Finset.Icc J₁ (2 * J₁), W i + ∑ i ∈ Finset.Icc J (2 * J), W i := by
          rw [← Finset.sum_union_inter]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hW0 i)
      _ ≤ _ := by linarith
  have hfirst : ∑ j ∈ Finset.Icc J (2 * J), (2 : ℝ) ^ (-(ε / 2 * j)) ≤ 1 / (1 - r) := by
    have h1 : ∀ j : ℕ, (2 : ℝ) ^ (-(ε / 2 * j)) = r ^ j := fun j => by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, one_div, ← tsum_geometric_of_lt_one hr0.le hr1]
    exact (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _ fun j _ => by positivity
  have hsecond : ∑ j ∈ Finset.Icc J (2 * J), ∑ i ∈ Finset.Icc (start ε j) j,
      (500 / 729 : ℝ) ^ (j - i) * W i ≤ 1 / (1 - 500 / 729) * (2 * winConst (ε / 2)) := by
    calc _ ≤ ∑ j ∈ Finset.Icc J (2 * J), ∑ i ∈ Finset.Icc J₁ (2 * J),
          if i ≤ j then (500 / 729 : ℝ) ^ (j - i) * W i else 0 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj := Finset.mem_Icc.1 hj
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ =>
            mul_nonneg (by positivity) (hW0 i)
          intro i hi
          have hi := Finset.mem_Icc.1 hi
          have h1 : (1 - ε / 2) * j ≤ i := (Nat.le_ceil _).trans (by exact_mod_cast hi.1)
          have h2 : (j : ℝ) ≤ 2 * i := by nlinarith [show (0 : ℝ) ≤ j by positivity]
          have h3 : j ≤ 2 * i := by exact_mod_cast h2
          exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hi.2⟩
      _ = ∑ i ∈ Finset.Icc J₁ (2 * J), (∑ j ∈ Finset.Icc J (2 * J),
          if i ≤ j then (500 / 729 : ℝ) ^ (j - i) else 0) * W i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      _ ≤ ∑ i ∈ Finset.Icc J₁ (2 * J), 1 / (1 - 500 / 729) * W i := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hW0 i)
          rw [← Finset.sum_filter, one_div, ← tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          rw [← Finset.sum_image (f := fun n => (500 / 729 : ℝ) ^ n) (g := fun j => j - i)]
          · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
              fun n _ => by positivity
          · intro a ha b hb h
            have ha := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
            have hb := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
            simp only at h
            omega
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
  unfold majorant boxConst
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hsecond (by norm_num))
  calc _ ≤ 96 * (1 / (1 - r)) := by gcongr
    _ = _ := by ring

/-! ## The restriction on a counterexample -/

/-- The mutual information in bits of the low part `(n + t) mod M` and the high part
`(n + t) div M` of a uniform element `n` of `S`. -/
noncomputable def mutualInfo (S : Finset ℕ) (M : ℕ) (t : ℤ) : ℝ :=
  entropy S (fun n => ((n : ℤ) + t) % M) + entropy S (fun n => ((n : ℤ) + t) / M) -
    Real.logb 2 S.card

lemma entropy_image {γ δ κ : Type*} [DecidableEq δ] [DecidableEq κ] (S : Finset γ) {g : γ → κ}
    (hg : Function.Injective g) (f : κ → δ) :
    entropy (S.image g) f = entropy S fun a => f (g a) := by
  have h : ∀ v, ((S.image g).filter fun b => f b = v).card =
      (S.filter fun a => f (g a) = v).card := fun v => by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hg]
  unfold entropy
  rw [Finset.image_image, Finset.card_image_of_injective _ hg]
  simp only [h]
  rfl

/-- A choice of a nonempty subset of the prefix `[0, 2^j)` and of a cut in the middle range. -/
def Admissible (A D : Set ℕ) (ε : ℝ) (j : ℕ) (S : Finset ℕ) (M : ℕ) : Prop :=
  S.Nonempty ∧ (∀ n ∈ S, n ∈ A ∧ n < 2 ^ j) ∧ M ∈ D ∧
    (2 : ℝ) ^ (ε * j) ≤ M ∧ (M : ℝ) ≤ 2 ^ ((1 - ε) * j)

lemma contribution_le {A : Set ℕ} (hA : AtMost 3 A) {D : Set ℕ} {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1 / 2) {j : ℕ} (hj : 1 ≤ j) {S : Finset ℕ} {M : ℕ} (h : Admissible A D ε j S M)
    (t : ℤ) : (S.card : ℝ) ^ 2 / 2 ^ j * 2 ^ (-2 * mutualInfo S M t) ≤ majorant A D ε j := by
  have h1 := entropy_le_rects (S.image (chart M t)) (h.1.image _)
  rw [entropy_image S (chart_injective M t), entropy_image S (chart_injective M t),
    Finset.card_image_of_injective _ (chart_injective M t)] at h1
  refine le_trans ?_ (rects_prefix_le hA hε hε1 hj h.2.1 h.2.2 t)
  rw [div_mul_eq_mul_div]
  gcongr
  exact h1

/-- **Theorem 1 of `boxes.md`.** Let `0 < ε < 1/2`. There is a constant `K` such that for every
set `D` of positive integers totally ordered by divisibility, every set `A` in which each integer
has at most three representations `a + b` with `a ≤ b`, and every `J ≥ 1`, the sum over the scales
`J ≤ j ≤ 2J` of the largest value of `|S|² 2^(-j) 2^(-2 I)` is at most `K`. The supremum is over
nonempty `S ⊆ A ∩ [0, 2^j)`, integers `t`, and cuts `M ∈ D` with `2^(εj) ≤ M ≤ 2^((1-ε)j)`. -/
theorem digit_restriction {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ K : ℝ, ∀ D : Set ℕ, (∀ M ∈ D, 0 < M) → (∀ M ∈ D, ∀ M' ∈ D, M ∣ M' ∨ M' ∣ M) →
      ∀ A : Set ℕ, AtMost 3 A → ∀ J : ℕ, 1 ≤ J →
        ∑ j ∈ Finset.Icc J (2 * J), ⨆ (S : Finset ℕ) (M : ℕ) (t : ℤ) (_ : Admissible A D ε j S M),
          ENNReal.ofReal ((S.card : ℝ) ^ 2 / 2 ^ j * 2 ^ (-2 * mutualInfo S M t)) ≤
        ENNReal.ofReal K := by
  refine ⟨boxConst ε, fun D _ hD A hA J hJ => ?_⟩
  calc _ ≤ ∑ j ∈ Finset.Icc J (2 * J), ENNReal.ofReal (majorant A D ε j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        refine iSup_le fun S => iSup_le fun M => iSup_le fun t => iSup_le fun h => ?_
        exact ENNReal.ofReal_le_ofReal
          (contribution_le hA hε hε1 (hJ.trans (Finset.mem_Icc.1 hj).1) h t)
    _ = ENNReal.ofReal (∑ j ∈ Finset.Icc J (2 * J), majorant A D ε j) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => majorant_nonneg A D ε j).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (sum_majorant_le hA hD hε hε1 hJ)

/-- **The count of exceptional scales.** At most `K c⁻² J 2^(-2u)` scales `J ≤ j ≤ 2J` allow a
choice with `|S| ≥ c 2^(j/2)` and mutual information at most `(1/2) log₂ J - u`. -/
theorem exceptional_scales {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ D : Set ℕ, (∀ M ∈ D, 0 < M) → (∀ M ∈ D, ∀ M' ∈ D, M ∣ M' ∨ M' ∣ M) →
      ∀ A : Set ℕ, AtMost 3 A → ∀ J : ℕ, 1 ≤ J → ∀ c u : ℝ, 0 < c →
        ({j ∈ Set.Icc J (2 * J) | ∃ (S : Finset ℕ) (M : ℕ) (t : ℤ), Admissible A D ε j S M ∧
            c * 2 ^ ((j : ℝ) / 2) ≤ S.card ∧
            mutualInfo S M t ≤ 1 / 2 * Real.logb 2 J - u}.ncard : ℝ) ≤
          K * c⁻¹ ^ 2 * J * 2 ^ (-2 * u) := by
  classical
  have hK : 0 ≤ boxConst ε := by
    have h1 : (2 : ℝ) ^ (-(ε / 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h2 : 0 < 1 - (2 : ℝ) ^ (-(ε / 2)) := by linarith
    have h3 := winConst_nonneg (show 0 < ε / 2 by linarith)
    unfold boxConst
    have : (0 : ℝ) < 1 - 500 / 729 := by norm_num
    positivity
  refine ⟨boxConst ε, hK, fun D _ hD A hA J hJ c u hc => ?_⟩
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  set B := (Finset.Icc J (2 * J)).filter fun j => ∃ (S : Finset ℕ) (M : ℕ) (t : ℤ),
    Admissible A D ε j S M ∧ c * 2 ^ ((j : ℝ) / 2) ≤ S.card ∧
      mutualInfo S M t ≤ 1 / 2 * Real.logb 2 J - u with hB
  have hset : {j ∈ Set.Icc J (2 * J) | ∃ (S : Finset ℕ) (M : ℕ) (t : ℤ), Admissible A D ε j S M ∧
      c * 2 ^ ((j : ℝ) / 2) ≤ S.card ∧ mutualInfo S M t ≤ 1 / 2 * Real.logb 2 J - u} =
      (B : Set ℕ) := by
    ext j; simp [hB]
  rw [hset, Set.ncard_coe_finset]
  have hterm : ∀ j ∈ B, c ^ 2 * 2 ^ (2 * u) / J ≤ majorant A D ε j := by
    intro j hj
    obtain ⟨hj, S, M, t, hadm, hcard, hinfo⟩ := Finset.mem_filter.1 hj
    refine le_trans ?_ (contribution_le hA hε hε1 (hJ.trans (Finset.mem_Icc.1 hj).1) hadm t)
    have h1 : c ^ 2 ≤ (S.card : ℝ) ^ 2 / 2 ^ j := by
      rw [le_div_iff₀ (by positivity)]
      calc c ^ 2 * 2 ^ j = (c * 2 ^ ((j : ℝ) / 2)) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast (2 ^ ((j : ℝ) / 2)), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast 2 j]
            congr 2; push_cast; ring
        _ ≤ _ := by gcongr
    have h2 : (2 : ℝ) ^ (2 * u) / J ≤ 2 ^ (-2 * mutualInfo S M t) := by
      calc (2 : ℝ) ^ (2 * u) / J = 2 ^ (2 * u - Real.logb 2 J) := by
            rw [Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hJ0]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc c ^ 2 * 2 ^ (2 * u) / J = c ^ 2 * (2 ^ (2 * u) / J) := by ring
      _ ≤ _ := by gcongr
  have h1 : (B.card : ℝ) * (c ^ 2 * 2 ^ (2 * u) / J) ≤ boxConst ε := by
    calc _ = ∑ _j ∈ B, c ^ 2 * 2 ^ (2 * u) / J := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ B, majorant A D ε j := Finset.sum_le_sum hterm
      _ ≤ ∑ j ∈ Finset.Icc J (2 * J), majorant A D ε j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ => majorant_nonneg A D ε j
      _ ≤ _ := sum_majorant_le hA hD hε hε1 hJ
  rw [← le_div_iff₀ (by positivity)] at h1
  refine h1.trans (le_of_eq ?_)
  rw [show -2 * u = -(2 * u) by ring, Real.rpow_neg (by norm_num)]
  field_simp

open Classical in
/-- The prefix `A ∩ [0, 2^j)`. -/
noncomputable def initial (A : Set ℕ) (j : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ j)).filter fun n => n ∈ A

lemma mem_initial {A : Set ℕ} {j n : ℕ} : n ∈ initial A j ↔ n < 2 ^ j ∧ n ∈ A := by
  classical
  rw [initial, Finset.mem_filter, Finset.mem_range]

lemma initial_card_ge {A : Set ℕ} {c : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (h : c * √((2 : ℝ) ^ (j - 1)) ≤
      ({a : ℕ | a ∈ A ∧ 1 ≤ a ∧ (a : ℝ) ≤ 2 ^ (j - 1)}.ncard : ℝ)) :
    c / √2 * 2 ^ ((j : ℝ) / 2) ≤ (initial A j).card := by
  have h1 : {a : ℕ | a ∈ A ∧ 1 ≤ a ∧ (a : ℝ) ≤ 2 ^ (j - 1)} ⊆ (initial A j : Set ℕ) := by
    rintro a ⟨ha, -, ha'⟩
    refine Finset.mem_coe.2 (mem_initial.2 ⟨?_, ha⟩)
    have h2 : a ≤ 2 ^ (j - 1) := by exact_mod_cast ha'
    exact h2.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h2
  refine le_trans (le_of_eq ?_) (h.trans (by exact_mod_cast h2))
  have h3 : (2 : ℝ) ^ ((j : ℝ) / 2) = √2 * √((2 : ℝ) ^ (j - 1)) := by
    rw [← Real.sqrt_mul (by norm_num), ← pow_succ', Nat.sub_add_cancel hj, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast 2 j, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [h3]
  have : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp

/-- **Consequence for a counterexample.** Suppose every integer has at most three representations
as `a + b` with `a ≤ b` in `A`, and `A` has at least `c √x` elements up to every large `x`. Then for
each `δ > 0` the proportion of scales `J ≤ j ≤ 2J` at which some allowed cut and some translation
give mutual information at most `(1/2 - δ) log₂ j` on the prefix `A ∩ [0, 2^j)` tends to zero. -/
theorem counterexample_digit_dependence {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) {D : Set ℕ}
    (hD0 : ∀ M ∈ D, 0 < M) (hD : ∀ M ∈ D, ∀ M' ∈ D, M ∣ M' ∨ M' ∣ M) {A : Set ℕ}
    (hA : AtMost 3 A) {c : ℝ} (hc : 0 < c)
    (hdense : ∀ᶠ x : ℝ in Filter.atTop,
      c * √x ≤ ({a : ℕ | a ∈ A ∧ 1 ≤ a ∧ (a : ℝ) ≤ x}.ncard : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun J : ℕ => ({j ∈ Set.Icc J (2 * J) | ∃ (M : ℕ) (t : ℤ), M ∈ D ∧
      (2 : ℝ) ^ (ε * j) ≤ M ∧ (M : ℝ) ≤ 2 ^ ((1 - ε) * j) ∧
        mutualInfo (initial A j) M t ≤ (1 / 2 - δ) * Real.logb 2 j}.ncard : ℝ) / J)
      Filter.atTop (nhds 0) := by
  obtain ⟨K, hK, hmain⟩ := exceptional_scales hε hε1
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hdense
  have hc' : 0 < c / √2 := div_pos hc (Real.sqrt_pos.2 (by norm_num))
  have hlim : Filter.Tendsto (fun J : ℕ => K * (c / √2)⁻¹ ^ 2 * (J : ℝ) ^ (-δ)) Filter.atTop
      (nhds 0) := by
    have := ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul
      (K * (c / √2)⁻¹ ^ 2)
    simpa using this
  refine squeeze_zero' (Filter.Eventually.of_forall fun J => by positivity) ?_ hlim
  have hpow : ∀ᶠ J : ℕ in Filter.atTop, x₀ ≤ (2 : ℝ) ^ (J - 1) := by
    have h1 : Filter.Tendsto (fun J : ℕ => (2 : ℝ) ^ (J - 1)) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (Filter.tendsto_sub_atTop_nat 1)
    exact h1.eventually_ge_atTop x₀
  have hlog : ∀ᶠ J : ℕ in Filter.atTop, 1 / δ ≤ Real.logb 2 J :=
    ((Real.tendsto_logb_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hpow, hlog, Filter.eventually_ge_atTop 1] with J hJ1 hJ2 hJ3
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ3
  have hbound := hmain D hD0 hD A hA J hJ3 (c / √2) (δ / 2 * Real.logb 2 J) hc'
  rw [div_le_iff₀ hJ0]
  refine le_trans ?_ (hbound.trans (le_of_eq ?_))
  · refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ ((Set.finite_Icc _ _).subset fun _ h => h.1))
    rintro j ⟨hj, M, t, hM, hM1, hM2, hI⟩
    have hj1 : 1 ≤ j := hJ3.trans hj.1
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    have hcard := initial_card_ge (A := A) (c := c) hj1 (hx₀ _ (hJ1.trans
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right hj.1 1))))
    have hne : (initial A j).Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < (initial A j).card := lt_of_lt_of_le (by positivity) hcard
      exact_mod_cast this
    refine ⟨hj, initial A j, M, t, ⟨hne, fun n hn => (mem_initial.1 hn).symm, hM, hM1, hM2⟩,
      hcard, hI.trans ?_⟩
    have hl1 : Real.logb 2 J ≤ Real.logb 2 j :=
      Real.logb_le_logb_of_le (by norm_num) hJ0 (by exact_mod_cast hj.1)
    have hl2 : Real.logb 2 j ≤ Real.logb 2 J + 1 := by
      calc Real.logb 2 j ≤ Real.logb 2 (J * 2) :=
            Real.logb_le_logb_of_le (by norm_num) hj0 (by
              have : (j : ℝ) ≤ 2 * J := by exact_mod_cast hj.2
              linarith)
        _ = _ := by rw [Real.logb_mul hJ0.ne' (by norm_num)]; simp
    have hl3 : 1 ≤ δ * Real.logb 2 J := by
      rw [div_le_iff₀ hδ] at hJ2; linarith
    rcases le_total δ (1 / 2) with h | h
    · nlinarith
    · nlinarith
  · rw [show -2 * (δ / 2 * Real.logb 2 J) = Real.logb 2 J * -δ by ring,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hJ0]
    ring

/-- The digit restriction for sets with at most two representations, as in Erdős Problem 158. -/
theorem digit_restriction_two {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ K : ℝ, ∀ D : Set ℕ, (∀ M ∈ D, 0 < M) → (∀ M ∈ D, ∀ M' ∈ D, M ∣ M' ∨ M' ∣ M) →
      ∀ A : Set ℕ, AtMost 2 A → ∀ J : ℕ, 1 ≤ J →
        ∑ j ∈ Finset.Icc J (2 * J), ⨆ (S : Finset ℕ) (M : ℕ) (t : ℤ) (_ : Admissible A D ε j S M),
          ENNReal.ofReal ((S.card : ℝ) ^ 2 / 2 ^ j * 2 ^ (-2 * mutualInfo S M t)) ≤
        ENNReal.ofReal K := by
  obtain ⟨K, hK⟩ := digit_restriction hε hε1
  exact ⟨K, fun D hD0 hD A hA J hJ => hK D hD0 hD A (hA.mono (by norm_num)) J hJ⟩

end Erdos158TwoRepresentations.Boxes
