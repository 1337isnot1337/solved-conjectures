import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pairs of heights on the axis of a circle

For heights `x ≠ y` on the axis of a unit circle, the two axial points form an isosceles triangle
with every point of the circle exactly when `x = -y`, `x = fh y` or `y = fh x`, where
`fh y = (y - 1 / y) / 2`.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical

/-- The height whose distance to the circle equals its distance to height `y`. -/
noncomputable def fh (y : ℝ) : ℝ := (y - 1 / y) / 2

/-- The relation on heights giving isosceles triangles with the circle points. -/
def AxRel (x y : ℝ) : Prop := x ≠ y ∧ (x = -y ∨ x = fh y ∨ y = fh x)

/-- The number of ordered related pairs. -/
noncomputable def axPairs (A : Finset ℝ) : ℕ := #{t ∈ A ×ˢ A | AxRel t.1 t.2}

lemma fh_neg (y : ℝ) : fh (-y) = -fh y := by
  unfold fh; rw [div_neg]; ring

lemma card_neg_pairs_le (A : Finset ℝ) :
    #{t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.1 = -t.2} ≤ 2 * (#(A.erase 0) / 2) := by
  have h1 : #{t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.1 = -t.2} ≤ #(A.erase 0) := by
    refine card_le_card_of_injOn Prod.fst (fun t ht => ?_) ?_
    · obtain ⟨h1, h2, h3⟩ := mem_filter.1 (mem_coe.1 ht)
      refine mem_coe.2 (mem_erase.2 ⟨fun h => h2 ?_, (mem_product.1 h1).1⟩)
      rw [h]; rw [h] at h3; linarith
    · rintro ⟨x, y⟩ hx ⟨x', y'⟩ hx' h
      obtain ⟨_, _, h3⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨_, _, h3'⟩ := mem_filter.1 (mem_coe.1 hx')
      simp only at h h3 h3' ⊢
      rw [Prod.mk.injEq]; exact ⟨h, by linarith⟩
  have h2 : Even #{t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.1 = -t.2} := by
    have h : ∑ _t ∈ {t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.1 = -t.2}, (1 : ZMod 2) = 0 := by
      refine sum_involution (fun t _ => (t.2, t.1)) (fun _ _ => by decide) ?_ ?_ ?_
      · rintro ⟨x, y⟩ ht _ h
        exact (mem_filter.1 ht).2.1 (Prod.mk.inj h).2
      · rintro ⟨x, y⟩ ht
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
        dsimp only at h2 h3
        exact mem_filter.2 ⟨mem_product.2 (mem_product.1 h1).symm, h2.symm, by
          dsimp only; linarith⟩
      · intro t _; rfl
    rw [sum_const, nsmul_one] at h
    exact (ZMod.natCast_eq_zero_iff_even).1 h
  obtain ⟨k, hk⟩ := h2
  omega

lemma card_fh_pairs_le (A : Finset ℝ) :
    #{t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.1 = fh t.2} ≤ #(A.erase 0) := by
  refine card_le_card_of_injOn Prod.snd (fun t ht => ?_) ?_
  · obtain ⟨h1, h2, h3⟩ := mem_filter.1 (mem_coe.1 ht)
    refine mem_coe.2 (mem_erase.2 ⟨fun h => h2 ?_, (mem_product.1 h1).2⟩)
    rw [h3, h]; simp [fh]
  · rintro ⟨x, y⟩ hx ⟨x', y'⟩ hx' h
    obtain ⟨_, _, h3⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨_, _, h3'⟩ := mem_filter.1 (mem_coe.1 hx')
    simp only at h h3 h3' ⊢
    rw [Prod.mk.injEq]; exact ⟨by rw [h3, h3', h], h⟩

lemma card_fh_pairs_swap (A : Finset ℝ) :
    #{t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.2 = fh t.1} = #{t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.1 = fh t.2} := by
  refine card_bij (fun t _ => (t.2, t.1)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ ht
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_product.2 (mem_product.1 h1).symm, Ne.symm h2, h3⟩
  · rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    exact h.symm
  · rintro ⟨x, y⟩ ht
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
    exact ⟨(y, x), mem_filter.2 ⟨mem_product.2 (mem_product.1 h1).symm, Ne.symm h2, h3⟩, rfl⟩

lemma axRel_filter (A : Finset ℝ) : {t ∈ A ×ˢ A | AxRel t.1 t.2} =
    {t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.1 = -t.2} ∪ ({t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.1 = fh t.2} ∪
      {t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.2 = fh t.1}) := by
  ext t
  rw [mem_union, mem_union]
  constructor
  · intro h
    obtain ⟨h1, h2, h3 | h3 | h3⟩ := mem_filter.1 h
    · exact Or.inl (mem_filter.2 ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl (mem_filter.2 ⟨h1, h2, h3⟩))
    · exact Or.inr (Or.inr (mem_filter.2 ⟨h1, h2, h3⟩))
  · rintro (h | h | h) <;> obtain ⟨h1, h2, h3⟩ := mem_filter.1 h
    · exact mem_filter.2 ⟨h1, h2, Or.inl h3⟩
    · exact mem_filter.2 ⟨h1, h2, Or.inr (Or.inl h3)⟩
    · exact mem_filter.2 ⟨h1, h2, Or.inr (Or.inr h3)⟩

/-- The axial lemma: a height zero costs at least one unordered pair. -/
theorem axPairs_le (A : Finset ℝ) :
    axPairs A ≤ 2 * (#(A.erase 0) + #(A.erase 0) / 2) := by
  have h1 := card_neg_pairs_le A
  have h2 := card_fh_pairs_le A
  have h3 := card_fh_pairs_swap A
  unfold axPairs
  rw [axRel_filter]
  have h4 := card_union_le {t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.1 = -t.2}
    ({t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.1 = fh t.2} ∪ {t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.2 = fh t.1})
  have h5 := card_union_le {t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.1 = fh t.2}
    {t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.2 = fh t.1}
  omega

/-! ### Extremal sets of heights -/

/-- Sets of nonzero heights closed under `fh` and negation, on which the three relations are
disjoint. -/
structure Good (A : Finset ℝ) : Prop where
  ne : ∀ x ∈ A, x ≠ 0
  sq : ∀ x ∈ A, 3 * x ^ 2 ≠ 1
  neg : ∀ x ∈ A, -x ∈ A
  cl : ∀ x ∈ A, fh x ∈ A

lemma fh_eq {x y : ℝ} (hx : x ≠ 0) : fh x = y ↔ x ^ 2 - 2 * y * x - 1 = 0 := by
  unfold fh
  constructor
  · rintro rfl; field_simp; ring
  · intro h; field_simp; linarith

lemma fh_ne_self {x : ℝ} (hx : x ≠ 0) : fh x ≠ x := by
  rw [Ne, fh_eq hx]; nlinarith [sq_nonneg x]

lemma fh_ne_neg {x : ℝ} (hx : x ≠ 0) (h3 : 3 * x ^ 2 ≠ 1) : fh x ≠ -x := by
  rw [Ne, fh_eq hx]; intro h; apply h3; linarith

lemma no_two_cycle {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (h3 : 3 * x ^ 2 ≠ 1) (hxy : x ≠ y)
    (h1 : x = fh y) (h2 : y = fh x) : False := by
  have e1 := (fh_eq hy).1 h1.symm
  have e2 := (fh_eq hx).1 h2.symm
  have e3 : (x - y) * (x + y) = 0 := by linear_combination e2 - e1
  rcases mul_eq_zero.1 e3 with h | h
  · exact hxy (sub_eq_zero.1 h)
  · exact fh_ne_neg hx h3 (by rw [← h2]; linarith)

/-- If `A` is closed under `fh`, and all but `r` of its elements have their negatives in it, the
three relations contribute fully. -/
lemma axPairs_ge {A N : Finset ℝ} (hne : ∀ x ∈ A, x ≠ 0) (hsq : ∀ x ∈ A, 3 * x ^ 2 ≠ 1)
    (hcl : ∀ x ∈ A, fh x ∈ A) (hN : N ⊆ A) (hneg : ∀ x ∈ N, -x ∈ A) :
    #N + 2 * #A ≤ axPairs A := by
  unfold axPairs
  rw [axRel_filter, card_union_of_disjoint, card_union_of_disjoint, card_fh_pairs_swap]
  · have h1 : #N ≤ #{t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.1 = -t.2} := by
      refine card_le_card_of_injOn (fun x => (x, -x)) (fun x hx => ?_) fun a _ b _ h =>
        (Prod.mk.inj h).1
      refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨hN hx, hneg x hx⟩, fun h => ?_, ?_⟩)
      · dsimp only at h; exact hne x (hN hx) (by linarith)
      · simp
    have h2 : #A ≤ #{t ∈ A ×ˢ A | t.1 ≠ t.2 ∧ t.1 = fh t.2} := by
      refine card_le_card_of_injOn (fun x => (fh x, x)) (fun x hx => ?_) fun a _ b _ h =>
        (Prod.mk.inj h).2
      exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨hcl x hx, hx⟩, fh_ne_self (hne x hx), rfl⟩)
    omega
  · rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    obtain ⟨h3, h4, h5⟩ := mem_filter.1 h1
    obtain ⟨_, _, h6⟩ := mem_filter.1 h2
    obtain ⟨hx, hy⟩ := mem_product.1 h3
    exact no_two_cycle (hne x hx) (hne y hy) (hsq x hx) h4 h5 h6
  · rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    obtain ⟨h3, h4, h5⟩ := mem_filter.1 h1
    obtain ⟨hx, hy⟩ := mem_product.1 h3
    dsimp only at hx hy h4 h5
    rcases mem_union.1 h2 with h2 | h2
    · obtain ⟨_, _, h6⟩ := mem_filter.1 h2
      exact fh_ne_neg (hne y hy) (hsq y hy) (by dsimp only at h6; rw [← h6, h5])
    · obtain ⟨_, _, h6⟩ := mem_filter.1 h2
      exact fh_ne_neg (hne x hx) (hsq x hx) (by dsimp only at h6; rw [← h6]; linarith)

lemma Good.exists_new {A : Finset ℝ} (h : Good A) (hA : A.Nonempty) :
    ∃ x, x ∉ A ∧ x ≠ 0 ∧ 3 * x ^ 2 ≠ 1 ∧ fh x ∈ A := by
  by_contra hno
  push Not at hno
  set r : ℝ → ℝ := fun y => √(y ^ 2 + 1) with hr
  have hr2 : ∀ y, r y ^ 2 = y ^ 2 + 1 := fun y => Real.sq_sqrt (by positivity)
  have hrp : ∀ y, 0 < r y := fun y => Real.sqrt_pos.2 (by positivity)
  have key : ∀ y ∈ A, ∀ s : ℝ, s ^ 2 = 1 → y + s * r y ∈ A ∧ fh (y + s * r y) = y := by
    intro y hy s hs
    have hx0 : y + s * r y ≠ 0 := by
      intro h0
      have : (s * r y) ^ 2 = y ^ 2 := by
        have : s * r y = -y := by linarith
        rw [this]; ring
      rw [mul_pow, hs, hr2] at this; linarith
    have hf : fh (y + s * r y) = y := by
      rw [fh_eq hx0]; linear_combination s ^ 2 * hr2 y + (y ^ 2 + 1) * hs
    refine ⟨?_, hf⟩
    by_contra hxA
    refine hno _ hxA hx0 (fun h3 => ?_) (by rw [hf]; exact hy)
    have e := (fh_eq hx0).1 hf
    set x := y + s * r y with hxdef
    -- then `y = -x`
    have e4 : x * (x + y) = 0 := by linear_combination -e / 2 + h3 / 2
    have hyx : y = -x := by
      rcases mul_eq_zero.1 e4 with h | h
      · exact absurd h hx0
      · linarith
    exact h.sq y hy (by rw [hyx, neg_sq]; exact h3)
  have hle : #(A ×ˢ ({1, -1} : Finset ℝ)) ≤ #A := by
    refine card_le_card_of_injOn (fun t => t.1 + t.2 * r t.1) (fun t ht => ?_) ?_
    · obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 ht)
      have hs : t.2 ^ 2 = 1 := by
        simp only [mem_insert, mem_singleton] at h2
        rcases h2 with h2 | h2 <;> rw [h2] <;> norm_num
      exact (key _ h1 _ hs).1
    · rintro ⟨y, s⟩ ht ⟨y', s'⟩ ht' heq
      obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 ht)
      obtain ⟨h1', h2'⟩ := mem_product.1 (mem_coe.1 ht')
      simp only [mem_insert, mem_singleton] at h1 h2 h1' h2' heq
      have hs : s ^ 2 = 1 := by rcases h2 with h2 | h2 <;> rw [h2] <;> norm_num
      have hs' : s' ^ 2 = 1 := by rcases h2' with h2 | h2 <;> rw [h2] <;> norm_num
      have hyy : y = y' := by rw [← (key y h1 s hs).2, ← (key y' h1' s' hs').2, heq]
      subst hyy
      rw [Prod.mk.injEq]
      exact ⟨rfl, mul_right_cancel₀ (hrp y).ne' (add_left_cancel heq)⟩
  rw [card_product, card_pair (by norm_num)] at hle
  have := card_pos.2 hA
  omega

lemma Good.extend {A : Finset ℝ} (h : Good A) (hA : A.Nonempty) (k : ℕ) :
    ∃ A', Good A' ∧ A ⊆ A' ∧ #A' = #A + 2 * k := by
  induction k with
  | zero => exact ⟨A, h, Subset.rfl, rfl⟩
  | succ k ih =>
    obtain ⟨A', hg, hsub, hc⟩ := ih
    obtain ⟨x, hx, hx0, hx3, hxf⟩ := hg.exists_new (hA.mono hsub)
    have hnx : -x ∉ A' := fun h1 => hx (by simpa using hg.neg _ h1)
    have hne : x ≠ -x := fun h1 => hx0 (by linarith)
    refine ⟨insert x (insert (-x) A'), ⟨?_, ?_, ?_, ?_⟩,
      hsub.trans ((subset_insert _ _).trans (subset_insert _ _)), ?_⟩
    · intro y hy
      simp only [mem_insert] at hy
      rcases hy with rfl | rfl | hy
      · exact hx0
      · exact neg_ne_zero.2 hx0
      · exact hg.ne y hy
    · intro y hy
      simp only [mem_insert] at hy
      rcases hy with rfl | rfl | hy
      · exact hx3
      · rwa [neg_sq]
      · exact hg.sq y hy
    · intro y hy
      simp only [mem_insert] at hy ⊢
      rcases hy with rfl | rfl | hy
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (neg_neg _)
      · exact Or.inr (Or.inr (hg.neg y hy))
    · intro y hy
      simp only [mem_insert] at hy ⊢
      rcases hy with rfl | rfl | hy
      · exact Or.inr (Or.inr hxf)
      · exact Or.inr (Or.inr (by rw [fh_neg]; exact hg.neg _ hxf))
      · exact Or.inr (Or.inr (hg.cl y hy))
    · rw [card_insert_of_notMem, card_insert_of_notMem hnx, hc]
      · ring
      · rw [mem_insert, not_or]; exact ⟨hne, hx⟩

/-- Extremal sets of any larger size containing a good set. -/
lemma Good.exists_full {A : Finset ℝ} (h : Good A) (hA : A.Nonempty) (h2 : Even #A) {m : ℕ}
    (hm : #A ≤ m) : ∃ A', A ⊆ A' ∧ #A' = m ∧ 0 ∉ A' ∧ axPairs A' = 2 * (m + m / 2) := by
  have hup : ∀ A' : Finset ℝ, #A' = m → 0 ∉ A' → axPairs A' ≤ 2 * (m + m / 2) := by
    intro A' h1 h3
    have := axPairs_le A'
    rwa [erase_eq_of_notMem h3, h1] at this
  obtain ⟨A₁, hg, hsub, hc⟩ := h.extend hA ((m - #A) / 2)
  have h0 : (0 : ℝ) ∉ A₁ := fun h3 => hg.ne 0 h3 rfl
  rcases Nat.even_or_odd m with hm2 | hm2
  · have hc' : #A₁ = m := by
      obtain ⟨i, hi⟩ := h2; obtain ⟨j, hj⟩ := hm2; omega
    refine ⟨A₁, hsub, hc', h0, le_antisymm (hup _ hc' h0) ?_⟩
    have h3 := axPairs_ge hg.ne hg.sq hg.cl Subset.rfl hg.neg
    obtain ⟨j, hj⟩ := hm2; omega
  · obtain ⟨x, hx, hx0, hx3, hxf⟩ := hg.exists_new (hA.mono hsub)
    have hc' : #(insert x A₁) = m := by
      rw [card_insert_of_notMem hx]
      obtain ⟨i, hi⟩ := h2; obtain ⟨j, hj⟩ := hm2; omega
    have h0' : (0 : ℝ) ∉ insert x A₁ := by
      rw [mem_insert, not_or]; exact ⟨hx0.symm, h0⟩
    refine ⟨insert x A₁, hsub.trans (subset_insert _ _), hc', h0',
      le_antisymm (hup _ hc' h0') ?_⟩
    have h3 := axPairs_ge (A := insert x A₁) (N := A₁)
      (fun y hy => by
        rcases mem_insert.1 hy with rfl | hy
        · exact hx0
        · exact hg.ne y hy)
      (fun y hy => by
        rcases mem_insert.1 hy with rfl | hy
        · exact hx3
        · exact hg.sq y hy)
      (fun y hy => by
        rcases mem_insert.1 hy with rfl | hy
        · exact mem_insert_of_mem hxf
        · exact mem_insert_of_mem (hg.cl y hy))
      (subset_insert _ _) (fun y hy => mem_insert_of_mem (hg.neg y hy))
    rw [card_insert_of_notMem hx] at hc' h3
    obtain ⟨j, hj⟩ := hm2; omega

/-- The cycle `b ↦ -a ↦ -b ↦ a ↦ b` of `fh`, and a further preimage of `a`. -/
lemma exists_base : ∃ a b : ℝ, Good {a, -a, b, -b} ∧ #({a, -a, b, -b} : Finset ℝ) = 4 ∧
    Good {b⁻¹, -b⁻¹, a, -a, b, -b} ∧ #({b⁻¹, -b⁻¹, a, -a, b, -b} : Finset ℝ) = 6 ∧
    b⁻¹ + -b = 2 * a := by
  set r := √5 with hr
  have hr2 : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr1 : 2.2 < r := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr3 : r < 2.25 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  set b := √(1 - 2 * r / 5) with hb
  have hb2 : b ^ 2 = 1 - 2 * r / 5 := Real.sq_sqrt (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith)
  set a := (b⁻¹ - b) / 2 with ha
  have hab : a * b = r / 5 := by
    rw [ha]
    have : (b⁻¹ - b) / 2 * b = (1 - b ^ 2) / 2 := by field_simp
    rw [this, hb2]; ring
  have ha0 : 0 < a := pos_of_mul_pos_left (by rw [hab]; linarith) hb0.le
  have ha2 : a ^ 2 = 1 + 2 * r / 5 := by
    have h1 : a ^ 2 * b ^ 2 = 1 / 5 := by rw [← mul_pow, hab, div_pow, hr2]; norm_num
    have h2 : (1 + 2 * r / 5) * b ^ 2 = 1 / 5 := by rw [hb2]; linear_combination -4 / 25 * hr2
    exact mul_right_cancel₀ (pow_ne_zero 2 hb0.ne') (h1.trans h2.symm)
  have hi0 : 0 < b⁻¹ := inv_pos.2 hb0
  have hi : b⁻¹ = b + 2 * a := by rw [ha]; ring
  have hia : a < b⁻¹ := by linarith
  have hba : b < a := by nlinarith
  have hfb : fh b = -a := by rw [ha, fh, one_div]; ring
  have hfa : fh a = b := by
    rw [fh_eq ha0.ne', ha2]; linear_combination -2 * hab
  have hfi : fh b⁻¹ = a := by rw [ha, fh, one_div, inv_inv]
  have hb3 : 3 * b ^ 2 ≠ 1 := by rw [hb2]; intro h; linarith
  have ha3 : 3 * a ^ 2 ≠ 1 := by rw [ha2]; intro h; linarith
  have hi3 : 3 * b⁻¹ ^ 2 ≠ 1 := by
    have : a ^ 2 < b⁻¹ ^ 2 := by nlinarith
    rw [ha2] at this; intro h; linarith
  refine ⟨a, b, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, by rw [ha]; ring⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [ne_eq, neg_eq_zero] <;>
      first | exact ha0.ne' | exact hb0.ne'
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | assumption | rwa [neg_sq]
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with h | h | h | h <;> rw [h] <;> simp only [fh_neg, hfa, hfb] <;> simp
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · intro h; linarith
    · simp only [mem_insert, mem_singleton, not_or]; constructor <;> intro h <;> linarith
    · simp only [mem_insert, mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with h | h | h | h | h | h <;> rw [h] <;> simp only [ne_eq, neg_eq_zero] <;>
      first | exact hi0.ne' | exact ha0.ne' | exact hb0.ne'
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with h | h | h | h | h | h <;> rw [h] <;> first | assumption | rwa [neg_sq]
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with h | h | h | h | h | h <;> rw [h] <;> simp
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with h | h | h | h | h | h <;> rw [h] <;> simp only [fh_neg, hfa, hfb, hfi] <;> simp
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_insert_of_notMem, card_pair]
    · intro h; linarith
    · simp only [mem_insert, mem_singleton, not_or]; constructor <;> intro h <;> linarith
    · simp only [mem_insert, mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith
    · simp only [mem_insert, mem_singleton, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
    · simp only [mem_insert, mem_singleton, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

/-- The axial bound is attained for every size at least four, without height zero. -/
theorem exists_axial {m : ℕ} (hm : 4 ≤ m) :
    ∃ A : Finset ℝ, #A = m ∧ 0 ∉ A ∧ axPairs A = 2 * (m + m / 2) := by
  obtain ⟨a, b, h1, h2, _⟩ := exists_base
  obtain ⟨A, _, h3⟩ := h1.exists_full (m := m) (by simp) (by rw [h2]; decide) (by rw [h2]; exact hm)
  exact ⟨A, h3⟩

/-- For size at least six an extremal set may contain three equally spaced heights. -/
theorem exists_axial_mid {m : ℕ} (hm : 6 ≤ m) :
    ∃ A : Finset ℝ, #A = m ∧ 0 ∉ A ∧ axPairs A = 2 * (m + m / 2) ∧
      ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ x + y = 2 * z := by
  obtain ⟨a, b, _, _, h1, h2, h3⟩ := exists_base
  obtain ⟨A, hs, h4, h5, h6⟩ := h1.exists_full (m := m) (by simp) (by rw [h2]; decide) (by rw [h2]; exact hm)
  refine ⟨A, h4, h5, h6, b⁻¹, hs (by simp), -b, hs (by simp), a, hs (by simp), fun h => ?_, h3⟩
  have hb := h1.ne b (by simp)
  have h7 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  rw [h] at h7
  nlinarith [mul_self_nonneg b]

end ErdosPurdyIsoscelesTriangles
