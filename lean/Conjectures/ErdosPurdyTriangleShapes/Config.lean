import Conjectures.ErdosPurdyTriangleShapes.Count
import Mathlib.Data.Fin.Tuple.Sort

/-!
# First consequences of planarity

Two points of one plane have common completions in any two other planes.  This determines the
weights of an equilateral target, excludes other targets from dimension `8` on, and leaves constant
weights or a geometric progression in dimension `6`.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {τ : Target} {S : Finset E}
  {r : ℕ} {P : Fin r → Submodule ℝ E} {o : E} {δ : ℝ}

/-- The weight of a point. -/
noncomputable def wgt (o x : E) : ℝ := ‖x - o‖ ^ 2

lemma mem_inP {P : Submodule ℝ E} {x : E} : x ∈ inP S o P ↔ x ∈ S ∧ x - o ∈ P := by
  simp [inP]

namespace Planar

variable (h : Planar τ S P o δ)
include h

lemma wgt_pos {x : E} (hx : x ∈ S) : 0 < wgt o x := by
  have := norm_pos_iff.2 (sub_ne_zero.2 (h.ne x hx)); unfold wgt; positivity

lemma disj {i j : Fin r} (hij : i ≠ j) : Disjoint (inP S o (P i)) (inP S o (P j)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨a, b⟩ := mem_inP.1 hx
  exact h.ne x a (sub_eq_zero.1 (frame_disj h.frame hij b (mem_inP.1 hx').2))

lemma biUnion_eq : univ.biUnion (fun i => inP S o (P i)) = S := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, mem_inP]
  exact ⟨fun ⟨i, hi⟩ => hi.1, fun hx => (h.mem x hx).imp fun i hi => ⟨hx, hi⟩⟩

lemma sum_card : ∑ i, #(inP S o (P i)) = #S := by
  rw [← card_biUnion fun i _ j _ hij => h.disj hij, h.biUnion_eq]

lemma card_le (i : Fin r) : (#(inP S o (P i)) : ℝ) ≤ (1 / r + r * δ) * #S := by
  have hr : 0 < r := i.pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h0 : ∑ i, (#(inP S o (P i)) : ℝ) = #S := by exact_mod_cast h.sum_card
  rw [← add_sum_erase _ _ (mem_univ i)] at h0
  have h3 : ∑ _l ∈ univ.erase i, (1 / (r : ℝ) - δ) * #S ≤
      ∑ l ∈ univ.erase i, (#(inP S o (P l)) : ℝ) := sum_le_sum fun l _ => h.size l
  rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one] at h3
  have h4 : ((r : ℝ) - 1) * ((1 / r - δ) * #S) = (1 - 1 / r - r * δ) * #S + δ * #S := by
    field_simp; ring
  rw [h4] at h3
  have h5 := h.bad i
  by_cases hS : (inP S o (P i)) = ∅
  · rw [hS, card_empty, Nat.cast_zero]
    have h6 := h.size i
    rw [hS, card_empty, Nat.cast_zero] at h6
    rcases (Nat.cast_nonneg (α := ℝ) #S).eq_or_lt with h7 | h7
    · rw [← h7]; simp
    · have h8 : 1 / (r : ℝ) - δ ≤ 0 := by
        by_contra hc; push Not at hc; exact absurd h6 (not_le.2 (mul_pos hc h7))
      have h9 : 0 < 1 / (r : ℝ) := by positivity
      have : 0 ≤ 1 / (r : ℝ) + r * δ := by
        have : 0 ≤ (r : ℝ) * δ := mul_nonneg hr'.le (by linarith)
        linarith
      positivity
  · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hS
    have h6 := (Nat.cast_nonneg _).trans (h5 x hx)
    have h7 : (0 : ℝ) < #S := by exact_mod_cast card_pos.2 ⟨x, (mem_inP.1 hx).1⟩
    have h8 : 0 ≤ δ := nonneg_of_mul_nonneg_left h6 (by positivity)
    have := mul_nonneg h8 h7.le
    linarith

lemma Q_iff {i j k : Fin r} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x y z : E}
    (hx : x ∈ inP S o (P i)) (hy : y ∈ inP S o (P j)) (hz : z ∈ inP S o (P k)) :
    τ.Q x y z ↔ τ.R (wgt o x) (wgt o y) (wgt o z) :=
  τ.Q_iff_R (frame_inner h.frame hij (mem_inP.1 hx).2 (mem_inP.1 hy).2)
    (frame_inner h.frame hjk (mem_inP.1 hy).2 (mem_inP.1 hz).2)
    (frame_inner h.frame hik.symm (mem_inP.1 hz).2 (mem_inP.1 hx).2)

/-- Pairs which do not complete `x`. -/
lemma bad_pairs {i j k : Fin r} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : E}
    (hx : x ∈ inP S o (P i)) :
    (#{t ∈ inP S o (P j) ×ˢ inP S o (P k) | ¬ τ.R (wgt o x) (wgt o t.1) (wgt o t.2)} : ℝ) ≤
      δ * (#S : ℝ) ^ 2 := by
  refine le_trans ?_ (h.bad i x hx)
  refine Nat.cast_le.2 (card_le_card ?_)
  rintro ⟨y, z⟩ ht
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  obtain ⟨hy, hz⟩ := mem_product.1 h1
  exact mem_filter.2 ⟨mk_mem_product (mem_inP.1 hy).1 (mem_inP.1 hz).1,
    ⟨j, k, hij.symm, hik.symm, hjk, (mem_inP.1 hy).2, (mem_inP.1 hz).2⟩,
    fun hq => h2 ((h.Q_iff hij hik hjk hx hy hz).1 hq)⟩

/-- Common completions of two points, avoiding prescribed small sets of pairs. -/
lemma common {i j k : Fin r} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x x' : E}
    (hx : x ∈ inP S o (P i)) (hx' : x' ∈ inP S o (P i)) (B : Finset (E × E))
    (hB : (#B : ℝ) + 2 * δ * (#S : ℝ) ^ 2 < #(inP S o (P j)) * #(inP S o (P k))) :
    ∃ y ∈ inP S o (P j), ∃ z ∈ inP S o (P k), (y, z) ∉ B ∧
      τ.R (wgt o x) (wgt o y) (wgt o z) ∧ τ.R (wgt o x') (wgt o y) (wgt o z) := by
  by_contra hno
  push Not at hno
  have hsub : inP S o (P j) ×ˢ inP S o (P k) ⊆ B ∪
      ({t ∈ inP S o (P j) ×ˢ inP S o (P k) | ¬ τ.R (wgt o x) (wgt o t.1) (wgt o t.2)} ∪
      {t ∈ inP S o (P j) ×ˢ inP S o (P k) | ¬ τ.R (wgt o x') (wgt o t.1) (wgt o t.2)}) := by
    rintro ⟨y, z⟩ ht
    obtain ⟨hy, hz⟩ := mem_product.1 ht
    simp only [mem_union, mem_filter, ht, true_and]
    have := hno y hy z hz
    tauto
  have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have h2 : ((#(inP S o (P j) ×ˢ inP S o (P k)) : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 h1
  rw [card_product] at h2
  push_cast at h2
  have h3 := h.bad_pairs hij hik hjk hx
  have h4 := h.bad_pairs hij hik hjk hx'
  linarith

lemma exists_third (hr : 3 ≤ r) (i j : Fin r) : ∃ k, k ≠ i ∧ k ≠ j := by
  have h1 : #((univ.erase i).erase j) ≥ 1 := by
    have h2 := pred_card_le_card_erase (s := univ.erase i) (a := j)
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨k, hk⟩ := card_pos.1 h1
  simp only [mem_erase, mem_univ, and_true] at hk
  exact ⟨k, hk.2, hk.1⟩

omit h in
/-- The smallness of the error. -/
def Small (r : ℕ) (δ : ℝ) : Prop := 0 ≤ δ ∧ 100 * (r : ℝ) ^ 4 * δ ≤ 1

omit h in
lemma Small.half {r : ℕ} (hr : 3 ≤ r) (hs : Small r δ) : 1 / (2 * (r : ℝ)) ≤ 1 / r - δ ∧
    δ * (100 * (r : ℝ) ^ 2) ≤ 1 := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨h0, h1⟩ := hs
  have hr2 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : δ * (100 * (r : ℝ) ^ 2) ≤ 1 := by nlinarith
  refine ⟨?_, h2⟩
  have h3 : δ ≤ 1 / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]
    have : 2 * (r : ℝ) ≤ 100 * (r : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h4 : 1 / (r : ℝ) = 1 / (2 * r) + 1 / (2 * r) := by field_simp; norm_num
  linarith

lemma card_ge (hr : 3 ≤ r) (hs : Small r δ) (i : Fin r) :
    1 / (2 * (r : ℝ)) * #S ≤ #(inP S o (P i)) :=
  (mul_le_mul_of_nonneg_right (Small.half hr hs).1 (Nat.cast_nonneg _)).trans (h.size i)

lemma prod_gt (hr : 3 ≤ r) (hs : Small r δ) (hS : 0 < #S) (i j : Fin r) :
    24 * δ * (#S : ℝ) ^ 2 < #(inP S o (P i)) * #(inP S o (P j)) := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hS' : (0 : ℝ) < #S := by exact_mod_cast hS
  have h1 := mul_le_mul (h.card_ge hr hs i) (h.card_ge hr hs j) (by positivity) (by positivity)
  refine lt_of_lt_of_le ?_ h1
  have h2 := (Small.half hr hs).2
  have h3 : 24 * δ < 1 / (2 * (r : ℝ)) * (1 / (2 * r)) := by
    rw [div_mul_div_comm, lt_div_iff₀ (by positivity)]
    nlinarith
  calc 24 * δ * (#S : ℝ) ^ 2 < 1 / (2 * (r : ℝ)) * (1 / (2 * r)) * (#S : ℝ) ^ 2 := by gcongr
    _ = _ := by ring

lemma common' (hr : 3 ≤ r) (hs : Small r δ) {i j k : Fin r} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {x x' : E} (hx : x ∈ inP S o (P i)) (hx' : x' ∈ inP S o (P i)) :
    ∃ y ∈ inP S o (P j), ∃ z ∈ inP S o (P k),
      τ.R (wgt o x) (wgt o y) (wgt o z) ∧ τ.R (wgt o x') (wgt o y) (wgt o z) := by
  have hS : 0 < #S := card_pos.2 ⟨x, (mem_inP.1 hx).1⟩
  obtain ⟨y, hy, z, hz, -, h1⟩ := h.common hij hik hjk hx hx' ∅ (by
    have := h.prod_gt hr hs hS j k
    have : 0 ≤ δ * (#S : ℝ) ^ 2 := mul_nonneg hs.1 (by positivity)
    rw [card_empty, Nat.cast_zero]; linarith)
  exact ⟨y, hy, z, hz, h1⟩

lemma nonempty (hr : 3 ≤ r) (hs : Small r δ) (hS : 0 < #S) (i : Fin r) :
    (inP S o (P i)).Nonempty := by
  rw [← card_pos]
  have h1 := h.card_ge hr hs i
  have hS' : (0 : ℝ) < #S := by exact_mod_cast hS
  have hr' : (0 : ℝ) < r := by exact_mod_cast i.pos
  have : (0 : ℝ) < #(inP S o (P i)) := lt_of_lt_of_le (by positivity) h1
  exact_mod_cast this

lemma α_pos (hr : 3 ≤ r) (hs : Small r δ) (hS : 0 < #S) : 0 < τ.α := by
  let i : Fin r := ⟨0, by omega⟩
  obtain ⟨j, hj, -⟩ := h.exists_third hr i i
  obtain ⟨k, hk, hk'⟩ := h.exists_third hr i j
  obtain ⟨x, hx⟩ := h.nonempty hr hs hS i
  obtain ⟨y, hy, z, hz, h1, -⟩ := h.common' hr hs hj.symm hk.symm hk'.symm hx hx
  exact h1.α_pos (h.wgt_pos (mem_inP.1 hx).1) (h.wgt_pos (mem_inP.1 hy).1)
    (h.wgt_pos (mem_inP.1 hz).1)

/-- For an equilateral target all weights agree. -/
lemma equilateral_const (hr : 3 ≤ r) (hs : Small r δ) (heq : τ.α = τ.β ∧ τ.β = τ.γ) :
    ∀ x ∈ S, ∀ y ∈ S, wgt o x = wgt o y := by
  have hR : ∀ {u v w : ℝ}, τ.R u v w → u = v ∧ v = w := by
    rintro u v w ⟨t, _, h⟩
    unfold Per at h
    rw [← heq.2, ← heq.1] at h
    rcases h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
      ⟨e1, e2, e3⟩ <;> exact ⟨e1.trans e2.symm, e2.trans e3.symm⟩
  have h1 : ∀ i, ∀ x ∈ inP S o (P i), ∀ x' ∈ inP S o (P i), wgt o x = wgt o x' := by
    intro i x hx x' hx'
    obtain ⟨j, hj, -⟩ := h.exists_third hr i i
    obtain ⟨k, hk, hk'⟩ := h.exists_third hr i j
    obtain ⟨y, hy, z, hz, a, b⟩ := h.common' hr hs hj.symm hk.symm hk'.symm hx hx'
    exact (hR a).1.trans (hR b).1.symm
  intro x hx y hy
  obtain ⟨i, hi⟩ := h.mem x hx
  obtain ⟨j, hj⟩ := h.mem y hy
  have hx := mem_inP.2 ⟨hx, hi⟩
  have hy := mem_inP.2 ⟨hy, hj⟩
  by_cases hij : i = j
  · subst hij; exact h1 i x hx y hy
  · obtain ⟨k, hk, hk'⟩ := h.exists_third hr i j
    obtain ⟨y', hy', z, hz, a, -⟩ := h.common' hr hs hij hk.symm hk'.symm hx hx
    exact (hR a).1.trans (h1 j y' hy' y hy)

omit h in
lemma four_sorted (hα : 0 < τ.α) (w : Fin 4 → ℝ)
    (hR : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → τ.R (w i) (w j) (w k)) :
    τ.α = τ.β ∧ τ.β = τ.γ := by
  have hm := Tuple.monotone_sort w
  set σ := Tuple.sort w
  have hne : ∀ a b : Fin 4, a ≠ b → σ a ≠ σ b := fun a b hab he => hab (σ.injective he)
  exact Target.equilateral_of_four hα (hm (show (0 : Fin 4) ≤ 1 by decide))
    (hm (show (1 : Fin 4) ≤ 2 by decide)) (hm (show (2 : Fin 4) ≤ 3 by decide))
    (hR _ _ _ (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)))
    (hR _ _ _ (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)))
    (hR _ _ _ (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)))
    (hR _ _ _ (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)))

/-- From dimension `8` on the target is equilateral. -/
lemma equilateral_of_four_planes (hr : 4 ≤ r) (hs : Small r δ) (hS : 0 < #S) :
    τ.α = τ.β ∧ τ.β = τ.γ := by
  have hr3 : 3 ≤ r := by omega
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hα := h.α_pos hr3 hs hS
  have hS' : (0 : ℝ) < #S := by exact_mod_cast hS
  have ne : ∀ a b : ℕ, ∀ ha : a < r, ∀ hb : b < r, a ≠ b → (⟨a, ha⟩ : Fin r) ≠ ⟨b, hb⟩ :=
    fun a b ha hb hab he => hab (congrArg Fin.val he)
  set i0 : Fin r := ⟨0, by omega⟩
  set i1 : Fin r := ⟨1, by omega⟩
  set i2 : Fin r := ⟨2, by omega⟩
  set i3 : Fin r := ⟨3, by omega⟩
  have n01 : i0 ≠ i1 := ne _ _ _ _ (by norm_num)
  have n02 : i0 ≠ i2 := ne _ _ _ _ (by norm_num)
  have n03 : i0 ≠ i3 := ne _ _ _ _ (by norm_num)
  have n12 : i1 ≠ i2 := ne _ _ _ _ (by norm_num)
  have n13 : i1 ≠ i3 := ne _ _ _ _ (by norm_num)
  have n23 : i2 ≠ i3 := ne _ _ _ _ (by norm_num)
  obtain ⟨x, hx⟩ := h.nonempty hr3 hs hS i0
  set X : Fin r → Finset E := fun i => inP S o (P i) with hX
  let f : Fin r → E → Finset E := fun j y => {z ∈ X j | ¬ τ.R (wgt o x) (wgt o y) (wgt o z)}
  have hsum : ∀ j, j ≠ i0 → j ≠ i1 → ∑ y ∈ X i1, (#(f j y) : ℝ) ≤ δ * (#S : ℝ) ^ 2 := by
    intro j h1 h2
    refine le_trans (le_of_eq ?_) (h.bad_pairs n01 h1.symm h2.symm hx)
    rw [card_filter, sum_product]
    push_cast
    refine sum_congr rfl fun y _ => ?_
    rw [card_filter]; push_cast; rfl
  obtain ⟨y, hy, hfy⟩ : ∃ y ∈ X i1, ((#(f i2 y) : ℝ) + #(f i3 y)) * #(X i1) ≤
      2 * δ * (#S : ℝ) ^ 2 := by
    by_contra hno
    push Not at hno
    have hne := h.nonempty hr3 hs hS i1
    have h1 := sum_lt_sum_of_nonempty hne hno
    rw [sum_const, ← sum_mul, sum_add_distrib, nsmul_eq_mul, mul_comm] at h1
    have h2 : (0 : ℝ) < #(X i1) := by exact_mod_cast card_pos.2 hne
    have h3 := lt_of_mul_lt_mul_right h1 h2.le
    have := hsum i2 n02.symm n12.symm
    have := hsum i3 n03.symm n13.symm
    linarith
  have hc1 := h.card_ge hr3 hs i1
  have hf : ((#(f i2 y) : ℝ) + #(f i3 y)) * #S ≤ 4 * r * δ * (#S : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ #(f i2 y) + #(f i3 y) := by positivity
    have h1 := (mul_le_mul_of_nonneg_left hc1 h0).trans hfy
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * r by positivity)
    calc _ = 2 * (r : ℝ) * (((#(f i2 y) : ℝ) + #(f i3 y)) * (1 / (2 * r) * #S)) := by field_simp
      _ ≤ _ := h2
      _ = _ := by ring
  set B := f i2 y ×ˢ X i3 ∪ X i2 ×ˢ f i3 y
  have hcS : ∀ i, (#(X i) : ℝ) ≤ #S := fun i => Nat.cast_le.2 (card_le_card (filter_subset _ _))
  have hB : (#B : ℝ) ≤ 4 * r * δ * (#S : ℝ) ^ 2 := by
    refine le_trans ?_ hf
    have h1 : (#B : ℝ) ≤ #(f i2 y) * #(X i3) + #(X i2) * #(f i3 y) := by
      have := card_union_le (f i2 y ×ˢ X i3) (X i2 ×ˢ f i3 y)
      rw [card_product, card_product] at this
      exact_mod_cast this
    have h2 := mul_le_mul_of_nonneg_left (hcS i3) (Nat.cast_nonneg (α := ℝ) #(f i2 y))
    have h3 := mul_le_mul_of_nonneg_right (hcS i2) (Nat.cast_nonneg (α := ℝ) #(f i3 y))
    linarith
  -- a pair completing `x`, `y` and both
  have hbx := h.bad_pairs n02 n03 n23 hx
  have hby := h.bad_pairs n12 n13 n23 hy
  have hlt : (4 * r * δ + 2 * δ) * (#S : ℝ) ^ 2 < #(X i2) * #(X i3) := by
    have h1 := mul_le_mul (h.card_ge hr3 hs i2) (h.card_ge hr3 hs i3) (by positivity)
      (by positivity)
    refine lt_of_lt_of_le ?_ h1
    have h3 : 4 * r * δ + 2 * δ < 1 / (2 * (r : ℝ)) * (1 / (2 * r)) := by
      rw [div_mul_div_comm, lt_div_iff₀ (by positivity)]
      obtain ⟨d0, d1⟩ := hs
      have e1 : (r : ℝ) ^ 3 * 4 ≤ (r : ℝ) ^ 3 * r := by gcongr
      have e2 : (r : ℝ) ^ 2 * 16 ≤ (r : ℝ) ^ 2 * (r * r) := by gcongr; nlinarith
      have e3 : (4 * r * δ + 2 * δ) * (2 * r * (2 * r)) =
        δ * (4 * ((r : ℝ) ^ 3 * 4) + (r : ℝ) ^ 2 * 16 / 2) := by ring
      have e4 : δ * (4 * ((r : ℝ) ^ 3 * 4) + (r : ℝ) ^ 2 * 16 / 2) ≤ δ * (5 * (r : ℝ) ^ 4) := by
        gcongr; nlinarith
      linarith
    calc _ < 1 / (2 * (r : ℝ)) * (1 / (2 * r)) * (#S : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  obtain ⟨z, hz, v, hv, c1, c2, c3, c4⟩ : ∃ z ∈ X i2, ∃ v ∈ X i3,
      τ.R (wgt o x) (wgt o y) (wgt o z) ∧ τ.R (wgt o x) (wgt o y) (wgt o v) ∧
      τ.R (wgt o x) (wgt o z) (wgt o v) ∧ τ.R (wgt o y) (wgt o z) (wgt o v) := by
    by_contra hno
    push Not at hno
    have hsub : X i2 ×ˢ X i3 ⊆ B ∪
        ({t ∈ X i2 ×ˢ X i3 | ¬ τ.R (wgt o x) (wgt o t.1) (wgt o t.2)} ∪
        {t ∈ X i2 ×ˢ X i3 | ¬ τ.R (wgt o y) (wgt o t.1) (wgt o t.2)}) := by
      rintro ⟨z, v⟩ ht
      obtain ⟨hz, hv⟩ := mem_product.1 ht
      simp only [B, f, mem_union, mem_filter, mem_product, hz, hv, true_and, and_true]
      have := hno z hz v hv
      tauto
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    have h2 : ((#(X i2 ×ˢ X i3) : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 h1
    rw [card_product] at h2
    push_cast at h2
    linarith
  refine four_sorted hα ![wgt o x, wgt o y, wgt o z, wgt o v] ?_
  have hsym : ∀ {a b c : ℝ}, τ.R a b c → τ.R a b c ∧ τ.R b c a ∧ τ.R c a b ∧ τ.R b a c ∧
      τ.R a c b ∧ τ.R c b a := fun h =>
    ⟨h, h.rot, h.rot.rot, h.swap, h.swap.rot, h.swap.rot.rot⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsym c1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsym c2
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hsym c3
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsym c4
  intro i j k hij hik hjk
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals fin_cases k <;> first | exact absurd rfl hik | exact absurd rfl hjk | assumption

end Planar

end ErdosPurdyTriangleShapes
