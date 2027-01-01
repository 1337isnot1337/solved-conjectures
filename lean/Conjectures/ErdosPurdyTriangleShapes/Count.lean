import Conjectures.ErdosPurdyTriangleShapes.Radii
import Mathlib.Geometry.Euclidean.Basic

/-!
# Counting triangles by the planes of their vertices

`Target.ordCnt_planes` splits the ordered triangles of a planar configuration into transversal
triples, triples with two points in one plane, and triples inside one plane.  The remaining lemmas
bound the number of ways to complete a pair.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ordered qualifying triples with prescribed vertex sets. -/
noncomputable def tri (Q : E → E → E → Prop) (X Y Z : Finset E) : ℕ :=
  #{t ∈ X ×ˢ Y ×ˢ Z | Q t.1 t.2.1 t.2.2}

lemma tri_eq_sum (Q : E → E → E → Prop) (X Y Z : Finset E) :
    tri Q X Y Z = ∑ x ∈ X, ∑ y ∈ Y, #{z ∈ Z | Q x y z} := by
  unfold tri
  rw [card_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_product]
  exact sum_congr rfl fun y _ => (card_filter _ _).symm

lemma tri_le (Q : E → E → E → Prop) (X Y Z : Finset E) : tri Q X Y Z ≤ #X * (#Y * #Z) := by
  unfold tri
  rw [← card_product, ← card_product]
  exact card_filter_le _ _

lemma tri_rot {Q : E → E → E → Prop} (hQ : IsSym Q) (X Y Z : Finset E) :
    tri Q X Y Z = tri Q Y Z X := by
  unfold tri
  refine card_bij (fun t _ => (t.2.1, t.2.2, t.1)) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ h
    simp only [mem_filter, mem_product] at h ⊢
    exact ⟨⟨h.1.2.1, h.1.2.2, h.1.1⟩, hQ.rot h.2⟩
  · rintro ⟨x, y, z⟩ _ ⟨x', y', z'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    tauto
  · rintro ⟨y, z, x⟩ h
    simp only [mem_filter, mem_product] at h
    exact ⟨(x, y, z), by
      simp only [mem_filter, mem_product]
      exact ⟨⟨h.1.2.2, h.1.1, h.1.2.1⟩, hQ.rot (hQ.rot h.2)⟩, rfl⟩

lemma ordCnt_eq_tri (Q : E → E → E → Prop) (S : Finset E) : ordCnt Q S = tri Q S S S := rfl

/-- Split of the ordered count over a partition of the vertices. -/
lemma tri_split {r : ℕ} {Q : E → E → E → Prop} (hQ : IsSym Q) (X : Fin r → Finset E)
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j)) :
    tri Q (univ.biUnion X) (univ.biUnion X) (univ.biUnion X) =
      ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then tri Q (X i) (X j) (X k) else 0) +
      3 * ∑ i, ∑ j, (if i ≠ j then tri Q (X i) (X i) (X j) else 0) +
      ∑ i, tri Q (X i) (X i) (X i) := by
  have hd : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint X :=
    fun i _ j _ hij => hX i j hij
  have h1 : ∀ Y Z, tri Q (univ.biUnion X) Y Z = ∑ i, tri Q (X i) Y Z := fun Y Z => by
    simp only [tri_eq_sum]; rw [sum_biUnion hd]
  have h2 : ∀ Y Z, tri Q Y (univ.biUnion X) Z = ∑ i, tri Q Y (X i) Z := fun Y Z => by
    rw [tri_rot hQ, h1]; exact sum_congr rfl fun i _ => (tri_rot hQ _ _ _).symm
  have h3 : ∀ Y Z, tri Q Y Z (univ.biUnion X) = ∑ i, tri Q Y Z (X i) := fun Y Z => by
    rw [tri_rot hQ, h2]; exact sum_congr rfl fun i _ => (tri_rot hQ _ _ _).symm
  simp only [h1, h2, h3]
  have key : ∀ i j k, tri Q (X i) (X j) (X k) =
      (if i ≠ j ∧ i ≠ k ∧ j ≠ k then tri Q (X i) (X j) (X k) else 0) +
      (if i = j then (if i ≠ k then tri Q (X i) (X i) (X k) else 0) else 0) +
      (if j = k then (if j ≠ i then tri Q (X j) (X j) (X i) else 0) else 0) +
      (if k = i then (if k ≠ j then tri Q (X k) (X k) (X j) else 0) else 0) +
      (if i = j then (if i = k then tri Q (X i) (X i) (X i) else 0) else 0) := by
    intro i j k
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, Ne.symm hik]
    · by_cases hik : i = k
      · subst hik
        simp [hij, Ne.symm hij]
        rw [tri_rot hQ, tri_rot hQ]
      · by_cases hjk : j = k
        · subst hjk; simp [hij, Ne.symm hij]; rw [tri_rot hQ]
        · simp [hij, hik, hjk, Ne.symm hik]
  calc _ = ∑ i, ∑ j, ∑ k, ((if i ≠ j ∧ i ≠ k ∧ j ≠ k then tri Q (X i) (X j) (X k) else 0) +
      (if i = j then (if i ≠ k then tri Q (X i) (X i) (X k) else 0) else 0) +
      (if j = k then (if j ≠ i then tri Q (X j) (X j) (X i) else 0) else 0) +
      (if k = i then (if k ≠ j then tri Q (X k) (X k) (X j) else 0) else 0) +
      (if i = j then (if i = k then tri Q (X i) (X i) (X i) else 0) else 0)) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => key i j k
    _ = _ := by
      simp only [sum_add_distrib]
      have a1 : ∑ i, ∑ j, ∑ k, (if i = j then (if i ≠ k then tri Q (X i) (X i) (X k) else 0) else 0) =
          ∑ i, ∑ j, (if i ≠ j then tri Q (X i) (X i) (X j) else 0) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by simp
      have a2 : ∑ i, ∑ j, ∑ k, (if j = k then (if j ≠ i then tri Q (X j) (X j) (X i) else 0) else 0) =
          ∑ i, ∑ j, (if i ≠ j then tri Q (X i) (X i) (X j) else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp
      have a3 : ∑ i, ∑ j, ∑ k, (if k = i then (if k ≠ j then tri Q (X k) (X k) (X j) else 0) else 0) =
          ∑ i, ∑ j, (if i ≠ j then tri Q (X i) (X i) (X j) else 0) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp
      have a4 : ∑ i, ∑ j, ∑ k, (if i = j then (if i = k then tri Q (X i) (X i) (X i) else 0) else 0) =
          ∑ i, tri Q (X i) (X i) (X i) :=
        sum_congr rfl fun i _ => by simp
      rw [a1, a2, a3, a4]
      ring

/-! ### Completions -/

/-- In a plane, two distances to different centers leave at most two points. -/
lemma card_two_circles {P : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) {o x : E}
    (hx : x - o ∈ P) (hxo : x ≠ o) (X : Finset E) (hX : ∀ y ∈ X, y - o ∈ P) (ρ d : ℝ) :
    #{y ∈ X | dist y o = ρ ∧ dist y x = d} ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 hlt
  simp only [mem_filter] at ha hb hc
  have hmem : ∀ y, y - o ∈ P → y ∈ AffineSubspace.mk' o P := fun y hy =>
    (AffineSubspace.mem_mk').2 hy
  have : FiniteDimensional ℝ (AffineSubspace.mk' o P).direction := by
    rw [AffineSubspace.direction_mk']
    exact FiniteDimensional.of_finrank_pos (by omega)
  have h := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_mem_of_finrank_eq_two
    (s := AffineSubspace.mk' o P) (by rw [AffineSubspace.direction_mk', hP])
    (hmem o (by simp)) (hmem x hx) (hmem a (hX a ha.1)) (hmem b (hX b hb.1)) (hmem c (hX c hc.1))
    hxo.symm hab ha.2.1 hb.2.1 hc.2.1 ha.2.2 hb.2.2 hc.2.2
  rcases h with h | h
  · exact hac h.symm
  · exact hbc h.symm

namespace Target

variable (τ : Target)

lemma card_by_sides (X : Finset E) (x y : E) (f : ℝ × ℝ × ℝ → E → Prop) (c : ℕ)
    (h1 : ∀ z ∈ X, τ.Q x y z → ∃ q ∈ τ.sides, f q z) (h2 : ∀ q ∈ τ.sides, #{z ∈ X | f q z} ≤ c) :
    #{z ∈ X | τ.Q x y z} ≤ 6 * c := by
  have hsub : {z ∈ X | τ.Q x y z} ⊆ τ.sides.biUnion fun q => {z ∈ X | f q z} := by
    intro z hz
    obtain ⟨hz, hq⟩ := mem_filter.1 hz
    obtain ⟨q, hq, hf⟩ := h1 z hz hq
    exact mem_biUnion.2 ⟨q, hq, mem_filter.2 ⟨hz, hf⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ c h2).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ τ.card_sides

lemma Q.scale {x y z : E} {τ : Target} (h : τ.Q x y z) : x ≠ y ∧ ∃ q ∈ τ.sides,
    dist z y = dist x y / q.1 * q.2.1 ∧ dist z x = dist x y / q.1 * q.2.2 := by
  refine ⟨(τ.isSym.ne h), ?_⟩
  obtain ⟨q, hq, t, ht, e1, e2, e3⟩ := h
  have h1 := (τ.sides_pos hq).1
  refine ⟨q, hq, ?_, ?_⟩
  · rw [e1, mul_div_cancel_right₀ _ h1.ne', dist_comm, e2]
  · rw [e1, mul_div_cancel_right₀ _ h1.ne', e3]

/-- Two points of a plane have at most `12` completions in the plane. -/
lemma card_complete {P : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) {o x y : E}
    (hx : x - o ∈ P) (hy : y - o ∈ P) (X : Finset E) (hX : ∀ z ∈ X, z - o ∈ P) :
    #{z ∈ X | τ.Q x y z} ≤ 12 := by
  by_cases hxy : x = y
  · rw [filter_eq_empty_iff.2 (fun z _ h => h.scale.1 hxy)]; simp
  refine τ.card_by_sides X x y (fun q z => dist z y = dist x y / q.1 * q.2.1 ∧
    dist z x = dist x y / q.1 * q.2.2) 2 (fun z _ h => h.scale.2) fun q _ => ?_
  have hsub : ∀ z, z - o ∈ P → z - y ∈ P := fun z hz => by
    have : z - y = (z - o) - (y - o) := by abel
    rw [this]; exact sub_mem hz hy
  convert card_two_circles hP (hsub x hx) hxy X (fun z hz => hsub z (hX z hz))
    (dist x y / q.1 * q.2.1) (dist x y / q.1 * q.2.2)

/-- Two points of different planes have at most `12` completions in the plane of the first. -/
lemma card_complete_mixed {P P' : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) (hPP : P ⟂ P')
    {o x y : E} (hx : x - o ∈ P) (hxo : x ≠ o) (hy : y - o ∈ P') (X : Finset E)
    (hX : ∀ z ∈ X, z - o ∈ P) : #{z ∈ X | τ.Q x y z} ≤ 12 := by
  refine τ.card_by_sides X x y (fun q z => dist z o = √((dist x y / q.1 * q.2.1) ^ 2 - ‖y - o‖ ^ 2) ∧
    dist z x = dist x y / q.1 * q.2.2) 2 (fun z hz h => ?_) fun q _ => ?_
  swap
  · convert card_two_circles hP hx hxo X hX
      (√((dist x y / q.1 * q.2.1) ^ 2 - ‖y - o‖ ^ 2)) (dist x y / q.1 * q.2.2)
  obtain ⟨-, q, hq, e1, e2⟩ := h.scale
  refine ⟨q, hq, ?_, e2⟩
  rw [← e1, dist_sq_ortho (Submodule.isOrtho_iff_inner_eq.1 hPP _ (hX z hz) _ hy),
    add_sub_cancel_right, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

/-- On one circle two points that are not antipodal have at most `6` completions. -/
lemma card_complete_circle {P : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) {o x y : E}
    (hx : x - o ∈ P) (hy : y - o ∈ P) (hxo : x ≠ o) (hyx : y - o ≠ -(x - o))
    (hw : ‖x - o‖ = ‖y - o‖) (X : Finset E) (hX : ∀ z ∈ X, z - o ∈ P ∧ ‖z - o‖ = ‖x - o‖) :
    #{z ∈ X | τ.Q x y z} ≤ 6 := by
  by_cases hxy : x = y
  · rw [filter_eq_empty_iff.2 (fun z _ h => h.scale.1 hxy)]; simp
  refine τ.card_by_sides X x y (fun q z => dist z y = dist x y / q.1 * q.2.1 ∧
    dist z x = dist x y / q.1 * q.2.2) 1 (fun z _ h => h.scale.2) fun q _ => ?_
  rw [card_le_one]
  intro a ha b hb
  by_contra hab
  simp only [mem_filter] at ha hb
  have hda : ∀ z ∈ X, dist z o = ‖x - o‖ := fun z hz => by rw [dist_eq_norm]; exact (hX z hz).2
  -- `o`, `x`, `y` are equidistant from `a` and `b`
  have hmem : ∀ y, y - o ∈ P → y ∈ AffineSubspace.mk' o P := fun y hy =>
    (AffineSubspace.mem_mk').2 hy
  have : FiniteDimensional ℝ (AffineSubspace.mk' o P).direction := by
    rw [AffineSubspace.direction_mk']
    exact FiniteDimensional.of_finrank_pos (by omega)
  have hP0 : FiniteDimensional ℝ P := FiniteDimensional.of_finrank_pos (by omega)
  have o1 : ⟪x - o, b - a⟫ = 0 := by
    have := EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq (c₁ := o) (c₂ := x) (p₁ := a)
      (p₂ := b) ((hda a ha.1).trans (hda b hb.1).symm) (ha.2.2.trans hb.2.2.symm)
    simpa using this
  have o2 : ⟪y - o, b - a⟫ = 0 := by
    have := EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq (c₁ := o) (c₂ := y) (p₁ := a)
      (p₂ := b) ((hda a ha.1).trans (hda b hb.1).symm) (ha.2.1.trans hb.2.1.symm)
    simpa using this
  have hbaP : b - a ∈ P := by
    have : b - a = (b - o) - (a - o) := by abel
    rw [this]; exact sub_mem (hX b hb.1).1 (hX a ha.1).1
  -- two independent vectors of `P` orthogonal to `b - a`
  have hli : ¬ LinearIndependent ℝ ![(⟨x - o, hx⟩ : P), ⟨y - o, hy⟩] := by
    intro hli
    have hsp := hli.span_eq_top_of_card_eq_finrank' (by simp [hP])
    have hmemb : (⟨b - a, hbaP⟩ : P) ∈ Submodule.span ℝ (Set.range ![(⟨x - o, hx⟩ : P), ⟨y - o, hy⟩]) := by
      rw [hsp]; trivial
    have hz : ⟪(⟨b - a, hbaP⟩ : P), (⟨b - a, hbaP⟩ : P)⟫ = 0 := by
      refine Submodule.span_induction (p := fun v _ => ⟪v, (⟨b - a, hbaP⟩ : P)⟫ = 0) ?_ ?_ ?_ ?_ hmemb
      · rintro v ⟨i, rfl⟩
        fin_cases i
        · exact o1
        · exact o2
      · simp
      · intro u v _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
      · intro c v _ h1; rw [inner_smul_left, h1, mul_zero]
    have := congrArg Subtype.val (inner_self_eq_zero.1 hz)
    exact hab (sub_eq_zero.1 this).symm
  rw [LinearIndependent.pair_iff] at hli
  push Not at hli
  obtain ⟨s, t, h1, h2⟩ := hli
  have h1' : s • (x - o) + t • (y - o) = 0 := congrArg Subtype.val h1
  have hn : 0 < ‖x - o‖ := norm_pos_iff.2 (sub_ne_zero.2 hxo)
  have hst : |s| = |t| := by
    have h3 : s • (x - o) = -(t • (y - o)) := eq_neg_of_add_eq_zero_left h1'
    have h4 := congrArg norm h3
    rw [norm_neg, norm_smul, norm_smul, ← hw] at h4
    exact mul_right_cancel₀ hn.ne' h4
  have ht : t ≠ 0 := by
    rintro rfl
    rw [abs_zero, abs_eq_zero] at hst
    exact h2 hst rfl
  rcases abs_eq_abs.1 hst with h3 | h3
  · rw [h3, ← smul_add, smul_eq_zero] at h1'
    exact hyx (eq_neg_of_add_eq_zero_right (h1'.resolve_left ht))
  · rw [h3, neg_smul, ← sub_eq_neg_add, sub_eq_zero] at h1'
    exact hxy (sub_left_injective (smul_right_injective E ht h1')).symm

end Target

end ErdosPurdyTriangleShapes
