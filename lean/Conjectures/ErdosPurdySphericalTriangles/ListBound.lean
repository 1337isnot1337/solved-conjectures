import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Singular pairs and lines of rank one

The linear algebra of Section 3. Matrices with one common determinant whose differences are all
singular lie on an affine line with a direction of rank one. If each such line contains few entries
of a list, then many pairs of entries have full rank, which is estimate (6).
-/

namespace ErdosPurdySphericalTriangles

open Finset

/-- The matrices of real order two. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- The linear algebra of the kernel criterion. The kernel equations of the four-output map have a
nonzero solution exactly when the relative matrices at the two inputs have a singular difference. The matrices `A, B` are those of `a, b` at
`y`, and `A', B'` are those at `v`. -/
theorem kernel_iff {A B A' B' : Mat2} (hB : B.det ≠ 0) (hB' : B'.det ≠ 0) :
    (∃ a b y v : Fin 2 → ℝ, (a, b, y, v) ≠ 0 ∧ y = -A.mulVec a ∧ y = -B.mulVec b ∧
      v = -A'.mulVec a ∧ v = -B'.mulVec b) ↔ (B⁻¹ * A - B'⁻¹ * A').det = 0 := by
  have uB : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have uB' : IsUnit B'.det := isUnit_iff_ne_zero.mpr hB'
  have inv : ∀ (M N : Mat2), IsUnit M.det → ∀ a b : Fin 2 → ℝ, N.mulVec a = M.mulVec b →
      b = (M⁻¹ * N).mulVec a := by
    intro M N hM a b h
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM,
      Matrix.one_mulVec]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨a, b, y, v, hne, h1, h2, h3, h4⟩
    have e1 := inv B A uB a b (neg_injective (h1.symm.trans h2))
    have e2 := inv B' A' uB' a b (neg_injective (h3.symm.trans h4))
    refine ⟨a, ?_, by rw [Matrix.sub_mulVec, ← e1, ← e2, sub_self]⟩
    rintro rfl
    apply hne
    rw [Matrix.mulVec_zero] at e1 h1 h3
    simp [e1, h1, h3]
  · rintro ⟨a, ha, h⟩
    rw [Matrix.sub_mulVec, sub_eq_zero] at h
    refine ⟨a, (B⁻¹ * A).mulVec a, -A.mulVec a, -A'.mulVec a, ?_, rfl, ?_, rfl, ?_⟩
    · intro h0; exact ha (congrArg Prod.fst h0)
    · rw [Matrix.mulVec_mulVec, ← mul_assoc, Matrix.mul_nonsing_inv _ uB, one_mul]
    · rw [h, Matrix.mulVec_mulVec, ← mul_assoc, Matrix.mul_nonsing_inv _ uB', one_mul]

/-- Two singular matrices of trace zero with a singular difference are parallel. -/
theorem parallel_of_singular {D E : Mat2} (hD : D.det = 0) (hE : E.det = 0) (tD : D.trace = 0)
    (tE : E.trace = 0) (h : (D - E).det = 0) (hE0 : E ≠ 0) : ∃ t : ℝ, D = t • E := by
  rw [Matrix.det_fin_two] at hD hE h
  rw [Matrix.trace_fin_two] at tD tE
  simp only [Matrix.sub_apply] at h
  have d1 : D 1 1 = -D 0 0 := by linarith
  have e1 : E 1 1 = -E 0 0 := by linarith
  rw [d1] at hD h; rw [e1] at hE h
  have p1 : D 0 0 * E 0 1 - E 0 0 * D 0 1 = 0 := by
    apply pow_eq_zero_iff (two_ne_zero) |>.mp
    linear_combination (-(E 0 1) ^ 2) * hD + (-(D 0 1) ^ 2) * hE
      + (D 0 1 * E 0 1) * (hD + hE - h)
  have p2 : D 0 0 * E 1 0 - E 0 0 * D 1 0 = 0 := by
    apply pow_eq_zero_iff (two_ne_zero) |>.mp
    linear_combination (-(E 1 0) ^ 2) * hD + (-(D 1 0) ^ 2) * hE
      + (D 1 0 * E 1 0) * (hD + hE - h)
  have p3 : D 0 1 * E 1 0 - E 0 1 * D 1 0 = 0 := by
    apply pow_eq_zero_iff (two_ne_zero) |>.mp
    have s : D 0 1 * E 1 0 + E 0 1 * D 1 0 = -2 * (D 0 0 * E 0 0) := by linarith
    have q1 : D 0 1 * D 1 0 = -(D 0 0) ^ 2 := by linarith
    have q2 : E 0 1 * E 1 0 = -(E 0 0) ^ 2 := by linarith
    have : (D 0 1 * E 1 0 - E 0 1 * D 1 0) ^ 2 = (D 0 1 * E 1 0 + E 0 1 * D 1 0) ^ 2
      - 4 * (D 0 1 * D 1 0) * (E 0 1 * E 1 0) := by ring
    rw [this, s, q1, q2]; ring
  by_cases h00 : E 0 1 = 0
  · by_cases h10 : E 1 0 = 0
    · exfalso
      have : E 0 0 = 0 := by rw [h00] at hE; nlinarith [sq_nonneg (E 0 0)]
      apply hE0
      ext i j
      fin_cases i <;> fin_cases j <;> simp [this, h00, h10, e1]
    · refine ⟨D 1 0 / E 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [d1, e1] <;> field_simp <;> linarith
  · refine ⟨D 0 1 / E 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d1, e1] <;> field_simp <;> linarith

/-- A family of matrices with a common nonzero determinant and singular differences lies on an
affine line whose direction has rank one. All matrices may coincide. -/
theorem rank_one_line {ι : Type*} (L : ι → Mat2) (S : Set ι) {δ : ℝ} (hδ : δ ≠ 0)
    (hdet : ∀ i ∈ S, (L i).det = δ) (h : ∀ i ∈ S, ∀ j ∈ S, (L i - L j).det = 0) :
    ∃ A N : Mat2, N ≠ 0 ∧ N.det = 0 ∧ ∀ i ∈ S, ∃ t : ℝ, L i = A + t • N := by
  have hE : ∃ N : Mat2, N ≠ 0 ∧ N.det = 0 :=
    ⟨!![1, 0; 0, 0], fun h => by simpa using congrFun (congrFun h 0) 0, by simp⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨i0, h0⟩
  · obtain ⟨N, h1, h2⟩ := hE; exact ⟨0, N, h1, h2, by simp⟩
  by_cases hall : ∀ i ∈ S, L i = L i0
  · obtain ⟨N, h1, h2⟩ := hE
    exact ⟨L i0, N, h1, h2, fun i hi => ⟨0, by rw [hall i hi]; simp⟩⟩
  push Not at hall
  obtain ⟨i1, h1, hne⟩ := hall
  set A := L i0 with hA
  have uA : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hdet i0 h0]; exact hδ)
  let D : ι → Mat2 := fun i => A⁻¹ * (L i - A)
  have hAD : ∀ i, A * D i = L i - A := fun i => by
    simp only [D]; rw [← mul_assoc, Matrix.mul_nonsing_inv _ uA, one_mul]
  have sing : ∀ i ∈ S, (D i).det = 0 := fun i hi => by
    simp only [D]; rw [Matrix.det_mul, h i hi i0 h0, mul_zero]
  have tr : ∀ i ∈ S, (D i).trace = 0 := by
    intro i hi
    have e : (1 + D i).det = 1 := by
      have : A * (1 + D i) = L i := by rw [mul_add, mul_one, hAD]; abel
      have h2 := congrArg Matrix.det this
      rw [Matrix.det_mul, hdet i0 h0, hdet i hi] at h2
      exact mul_left_cancel₀ hδ (by rw [h2, mul_one])
    have s := sing i hi
    rw [Matrix.det_fin_two] at e s
    rw [Matrix.trace_fin_two]
    simp at e
    linarith
  have hD1 : D i1 ≠ 0 := by
    intro h0'
    have := hAD i1
    rw [h0', mul_zero] at this
    exact hne (sub_eq_zero.mp this.symm)
  refine ⟨A, L i1 - A, sub_ne_zero.mpr hne, h i1 h1 i0 h0, fun i hi => ?_⟩
  have hdd : (D i - D i1).det = 0 := by
    have : D i - D i1 = A⁻¹ * (L i - L i1) := by simp only [D]; rw [← mul_sub]; congr 1; abel
    rw [this, Matrix.det_mul, h i hi i1 h1, mul_zero]
  obtain ⟨t, ht⟩ := parallel_of_singular (sing i hi) (sing i1 h1) (tr i hi) (tr i1 h1) hdd hD1
  refine ⟨t, ?_⟩
  have := hAD i
  rw [ht, Matrix.mul_smul, hAD] at this
  rw [this]; abel

open Classical in
/-- Estimate (6). Suppose every affine line with a direction of rank one contains at most `s` of
the matrices. Then `k² ≤ s (k + g)`, where `k` is the number of matrices and `g` the number of
ordered pairs with a nonsingular difference. Any pairwise singular family has at most `s`
members. -/
theorem list_bound {ι : Type*} (L : ι → Mat2) (S : Finset ι) {δ : ℝ} (hδ : δ ≠ 0)
    (hdet : ∀ i ∈ S, (L i).det = δ) (s : ℕ)
    (hline : ∀ A N : Mat2, N ≠ 0 → N.det = 0 →
      (S.filter fun i => ∃ t : ℝ, L i = A + t • N).card ≤ s) :
    (∀ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, (L i - L j).det = 0) → T.card ≤ s) ∧
      S.card ^ 2 ≤ s * (S.card + ((S ×ˢ S).filter fun p => (L p.1 - L p.2).det ≠ 0).card) := by
  have h1 : ∀ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, (L i - L j).det = 0) → T.card ≤ s := by
    intro T hT h
    obtain ⟨A, N, n1, n2, h2⟩ := rank_one_line L (T : Set ι) hδ (fun i hi => hdet i (hT hi)) h
    exact (card_le_card fun i hi => mem_filter.mpr ⟨hT hi, h2 i hi⟩).trans (hline A N n1 n2)
  refine ⟨h1, ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hs : 1 ≤ s := by
    obtain ⟨i, hi⟩ := hne
    have := h1 {i} (by simpa using hi) (by simp)
    simpa using this
  let G : SimpleGraph S :=
    { Adj := fun i j => i ≠ j ∧ (L i - L j).det = 0
      symm := ⟨fun i j h => ⟨h.1.symm, by
        rw [← neg_sub, Matrix.det_neg, h.2, mul_zero]⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have hfree : G.CliqueFree (s + 1) := by
    intro T hT
    have := h1 (T.image Subtype.val) (by
      intro i hi; obtain ⟨j, -, rfl⟩ := mem_image.mp hi; exact j.2) (by
      intro i hi j hj
      obtain ⟨i', hi', rfl⟩ := mem_image.mp hi
      obtain ⟨j', hj', rfl⟩ := mem_image.mp hj
      by_cases hij : i' = j'
      · subst hij; simp
      · exact (hT.1 hi' hj' hij).2)
    rw [card_image_of_injective _ Subtype.val_injective, hT.2] at this
    omega
  have ht := hfree.card_edgeFinset_le
  have ht2 := SimpleGraph.mul_turanNumber_le (n := Fintype.card S) (r := s)
  rw [Fintype.card_coe] at ht ht2
  have hdeg : 2 * G.edgeFinset.card =
      ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ (L p.1 - L p.2).det = 0).card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    have : ∀ i : S, G.degree i = (S.filter fun j => i.1 ≠ j ∧ (L i - L j).det = 0).card := by
      intro i
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      rw [← card_image_of_injective (G.neighborFinset i) Subtype.val_injective]
      congr 1
      ext j
      simp only [mem_image, SimpleGraph.mem_neighborFinset, mem_filter, G]
      constructor
      · rintro ⟨j, h, rfl⟩; exact ⟨j.2, fun h' => h.1 (Subtype.ext h'), h.2⟩
      · rintro ⟨hj, h1, h2⟩; exact ⟨⟨j, hj⟩, ⟨fun h' => h1 (congrArg Subtype.val h'), h2⟩, rfl⟩
    rw [sum_congr rfl fun i _ => this i, sum_coe_sort S fun i =>
      (S.filter fun j => i ≠ j ∧ (L i - L j).det = 0).card]
    simp only [card_filter, sum_product]
  have hsplit : S.card ^ 2 ≤
      S.card + 2 * G.edgeFinset.card +
        ((S ×ˢ S).filter fun p => (L p.1 - L p.2).det ≠ 0).card := by
    have hcov : S ×ˢ S ⊆ S.diag ∪
        ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ (L p.1 - L p.2).det = 0) ∪
        ((S ×ˢ S).filter fun p => (L p.1 - L p.2).det ≠ 0) := by
      rintro ⟨i, j⟩ h
      obtain ⟨hi, hj⟩ := mem_product.mp h
      simp only [mem_union, mem_diag, mem_filter, mem_product]
      tauto
    have := (card_le_card hcov).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_product, diag_card, ← hdeg] at this
    rw [pow_two]; exact this
  set k := S.card
  set e := G.edgeFinset.card
  set g := ((S ×ˢ S).filter fun p => (L p.1 - L p.2).det ≠ 0).card
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  have h3 : 2 * (r + 1) * e ≤ r * k ^ 2 := by
    refine le_trans (Nat.mul_le_mul_left _ ht) ?_
    simpa using ht2
  nlinarith

end ErdosPurdySphericalTriangles
