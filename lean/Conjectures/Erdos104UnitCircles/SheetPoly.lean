import Conjectures.Erdos104UnitCircles.Derive

/-!
# The polynomial whose roots are the sites over a center
-/

open Polynomial

namespace Erdos104UnitCircles

lemma coeff_coeff_swap {R : Type*} [CommRing R] (f : R[X][X]) (i j : ℕ) :
    ((Bivariate.swap f).coeff i).coeff j = (f.coeff j).coeff i := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

section defs

variable {𝕜 R S : Type*} [Field 𝕜] [CommRing R] [Algebra 𝕜 R] [CommRing S] [Algebra 𝕜 S]

/-- Its roots are the first coordinates of the sites of the curve at unit distance from `(z, w)`. -/
noncomputable def sheetPoly (f : 𝕜[X][X]) (z w : R) : R[X] :=
  ∑ j ∈ Finset.range (f.natDegree + 1), (f.coeff j).map (algebraMap 𝕜 R)
    * (C w * (C z - X) - 1) ^ j * (C z - X) ^ (f.natDegree - j)

lemma sheetPoly_map (g : R →ₐ[𝕜] S) (f : 𝕜[X][X]) (z w : R) :
    (sheetPoly f z w).map (g : R →+* S) = sheetPoly f (g z) (g w) := by
  simp only [sheetPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, Polynomial.map_map,
    AlgHom.comp_algebraMap]
  rfl

lemma eval_sheetPoly (f : 𝕜[X][X]) {z w a b : R} (h : (z - a) * (w - b) = 1) :
    (sheetPoly f z w).eval a = (z - a) ^ f.natDegree * ev (algebraMap 𝕜 R) a b f := by
  have h1 : w * (z - a) - 1 = b * (z - a) := by linear_combination h
  rw [sheetPoly, eval_finsetSum, ev, eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_one, h1, eval_map, mul_pow,
    coe_eval₂RingHom]
  rw [← pow_mul_pow_sub (z - a) hj']
  ring

lemma eval_sheetPoly_center (f : 𝕜[X][X]) (z w : R) :
    (sheetPoly f z w).eval z = (-1) ^ f.natDegree * eval₂ (algebraMap 𝕜 R) z f.leadingCoeff := by
  rw [sheetPoly, eval_finsetSum, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [eval_map, mul_comm]
  · intro j hj
    have : f.natDegree - j ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj)
    simp [this]

lemma sheetPoly_degree (f : 𝕜[X][X]) (z w : R) :
    (sheetPoly f z w).natDegree ≤ (Bivariate.swap f).natDegree + f.natDegree ∧
      (sheetPoly f z w).coeff ((Bivariate.swap f).natDegree + f.natDegree)
        = (-1) ^ f.natDegree * eval₂ (algebraMap 𝕜 R) w (Bivariate.swap f).leadingCoeff := by
  set n := (Bivariate.swap f).natDegree with hn
  have hc : ∀ i j, (f.coeff j).coeff i = ((Bivariate.swap f).coeff i).coeff j := by
    intro i j; rw [coeff_coeff_swap]
  have h1 : ∀ j, ((f.coeff j).map (algebraMap 𝕜 R)).natDegree ≤ n := by
    intro j
    refine natDegree_map_le.trans (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_)
    rw [hc, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]
  have e2 : C w * (C z - X) - 1 = C (-w) * X + C (w * z - 1) := by
    simp only [map_neg, map_sub, map_mul, map_one]; ring
  have e3 : C z - X = C (-1) * X + C z := by simp only [map_neg, map_one]; ring
  have h2 : (C w * (C z - X) - 1).natDegree ≤ 1 := by rw [e2]; exact natDegree_linear_le
  have h3 : (C z - X : R[X]).natDegree ≤ 1 := by rw [e3]; exact natDegree_linear_le
  have h4 : ∀ j ∈ Finset.range (f.natDegree + 1),
      ((C w * (C z - X) - 1) ^ j * (C z - X) ^ (f.natDegree - j)).natDegree ≤ f.natDegree ∧
      ((C w * (C z - X) - 1) ^ j * (C z - X) ^ (f.natDegree - j)).coeff f.natDegree
        = (-w) ^ j * (-1) ^ (f.natDegree - j) := by
    intro j hj
    have hj' : j ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have k1 : ((C w * (C z - X) - 1) ^ j).natDegree ≤ j := by
      simpa using natDegree_pow_le_of_le j h2
    have k2 : ((C z - X : R[X]) ^ (f.natDegree - j)).natDegree ≤ f.natDegree - j := by
      simpa using natDegree_pow_le_of_le (f.natDegree - j) h3
    have k3 : j + (f.natDegree - j) = f.natDegree := by omega
    refine ⟨(natDegree_mul_le_of_le k1 k2).trans k3.le, ?_⟩
    have k4 := coeff_mul_add_eq_of_natDegree_le k1 k2
    rw [k3] at k4
    have k5 := coeff_pow_of_natDegree_le (m := j) h2
    have k6 := coeff_pow_of_natDegree_le (m := f.natDegree - j) h3
    rw [mul_one] at k5 k6
    rw [k4, k5, k6]
    congr 2
    · rw [e2, coeff_add, coeff_C_mul, coeff_X_one, coeff_C_succ, mul_one, add_zero]
    · rw [e3]; simp
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    rw [mul_assoc]
    exact natDegree_mul_le_of_le (h1 j) (h4 j hj).1
  · rw [sheetPoly, finsetSum_coeff]
    have h5 : ((Bivariate.swap f).leadingCoeff).natDegree < f.natDegree + 1 := by
      refine Nat.lt_succ_iff.mpr (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_)
      rw [leadingCoeff, ← hc, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]
    rw [eval₂_eq_sum_range' _ h5, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_assoc, coeff_mul_add_eq_of_natDegree_le (h1 j) (h4 j hj).1, (h4 j hj).2, coeff_map, hc,
      leadingCoeff, ← hn]
    have : ((-1 : R)) ^ f.natDegree = (-1) ^ j * (-1) ^ (f.natDegree - j) := by
      rw [← pow_add]; congr 1; omega
    rw [this, neg_pow w]; ring

end defs

variable {𝕜 K : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [Field K] [Algebra 𝕜 K]

omit [IsAlgClosed 𝕜] in
/-- Roots of the polynomial are sites at unit distance from the center. -/
lemma IsCurve.site_of_root {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {z w a : K}
    (hz : z ∉ acl 𝕜 (∅ : Set K)) (h : (sheetPoly f z w).eval a = 0) :
    z - a ≠ 0 ∧ (z - a) * (w - (w - (z - a)⁻¹)) = 1 ∧
      ev (algebraMap 𝕜 K) a (w - (z - a)⁻¹) f = 0 := by
  have h0 : z - a ≠ 0 := by
    intro h0
    rw [← sub_eq_zero.mp h0, eval_sheetPoly_center] at h
    rcases mul_eq_zero.mp h with h | h
    · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) h
    · exact leadingCoeff_ne_zero.mpr hf.irr.ne_zero (transc_pt hz _ h)
  have h1 : (z - a) * (w - (w - (z - a)⁻¹)) = 1 := by
    rw [sub_sub_cancel, mul_inv_cancel₀ h0]
  refine ⟨h0, h1, ?_⟩
  rw [eval_sheetPoly f h1] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ h0)

omit [IsAlgClosed 𝕜] in
lemma IsCurve.sheetPoly_natDegree {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {z w : K}
    (hw : w ∉ acl 𝕜 (∅ : Set K)) :
    (sheetPoly f z w).natDegree = 2 * e ∧ sheetPoly f z w ≠ 0 := by
  obtain ⟨h1, h2⟩ := sheetPoly_degree f z w
  have h3 : (sheetPoly f z w).coeff ((Bivariate.swap f).natDegree + f.natDegree) ≠ 0 := by
    rw [h2]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) fun h0 => ?_
    exact leadingCoeff_ne_zero.mpr hf.swap.irr.ne_zero (transc_pt hw _ h0)
  refine ⟨?_, fun h0 => h3 (by rw [h0, coeff_zero])⟩
  rw [natDegree_eq_of_le_of_coeff_ne_zero h1 h3, hf.degA, hf.degB]; omega

end Erdos104UnitCircles
