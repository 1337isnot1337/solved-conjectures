import Conjectures.NemethSeberryShuDeterminant
import Conjectures.NemethSeberryShuQuadratic
import Conjectures.NemethSeberryShuPermanentExpansion

/-! Scalar error estimates and the exact remaining permanent approximation. -/

open Finset MeasureTheory
open scoped ComplexConjugate Matrix

namespace NemethSeberryShu

noncomputable section

variable {p : ℕ} [NeZero p]

/-- The logarithm of the inverse square root of the actual Gram determinant. -/
def logDeterminantCorrection (S : Finset (ZMod p)) : ℝ :=
  -Real.log (1 - (centeredCirculant S)ᵀ * centeredCirculant S).det / 2

theorem normalizedLogPermanent_eq_matrix {S : Finset (ZMod p)} {k : ℕ}
    (hcard : S.card = k) :
    normalizedLogPermanent k S =
      Real.log (((p : ℝ) ^ p * (normalizedCirculant S).permanent) / (p.factorial : ℝ)) := by
  have hmap : ((binaryCirculant S).map (Nat.cast : ℕ → ℝ)).permanent =
      ((binaryCirculant S).permanent : ℝ) := by
    simp only [Matrix.permanent, Nat.cast_sum, Nat.cast_prod, Matrix.map_apply]
  rw [normalizedCirculant, Matrix.permanent_smul, ZMod.card, hmap, hcard, inv_pow,
    normalizedLogPermanent]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The exact Gamma-integral reduction for the actual normalized log permanent. -/
theorem normalizedLogPermanent_eq_gamma_integral {S : Finset (ZMod p)} {k : ℕ}
    (hcard : S.card = k) :
    normalizedLogPermanent k S = Real.log (
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ p *
        permanentExpansion (centeredCirculant S) ((p : ℝ) / t)) / (p.factorial : ℝ)) := by
  rw [normalizedLogPermanent_eq_matrix hcard]
  congr 1
  have hp : 0 < Fintype.card (ZMod p) := by rw [ZMod.card]; exact Nat.pos_of_ne_zero (NeZero.ne p)
  have h := normalized_permanent_eq_gamma_integral (centeredCirculant S) hp
  dsimp only at h
  simpa only [ZMod.card, centeredCirculant, sub_add_cancel] using h

theorem centeredFourier_neg (S : Finset (ZMod p)) (l : ZMod p) :
    centeredFourier S (-l) = conj (centeredFourier S l) := by
  by_cases hl : l = 0
  · simp [hl, centeredFourier]
  · simp only [centeredFourier, neg_eq_zero, hl, ite_false, map_mul, map_inv₀,
      Complex.conj_natCast]
    congr 1
    simp [supportFourier, neg_mul, standardCharacter_neg, map_sum]

theorem centeredFourier_parseval {S : Finset (ZMod p)} (hS : S.Nonempty) :
    (∑ l : ZMod p, ‖centeredFourier S l‖ ^ 2) = (p : ℝ) / S.card - 1 := by
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hS
  have hzero : supportFourier S 0 = (S.card : ℂ) := by
    simp [supportFourier, AddChar.map_zero_eq_one]
  have hsplit := sum_erase_add (s := (univ : Finset (ZMod p)))
    (fun l => ‖supportFourier S l‖ ^ 2) (mem_univ 0)
  rw [hzero, Complex.norm_natCast, supportFourier_parseval] at hsplit
  rw [← sum_erase_add (s := univ) _ (mem_univ (0 : ZMod p))]
  simp only [centeredFourier, ite_true, norm_zero, zero_pow two_ne_zero, add_zero]
  have he (l : ZMod p) (hl : l ∈ univ.erase (0 : ZMod p)) :
      ‖(if l = 0 then 0 else (S.card : ℂ)⁻¹ * supportFourier S l)‖ ^ 2 =
        ((S.card : ℝ)⁻¹)^2 * ‖supportFourier S l‖ ^ 2 := by
    rw [ite_eq_right (ne_of_mem_erase hl), norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  rw [sum_congr rfl he, ← mul_sum, show
    (∑ l ∈ univ.erase (0 : ZMod p), ‖supportFourier S l‖ ^ 2) =
      (p : ℝ) * S.card - (S.card : ℝ) ^ 2 by linarith]
  field_simp

private theorem logModeCorrection_abs_le {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1 / 4) :
    |logModeCorrection x| ≤ 2 * x ^ 2 := by
  have hlt : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 1
  simp only [sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, abs_of_nonneg hx] at h
  have h' : |logModeCorrection x| ≤ x ^ 2 / (1 - x) := by
    rw [logModeCorrection, show -Real.log (1 - x) - x = -(x + Real.log (1 - x)) by ring,
      abs_neg]
    exact h
  refine h'.trans ((div_le_iff₀ (by linarith)).2 ?_)
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]

private theorem logModeCorrection_lipschitz {x y : ℝ}
    (hx : x ∈ Set.Icc 0 (1 / 4)) (hy : y ∈ Set.Icc 0 (1 / 4)) :
    |logModeCorrection x - logModeCorrection y| ≤ |x - y| := by
  have ordered (u v : ℝ) (hu : u ∈ Set.Icc 0 (1 / 4)) (hv : v ∈ Set.Icc 0 (1 / 4))
      (h : u ≤ v) :
      0 ≤ logModeCorrection v - logModeCorrection u ∧
        logModeCorrection v - logModeCorrection u ≤ v - u := by
    have hu' : 0 < 1 - u := by linarith [hu.2]
    have hv' : 0 < 1 - v := by linarith [hv.2]
    have h₁ := Real.log_le_sub_one_of_pos (div_pos hv' hu')
    have h₂ := Real.log_le_sub_one_of_pos (div_pos hu' hv')
    rw [Real.log_div hv'.ne' hu'.ne'] at h₁
    rw [Real.log_div hu'.ne' hv'.ne'] at h₂
    have h₁' : (1 - v) / (1 - u) - 1 ≤ u - v := by
      rw [div_sub_one hu'.ne']
      apply (div_le_iff₀ hu').2
      nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr h)]
    have h₂' : (1 - u) / (1 - v) - 1 ≤ 2 * (v - u) := by
      rw [div_sub_one hv'.ne']
      apply (div_le_iff₀ hv').2
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 - 2 * v by linarith [hv.2])]
    unfold logModeCorrection
    constructor <;> linarith
  rcases le_total x y with h | h
  · obtain ⟨he, hd⟩ := ordered x y hx hy h
    rw [abs_sub_comm (logModeCorrection x), abs_sub_comm x, abs_of_nonneg he,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact hd
  · obtain ⟨he, hd⟩ := ordered y x hy hx h
    rwa [abs_of_nonneg he, abs_of_nonneg (sub_nonneg.mpr h)]

/-- All frequencies except the two conjugate peaks. The zero frequency is
included here and contributes zero for the centered matrix. -/
def bulkFrequencies (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  (univ.erase (1 : ZMod p)).erase (-1)

/-- The deterministic error in the logarithmic profile consists of the error in
the squared exceptional modulus and the sum of the fourth powers of the bulk. -/
theorem logDeterminantCorrection_profile {S : Finset (ZMod p)} (hS : S.Nonempty)
    (hdistinct : (1 : ZMod p) ≠ -1) {a : ℝ}
    (ha : (a / ((S.card : ℝ) / p)) ^ 2 ≤ 1 / 4)
    (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) :
    |logDeterminantCorrection S - permanentLogProfile ((S.card : ℝ) / p) a| ≤
      |‖centeredFourier S 1‖ ^ 2 - (a / ((S.card : ℝ) / p)) ^ 2| +
        ∑ l ∈ bulkFrequencies p, ‖centeredFourier S l‖ ^ 4 := by
  let x (l : ZMod p) := ‖centeredFourier S l‖ ^ 2
  let t := (a / ((S.card : ℝ) / p)) ^ 2
  have hx (l : ZMod p) : x l ∈ Set.Icc 0 (1 / 4) := by
    refine ⟨sq_nonneg _, ?_⟩
    dsimp [x]
    nlinarith [norm_nonneg (centeredFourier S l), hgap l]
  have hpos (l : ZMod p) : 0 < 1 - x l := by linarith [(hx l).2]
  have hsplit (f : ZMod p → ℝ) : ∑ l, f l =
      (∑ l ∈ bulkFrequencies p, f l) + f (-1) + f 1 := by
    have hmem : (-1 : ZMod p) ∈ univ.erase 1 :=
      mem_erase.mpr ⟨hdistinct.symm, mem_univ _⟩
    rw [bulkFrequencies, sum_erase_add (univ.erase 1) f hmem,
      sum_erase_add univ f (mem_univ _)]
  have hneg : x (-1) = x 1 := by simp [x, centeredFourier_neg]
  have hid : logDeterminantCorrection S - permanentLogProfile ((S.card : ℝ) / p) a =
      (logModeCorrection (x 1) - logModeCorrection t) +
        (∑ l ∈ bulkFrequencies p, logModeCorrection (x l)) / 2 := by
    unfold logDeterminantCorrection permanentLogProfile
    rw [centeredCirculant_det S hS]
    change -Real.log (∏ l, (1 - x l)) / 2 -
      ((((S.card : ℝ) / p)⁻¹ - 1) / 2 + logModeCorrection t) = _
    rw [Real.log_prod (fun l _ => (hpos l).ne')]
    have hpar : (∑ l, x l) = ((S.card : ℝ) / p)⁻¹ - 1 := by
      rw [inv_div]
      exact centeredFourier_parseval hS
    rw [← hpar]
    have hadd : ∑ l, logModeCorrection (x l) =
        -(∑ l, Real.log (1 - x l)) - ∑ l, x l := by
      simp [logModeCorrection, sum_sub_distrib, sum_neg_distrib]
    calc
      _ = (-(∑ l, Real.log (1 - x l)) - ∑ l, x l) / 2 - logModeCorrection t := by ring
      _ = _ := by
        rw [← hadd, hsplit (fun l => logModeCorrection (x l)), hneg]
        ring
  rw [hid]
  have hsum : |∑ l ∈ bulkFrequencies p, logModeCorrection (x l)| ≤
      2 * ∑ l ∈ bulkFrequencies p, ‖centeredFourier S l‖ ^ 4 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro l _
    have h := logModeCorrection_abs_le (hx l).1 (hx l).2
    simpa [x, ← pow_mul] using h
  have htri := abs_add_le (logModeCorrection (x 1) - logModeCorrection t)
    ((∑ l ∈ bulkFrequencies p, logModeCorrection (x l)) / 2)
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
  have hlip := logModeCorrection_lipschitz (hx 1) (show t ∈ Set.Icc 0 (1 / 4) from
    ⟨sq_nonneg _, ha⟩)
  change _ ≤ |x 1 - t| + _
  linarith

end

end NemethSeberryShu
