import Conjectures.GeodesicIntersectionEntropy.Model
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Topology.Connected.PathConnected

/-!
# Axes and lengths of hyperbolic elements

A hyperbolic element is conjugate to a diagonal matrix, whose axis is the imaginary half-line.
This identifies the translation length with `2 arcosh (|tr| / 2)` and shows that the axis is a
nonempty connected invariant line.
-/

open Set
open scoped MatrixGroups Pointwise UpperHalfPlane

namespace GeodesicIntersectionEntropy

/-- The diagonal matrix with entries `a` and `a⁻¹`. -/
noncomputable def diag (a : ℝ) (ha : a ≠ 0) : SL(2, ℝ) := ⟨!![a, 0; 0, a⁻¹], by simp [ha]⟩

theorem diag_smul_coe (a : ℝ) (ha : a ≠ 0) (z : ℍ) :
    ((diag a ha • z : ℍ) : ℂ) = (a ^ 2 : ℝ) * (z : ℂ) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp [diag]
  field_simp

theorem diag_smul_im (a : ℝ) (ha : a ≠ 0) (z : ℍ) : (diag a ha • z).im = a ^ 2 * z.im := by
  have := congrArg Complex.im (diag_smul_coe a ha z)
  rwa [Complex.im_ofReal_mul] at this

theorem diag_smul_re (a : ℝ) (ha : a ≠ 0) (z : ℍ) : (diag a ha • z).re = a ^ 2 * z.re := by
  have := congrArg Complex.re (diag_smul_coe a ha z)
  rwa [Complex.re_ofReal_mul] at this

/-- Displacement of a diagonal element. -/
theorem cosh_dist_diag (a : ℝ) (ha : a ≠ 0) (z : ℍ) :
    Real.cosh (dist z (diag a ha • z)) =
      (a ^ 2 + (a ^ 2)⁻¹) / 2 + (a ^ 2 - 1) ^ 2 / (2 * a ^ 2) * (z.re / z.im) ^ 2 := by
  have hz := z.im_pos
  have h2 : 0 < a ^ 2 := by positivity
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    diag_smul_im]
  simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    diag_smul_im, diag_smul_re]
  field_simp
  ring

theorem cosh_log_sq (a : ℝ) (ha : a ≠ 0) :
    Real.cosh |Real.log (a ^ 2)| = (a ^ 2 + (a ^ 2)⁻¹) / 2 := by
  rw [Real.cosh_abs, Real.cosh_log (by positivity)]

theorem dist_diag_ge (a : ℝ) (ha : a ≠ 0) (z : ℍ) :
    |Real.log (a ^ 2)| ≤ dist z (diag a ha • z) := by
  rw [← abs_of_nonneg (dist_nonneg (x := z) (y := diag a ha • z)), ← abs_abs (Real.log _),
    ← Real.cosh_le_cosh, cosh_dist_diag, cosh_log_sq a ha]
  have : 0 ≤ (a ^ 2 - 1) ^ 2 / (2 * a ^ 2) * (z.re / z.im) ^ 2 := by positivity
  linarith

theorem dist_diag_eq_iff (a : ℝ) (ha : a ≠ 0) (h1 : a ^ 2 ≠ 1) (z : ℍ) :
    dist z (diag a ha • z) = |Real.log (a ^ 2)| ↔ z.re = 0 := by
  rw [← abs_of_nonneg (dist_nonneg (x := z) (y := diag a ha • z)), ← abs_abs (Real.log _),
    le_antisymm_iff, ← Real.cosh_le_cosh, ← Real.cosh_le_cosh, ← le_antisymm_iff,
    cosh_dist_diag, cosh_log_sq a ha]
  have h3 : (a ^ 2 - 1) ^ 2 / (2 * a ^ 2) ≠ 0 := by
    have := sub_ne_zero.2 h1
    positivity
  have h4 := z.im_pos.ne'
  simp [h3, h4]

theorem trLength_diag (a : ℝ) (ha : a ≠ 0) : trLength (diag a ha) = |Real.log (a ^ 2)| := by
  refine le_antisymm ?_ (le_ciInf fun z => dist_diag_ge a ha z)
  by_cases h1 : a ^ 2 = 1
  · refine (trLength_le _ UpperHalfPlane.I).trans (le_of_eq ?_)
    rw [dist_eq_zero.2]
    · simp [h1]
    · ext; simp [diag_smul_coe, h1]
  · exact (trLength_le _ UpperHalfPlane.I).trans
      ((dist_diag_eq_iff a ha h1 UpperHalfPlane.I).2 (by simp)).le

/-- The axis of a diagonal hyperbolic element is the imaginary half-line. -/
theorem axis_diag (a : ℝ) (ha : a ≠ 0) (h1 : a ^ 2 ≠ 1) : axis (diag a ha) = {z | z.re = 0} := by
  ext z
  simp only [axis, mem_ofPred_eq, trLength_diag, dist_diag_eq_iff a ha h1]

/-- Every hyperbolic element is conjugate to a diagonal one. -/
theorem exists_conj_diag {g : SL(2, ℝ)} (hg : IsHyp g) :
    ∃ (h : SL(2, ℝ)) (a : ℝ) (ha : a ≠ 0), a ^ 2 ≠ 1 ∧ g = h * diag a ha * h⁻¹ := by
  obtain ⟨p, q, r, s, hp, hq, hr, hs⟩ : ∃ p q r s, g.val 0 0 = p ∧ g.val 0 1 = q ∧ g.val 1 0 = r ∧
      g.val 1 1 = s := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  have hm : g.val = !![p, q; r, s] := by rw [Matrix.eta_fin_two g.val, hp, hq, hr, hs]
  have hdet : p * s - q * r = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two, hp, hq, hr, hs] at this
  have htr : 4 < (p + s) ^ 2 := by
    unfold IsHyp at hg
    rw [Matrix.trace_fin_two, hp, hs] at hg
    rw [← sq_abs]; nlinarith
  suffices H : ∃ (h : SL(2, ℝ)) (a : ℝ) (ha : a ≠ 0), a ^ 2 ≠ 1 ∧ g * h = h * diag a ha by
    obtain ⟨h, a, ha, h1, h2⟩ := H
    exact ⟨h, a, ha, h1, by rw [← h2, mul_inv_cancel_right]⟩
  by_cases hr0 : r = 0
  · subst hr0
    have hps : p * s = 1 := by linarith
    have hp0 : p ≠ 0 := left_ne_zero_of_mul_eq_one hps
    have hs' : s = p⁻¹ := eq_inv_of_mul_eq_one_right hps
    have hne : s - p ≠ 0 := by
      intro h
      have : s = p := by linarith
      subst this; nlinarith
    refine ⟨⟨!![1, q / (s - p); 0, 1], by simp⟩, p, hp0, ?_, ?_⟩
    · intro h
      apply hne
      rw [sub_eq_zero]
      refine mul_left_cancel₀ hp0 ?_
      rw [hps, ← h, sq]
    · apply Subtype.ext
      change g.val * !![1, q / (s - p); 0, 1] = !![1, q / (s - p); 0, 1] * !![p, 0; 0, p⁻¹]
      rw [hm, Matrix.mul_fin_two, Matrix.mul_fin_two, ← hs']
      have : p * (q / (s - p)) + q = q / (s - p) * s := by field_simp; ring
      simp [this]
  · set D := √((p + s) ^ 2 - 4)
    have hD : D ^ 2 = (p + s) ^ 2 - 4 := Real.sq_sqrt (by linarith)
    have hDpos : 0 < D := Real.sqrt_pos.2 (by linarith)
    have hab : (p + s + D) / 2 * ((p + s - D) / 2) = 1 := by nlinarith
    have ha : (p + s + D) / 2 ≠ 0 := left_ne_zero_of_mul_eq_one hab
    have hb : ((p + s + D) / 2)⁻¹ = (p + s - D) / 2 := (eq_inv_of_mul_eq_one_right hab).symm
    have hrD : r * D ≠ 0 := mul_ne_zero hr0 hDpos.ne'
    refine ⟨⟨!![((p + s + D) / 2 - s) / (r * D), (p + s - D) / 2 - s; r / (r * D), r], ?_⟩,
      (p + s + D) / 2, ha, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]; field_simp; ring
    · intro h
      have h3 : (p + s + D) / 2 = (p + s - D) / 2 := by
        refine mul_left_cancel₀ ha ?_
        rw [hab, ← h, sq]
      linarith
    · have ha2 : ((p + s + D) / 2) ^ 2 = (p + s) * ((p + s + D) / 2) - 1 := by nlinarith
      have hb2 : ((p + s - D) / 2) ^ 2 = (p + s) * ((p + s - D) / 2) - 1 := by nlinarith
      apply Subtype.ext
      change g.val * !![((p + s + D) / 2 - s) / (r * D), (p + s - D) / 2 - s; r / (r * D), r] =
        !![((p + s + D) / 2 - s) / (r * D), (p + s - D) / 2 - s; r / (r * D), r] *
          !![(p + s + D) / 2, 0; 0, ((p + s + D) / 2)⁻¹]
      rw [hm, hb, Matrix.mul_fin_two, Matrix.mul_fin_two]
      generalize (p + s + D) / 2 = a at *
      generalize (p + s - D) / 2 = b at *
      have e1 : p * ((a - s) / (r * D)) + q * (r / (r * D)) =
          (a - s) / (r * D) * a + (b - s) * 0 := by
        rw [mul_div_assoc', mul_div_assoc', ← add_div, mul_zero, add_zero, div_mul_eq_mul_div]
        congr 1; linarith
      have e2 : p * (b - s) + q * r = (a - s) / (r * D) * 0 + (b - s) * b := by linarith
      have e3 : r * ((a - s) / (r * D)) + s * (r / (r * D)) = r / (r * D) * a + r * 0 := by ring
      have e4 : r * (b - s) + s * r = r / (r * D) * 0 + r * b := by ring
      rw [e1, e2, e3, e4]

theorem trace_conj (g h : SL(2, ℝ)) : (h * g * h⁻¹).val.trace = g.val.trace := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul]
  simp

/-- The usual trace formula for the length of a closed geodesic. -/
theorem trLength_eq {g : SL(2, ℝ)} (hg : IsHyp g) :
    trLength g = 2 * Real.arcosh (|g.val.trace| / 2) := by
  obtain ⟨h, a, ha, -, rfl⟩ := exists_conj_diag hg
  rw [trLength_conj, trace_conj, trLength_diag, Real.log_pow, Nat.cast_two, abs_mul, abs_two]
  congr 1
  have h0 : 0 < |a| := abs_pos.2 ha
  have : |(diag a ha).val.trace| / 2 = Real.cosh |Real.log a| := by
    rw [Real.cosh_abs, ← Real.log_abs, Real.cosh_log h0, Matrix.trace_fin_two]
    congr 1
    change |a + a⁻¹| = _
    rcases lt_or_gt_of_ne ha with h | h
    · have := inv_lt_zero.2 h
      rw [abs_of_neg h, abs_of_neg (by linarith), inv_neg]; ring
    · have := inv_pos.2 h
      rw [abs_of_pos h, abs_of_pos (by linarith)]
  rw [this, Real.arcosh_cosh (abs_nonneg _)]

theorem trLength_pos {g : SL(2, ℝ)} (hg : IsHyp g) : 0 < trLength g := by
  obtain ⟨h, a, ha, h1, rfl⟩ := exists_conj_diag hg
  rw [trLength_conj, trLength_diag, abs_pos]
  have h2 : 0 < a ^ 2 := by positivity
  exact Real.log_ne_zero_of_pos_of_ne_one h2 h1

theorem isPreconnected_imaginary : IsPreconnected {z : ℍ | z.re = 0} := by
  have hc : Continuous fun y : ℝ => UpperHalfPlane.mk ⟨0, Real.exp y⟩ (Real.exp_pos y) :=
    (UpperHalfPlane.isometry_vertical_line 0).continuous
  have : {z : ℍ | z.re = 0} =
      range fun y : ℝ => UpperHalfPlane.mk ⟨0, Real.exp y⟩ (Real.exp_pos y) := by
    ext z
    constructor
    · intro hz
      refine ⟨Real.log z.im, ?_⟩
      apply UpperHalfPlane.ext
      apply Complex.ext
      · exact (show z.re = 0 from hz).symm
      · exact Real.exp_log z.im_pos
    · rintro ⟨y, rfl⟩; rfl
  rw [this]
  exact isPreconnected_range hc

/-- The axis of a hyperbolic element is a nonempty connected set. -/
theorem axis_isConnected {g : SL(2, ℝ)} (hg : IsHyp g) : IsConnected (axis g) := by
  obtain ⟨h, a, ha, h1, rfl⟩ := exists_conj_diag hg
  rw [axis_conj, axis_diag a ha h1]
  refine ⟨⟨h • UpperHalfPlane.I, UpperHalfPlane.I, by simp, rfl⟩, ?_⟩
  exact isPreconnected_imaginary.image (fun z => h • z) (by fun_prop)

theorem smul_mem_axis {g : SL(2, ℝ)} {z : ℍ} (hz : z ∈ axis g) : g • z ∈ axis g := by
  have := axis_conj g g
  rw [mul_inv_cancel_right] at this
  rw [this]
  exact smul_mem_smul_set hz

end GeodesicIntersectionEntropy
