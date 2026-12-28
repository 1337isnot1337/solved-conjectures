import Conjectures.HarmonicOvershoots.Box
import Conjectures.HarmonicOvershoots.Transcendence
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

/-!
# An obstruction to a prescribed second term
-/

namespace HarmonicOvershoots

open Module Polynomial Filter Topology

/-- The four linear forms on `(v², uv, u², 1)`. -/
noncomputable def fourForms (θ β : Qe) : Matrix (Fin 4) (Fin 4) Qe :=
  !![1, 0, 0, 0; -θ, 1, 0, -β; θ ^ 2, -(2 * θ), 1, 0; 0, 0, 0, 1]

lemma fourForms_det (θ β : Qe) : (fourForms θ β).det = 1 := by
  simp [fourForms, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- **The obstruction.** If `θ, β ∈ ℚ(e)` and `θ` is transcendental, then for fixed `δ > 0` and `C`
there are no integers `u, v` with `v` large and `|v (u - θ v) - β| ≤ C v ^ (-δ)`. -/
theorem no_second_term {θ β : Qe} (hθ : Transcendental ℚ (θ : ℝ)) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∃ V₀ : ℝ, ∀ u v : ℤ, V₀ ≤ v → ¬ |(v : ℝ) * (u - θ * v) - β| ≤ C * (v : ℝ) ^ (-δ) := by
  have hLI : LinearIndependent Qe (fun i => fourForms θ β i) := by
    have h1 : IsUnit (fourForms θ β).det := by rw [fourForms_det]; exact isUnit_one
    exact Matrix.linearIndependent_row_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h1)
  obtain ⟨U, hU, H₀, hH⟩ := box_theorem _ hLI ![1, -δ / 4, -1 + δ / 8, 0] (by
    simp [Fin.sum_univ_succ]; linarith)
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top U (lt_top_iff_ne_top.2 hU)
  by_contra hcon
  push Not at hcon
  set B : ℝ := |(β : ℝ)| + |C| with hB
  have hB0 : 0 ≤ B := by positivity
  -- large solutions satisfy the box inequalities
  have ev : ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ H₀ ≤ t ^ 2 ∧ |C| ≤ t ^ (δ / 2) ∧ B ^ 2 ≤ t ^ (δ / 4) := by
    refine (eventually_ge_atTop 1).and (((tendsto_pow_atTop two_ne_zero).eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _).and
        ((tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _)))
  obtain ⟨T, hT⟩ := eventually_atTop.1 ev
  have near : ∀ u v : ℤ, T ≤ (v : ℝ) → |(v : ℝ) * (u - θ * v) - β| ≤ C * (v : ℝ) ^ (-δ) →
      |(v : ℝ) * (u - θ * v)| ≤ B := by
    intro u v hv h
    obtain ⟨h1, -, -, -⟩ := hT v hv
    have h2 : (v : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    have h3 : 0 ≤ (v : ℝ) ^ (-δ) := by positivity
    have h4 : C * (v : ℝ) ^ (-δ) ≤ |C| :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) h3).trans
        (mul_le_of_le_one_right (abs_nonneg _) h2)
    have h5 := abs_add_le ((v : ℝ) * (u - θ * v) - β) β
    rw [sub_add_cancel] at h5
    linarith
  have rel : ∀ u v : ℤ, T ≤ (v : ℝ) → |(v : ℝ) * (u - θ * v) - β| ≤ C * (v : ℝ) ^ (-δ) →
      f (fun j => ((![v ^ 2, u * v, u ^ 2, 1] j : ℤ) : ℚ)) = 0 := by
    intro u v hv h
    obtain ⟨h1, h2, h3, h4⟩ := hT v hv
    have hv0 : (0 : ℝ) < v := by linarith
    refine hf (hH ((v : ℝ) ^ 2) h2 _ fun i => ?_)
    have hpow : ∀ r : ℝ, ((v : ℝ) ^ 2) ^ r = (v : ℝ) ^ (2 * r) := by
      intro r
      rw [← Real.rpow_natCast, ← Real.rpow_mul hv0.le]; norm_num
    fin_cases i
    · simp [fourForms, Fin.sum_univ_succ]
    · have e1 : ∑ j, ((fourForms θ β 1 j : Qe) : ℝ) * ((![v ^ 2, u * v, u ^ 2, 1] j : ℤ) : ℝ) =
          (v : ℝ) * (u - θ * v) - β := by
        simp [fourForms, Fin.sum_univ_succ]; ring
      change |∑ j, ((fourForms θ β 1 j : Qe) : ℝ) * ((![v ^ 2, u * v, u ^ 2, 1] j : ℤ) : ℝ)| ≤
        ((v : ℝ) ^ 2) ^ (-δ / 4)
      rw [e1, hpow]
      refine h.trans ?_
      calc C * (v : ℝ) ^ (-δ) ≤ (v : ℝ) ^ (δ / 2) * (v : ℝ) ^ (-δ) := by
            gcongr; exact (le_abs_self C).trans h3
        _ = _ := by rw [← Real.rpow_add hv0]; congr 1; ring
    · have e1 : ∑ j, ((fourForms θ β 2 j : Qe) : ℝ) * ((![v ^ 2, u * v, u ^ 2, 1] j : ℤ) : ℝ) =
          (u - θ * v) ^ 2 := by
        have two : ((2 : Qe) : ℝ) = 2 := rfl
        simp [fourForms, Fin.sum_univ_succ, two]; ring
      change |∑ j, ((fourForms θ β 2 j : Qe) : ℝ) * ((![v ^ 2, u * v, u ^ 2, 1] j : ℤ) : ℝ)| ≤
        ((v : ℝ) ^ 2) ^ (-1 + δ / 8)
      rw [e1, hpow, abs_of_nonneg (sq_nonneg _)]
      have h5 := near u v hv h
      have h6 : ((v : ℝ) * (u - θ * v)) ^ 2 ≤ B ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hB0])
      have h7 : (v : ℝ) ^ (2 * (-1 + δ / 8)) = (v : ℝ) ^ (δ / 4) / (v : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_sub hv0]; congr 1; push_cast; ring
      rw [h7, le_div_iff₀ (by positivity)]
      calc _ = ((v : ℝ) * (u - θ * v)) ^ 2 := by ring
        _ ≤ _ := h6.trans h4
    · simp [fourForms, Fin.sum_univ_succ]
  -- pass to the limit
  let c : Fin 4 → ℚ := fun i => f (Pi.single i 1)
  have hfc : ∀ x : Fin 4 → ℚ, f x = c 0 * x 0 + c 1 * x 1 + c 2 * x 2 + c 3 * x 3 := by
    intro x
    have h1 : x = ∑ i, x i • (Pi.single i 1 : Fin 4 → ℚ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h1]
    simp only [Fin.sum_univ_four, map_add, map_smul, smul_eq_mul, c]
    ring
  choose u v hv huv using fun k : ℕ => hcon (max T k)
  have hvT : ∀ k, T ≤ (v k : ℝ) := fun k => (le_max_left _ _).trans (hv k)
  have hvlim : Tendsto (fun k => (v k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k => (le_max_right _ _).trans (hv k)) tendsto_natCast_atTop_atTop
  have hv0 : ∀ k, (0 : ℝ) < v k := fun k => by linarith [(hT _ (hvT k)).1]
  have hinv : Tendsto (fun k => (1 : ℝ) / (v k : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hvlim)
  have hr : Tendsto (fun k => (u k : ℝ) / v k) atTop (𝓝 θ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 := hinv.const_mul B
    rw [mul_zero] at h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h1
    have h2 := near _ _ (hvT k) (huv k)
    rw [Real.norm_eq_abs, mul_one_div, le_div_iff₀ (by have := hv0 k; positivity)]
    have h3 : (u k : ℝ) / v k - θ = ((v k : ℝ) * (u k - θ * v k)) / (v k) ^ 2 := by
      have := (hv0 k).ne'
      field_simp
    rw [h3, abs_div, abs_of_pos (by have := hv0 k; positivity : (0 : ℝ) < (v k : ℝ) ^ 2),
      div_mul_cancel₀ _ (by have := hv0 k; positivity)]
    exact h2
  have hlim : Tendsto (fun k => (c 0 : ℝ) + c 1 * ((u k : ℝ) / v k) + c 2 * ((u k : ℝ) / v k) ^ 2 +
      c 3 * (1 / (v k : ℝ) ^ 2)) atTop (𝓝 (c 0 + c 1 * θ + c 2 * (θ : ℝ) ^ 2 + c 3 * 0)) :=
    ((tendsto_const_nhds.add (hr.const_mul _)).add ((hr.pow 2).const_mul _)).add
      (hinv.const_mul _)
  have hzero : ∀ k, (c 0 : ℝ) + c 1 * ((u k : ℝ) / v k) + c 2 * ((u k : ℝ) / v k) ^ 2 +
      c 3 * (1 / (v k : ℝ) ^ 2) = 0 := by
    intro k
    have h1 := rel _ _ (hvT k) (huv k)
    rw [hfc] at h1
    have h2 : (c 0 : ℝ) * (v k) ^ 2 + c 1 * (u k * v k) + c 2 * (u k) ^ 2 + c 3 = 0 := by
      have := congrArg (fun q : ℚ => (q : ℝ)) h1
      simpa using this
    have := (hv0 k).ne'
    field_simp
    linarith
  simp only [hzero] at hlim
  have hθ0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hp : (Polynomial.C (c 0) + Polynomial.C (c 1) * X +
      Polynomial.C (c 2) * X ^ 2 : ℚ[X]) = 0 := by
    by_contra hne
    refine hθ ⟨_, hne, ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, eq_ratCast]
    linarith
  have hc0 : c 0 = 0 := by simpa [coeff_X, coeff_X_pow] using congrArg (fun q => coeff q 0) hp
  have hc1 : c 1 = 0 := by simpa [coeff_X, coeff_X_pow] using congrArg (fun q => coeff q 1) hp
  have hc2 : c 2 = 0 := by simpa [coeff_X, coeff_X_pow] using congrArg (fun q => coeff q 2) hp
  have hc3 : c 3 = 0 := by
    have h1 := rel _ _ (hvT 0) (huv 0)
    rw [hfc, hc0, hc1, hc2] at h1
    simpa using h1
  exact hf0 (LinearMap.ext fun x => by rw [hfc, hc0, hc1, hc2, hc3]; simp)

/-- The number `e` as an element of `ℚ(e)`. -/
noncomputable def eQ : Qe := IntermediateField.AdjoinSimple.gen ℚ (Real.exp 1)

lemma coe_eQ : (eQ : ℝ) = Real.exp 1 := IntermediateField.AdjoinSimple.coe_gen ℚ (Real.exp 1)

/-- The number `w = (e - e⁻¹) / 6`. -/
noncomputable def w : ℝ := (Real.exp 1 - (Real.exp 1)⁻¹) / 6

/-- The number `w` as an element of `ℚ(e)`. -/
noncomputable def wQ : Qe := (eQ - eQ⁻¹) / 6

lemma coe_wQ : (wQ : ℝ) = w := by
  simp only [wQ, w, ← coe_eQ]
  push_cast
  rfl

/-- The number `w` is transcendental, since `e² - 6 w e - 1 = 0`. -/
lemma transcendental_w : Transcendental ℚ w := by
  intro hw
  apply transcendental_exp_one
  have h6 : IsAlgebraic ℚ (3 * w) := by
    have : IsAlgebraic ℚ (3 : ℝ) := isAlgebraic_natCast 3
    exact this.mul hw
  have hsq : IsAlgebraic ℚ (Real.exp 1 - 3 * w) := by
    refine IsAlgebraic.of_pow two_pos ?_
    have h1 : (Real.exp 1 - 3 * w) ^ 2 = (3 * w) ^ 2 + 1 := by
      have := Real.exp_ne_zero 1
      unfold w; field_simp; ring
    rw [h1]
    exact (h6.pow 2).add isAlgebraic_one
  have := hsq.add h6
  rwa [sub_add_cancel] at this

end HarmonicOvershoots
