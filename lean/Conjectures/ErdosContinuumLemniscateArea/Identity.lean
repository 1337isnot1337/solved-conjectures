import Conjectures.ErdosContinuumLemniscateArea.Weights
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# An integration by parts in the punctured disc

Let `T = |z| / |f' z|`. If `H₁ = T H'` and `H₂ = T H₁'` as functions of `T`, and all three are of
size `O(T)` at zero, then the integral of `H₂(T) T²` times the Jacobian of `B` over the unit disc
equals the integral of `(4 |z|² - 2) H(T) - H₁(T)`. The boundary terms vanish at the unit circle
and at zero. We obtain the formula with smooth cutoffs from the divergence theorem for fields
with compact support.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate

namespace ErdosContinuumLemniscateArea

noncomputable section

variable {f : ℂ → ℂ} {R : ℝ}

/-! ### Cutoffs -/

/-- A smooth function that is `0` for `t ≤ 0` and `1` for `t ≥ 1`. -/
def step (t : ℝ) : ℝ := Real.smoothTransition t

lemma contDiff_step : ContDiff ℝ 2 step := Real.smoothTransition.contDiff

lemma step_zero {t : ℝ} (ht : t ≤ 0) : step t = 0 := Real.smoothTransition.zero_of_nonpos ht

lemma step_one {t : ℝ} (ht : 1 ≤ t) : step t = 1 := Real.smoothTransition.one_of_one_le ht

lemma step_nonneg (t : ℝ) : 0 ≤ step t := Real.smoothTransition.nonneg t

lemma step_le_one (t : ℝ) : step t ≤ 1 := Real.smoothTransition.le_one t

lemma step_mono : Monotone step := Real.smoothTransition.monotone

lemma hasDerivAt_step (t : ℝ) : HasDerivAt step (deriv step t) t :=
  (contDiff_step.differentiable (by norm_num) t).hasDerivAt

lemma deriv_step_nonneg (t : ℝ) : 0 ≤ deriv step t := step_mono.deriv_nonneg

lemma deriv_step_eq_zero {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) : deriv step t = 0 := by
  rcases ht with ht | ht
  · have hmin : IsLocalMin step t := Eventually.of_forall fun y => by
      rw [step_zero ht]; exact step_nonneg y
    exact hmin.deriv_eq_zero
  · have hmax : IsLocalMax step t := Eventually.of_forall fun y => by
      rw [step_one ht]; exact step_le_one y
    exact hmax.deriv_eq_zero

lemma continuous_deriv_step : Continuous (deriv step) := contDiff_step.continuous_deriv (by norm_num)

/-- The derivative of the cutoff is bounded. -/
lemma exists_step_bound : ∃ K : ℝ, 0 < K ∧ ∀ t, |deriv step t| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_deriv_step.continuousOn
  refine ⟨max K 1, by positivity, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hK t ht).trans (le_max_left _ _)
  · rw [deriv_step_eq_zero, abs_zero]
    · positivity
    · rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · exact Or.inl ht.le
      · exact Or.inr ht.le

/-! ### The field -/

/-- The logarithmic derivative `1 / z - f'' / f'` of `z / f' z`. -/
def Yfun (f : ℂ → ℂ) (z : ℂ) : ℂ := 1 / z - deriv (deriv f) z / deriv f z

/-- Functions of `T` with the derivatives that the integration by parts needs. -/
structure Test (H H₁ H₂ : ℝ → ℝ) : Prop where
  d0 : ∀ t, 0 < t → HasDerivAt H (H₁ t / t) t
  d1 : ∀ t, 0 < t → HasDerivAt H₁ (H₂ t / t) t
  s0 : ContDiffOn ℝ 1 H (Ioi 0)
  s1 : ContDiffOn ℝ 1 H₁ (Ioi 0)
  m0 : Measurable H
  m1 : Measurable H₁
  m2 : Measurable H₂
  bound : ∀ M : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ M → |H t| ≤ C * t ∧ |H₁ t| ≤ C * t ∧ |H₂ t| ≤ C * t

/-- The vector field. -/
def field (f : ℂ → ℂ) (H H₁ : ℝ → ℝ) (z : ℂ) : ℂ :=
  (sfun z : ℂ) ^ 2 / 4 * H₁ (Tfun f z) * conj (Yfun f z) + sfun z * H (Tfun f z) * z -
    sfun z * H₁ (Tfun f z) * (2 * conj z)⁻¹

/-- Half of the divergence of the field, up to an imaginary part. -/
def divField (f : ℂ → ℂ) (H H₁ H₂ : ℝ → ℝ) (z : ℂ) : ℂ :=
  (-(sfun z : ℂ) * conj z / 2 * H₁ (Tfun f z) +
      (sfun z : ℂ) ^ 2 / 8 * H₂ (Tfun f z) * Yfun f z) * conj (Yfun f z) +
    (-conj z * H (Tfun f z) * z + sfun z * (H₁ (Tfun f z) * Yfun f z / 2) * z +
      sfun z * H (Tfun f z)) -
    (-conj z * H₁ (Tfun f z) + sfun z * (H₂ (Tfun f z) * Yfun f z / 2)) * (2 * conj z)⁻¹

lemma Tfun_pos (h : Univalent f R) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) (h0 : z ≠ 0) :
    0 < Tfun f z := div_pos (norm_pos_iff.2 h0) (norm_pos_iff.2 (h.deriv_ne hz))

lemma Univalent.hasWirt_T (h : Univalent f R) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) (h0 : z ≠ 0) :
    HasWirt (fun w => (Tfun f w : ℂ)) (Tfun f z * Yfun f z / 2) (Tfun f z * conj (Yfun f z) / 2)
      z := by
  have hd := h.deriv_ne hz
  have hT := Tfun_pos h hz h0
  have hTC : (Tfun f z : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have h1 : HasDerivAt (fun w => w / deriv f w) (z / deriv f z * Yfun f z) z := by
    refine ((hasDerivAt_id z).div (h.hasDerivAt' hz) hd).congr_deriv ?_
    simp only [Yfun, id]; field_simp
  have e : ∀ w, ‖w / deriv f w‖ = Tfun f w := fun w => norm_div _ _
  have h2 := h1.hasWirt.sq_norm.real_comp (φ := Real.sqrt)
    (Real.hasDerivAt_sqrt (by rw [e]; positivity))
  have h3 : ∀ w, √(‖w / deriv f w‖ ^ 2) = Tfun f w := fun w => by
    rw [Real.sqrt_sq (norm_nonneg _), e]
  simp only [h3] at h2
  have hm : (z / deriv f z) * conj (z / deriv f z) = (Tfun f z : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, e]; push_cast; ring
  refine h2.congr_vals ?_ ?_
  · have : (z / deriv f z * Yfun f z) * conj (z / deriv f z) = (Tfun f z : ℂ) ^ 2 * Yfun f z := by
      rw [← hm]; ring
    rw [this]; push_cast; simp; field_simp
  · have : (z / deriv f z) * conj (z / deriv f z * Yfun f z) =
        (Tfun f z : ℂ) ^ 2 * conj (Yfun f z) := by
      rw [← hm, map_mul]; ring
    rw [this]; push_cast; simp; field_simp

lemma Univalent.hasDerivAt_Y (h : Univalent f R) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) (h0 : z ≠ 0) :
    ∃ y, HasDerivAt (Yfun f) y z := by
  have h2 := (h.hol'.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
  exact ⟨_, ((hasDerivAt_const z (1 : ℂ)).div (hasDerivAt_id z) h0).sub
    (h2.hasDerivAt.div (h.hasDerivAt' hz) (h.deriv_ne hz))⟩

lemma Univalent.hasWirt_field (h : Univalent f R) {H H₁ H₂ : ℝ → ℝ} (hH : Test H H₁ H₂) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) (h0 : z ≠ 0) :
    ∃ b, HasWirt (field f H H₁) (divField f H H₁ H₂ z) b z := by
  have hc : conj z ≠ 0 := by simpa using h0
  have hT := Tfun_pos h hz h0
  have hTC : (Tfun f z : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  obtain ⟨y, hy⟩ := h.hasDerivAt_Y hz h0
  have hs := hasWirt_sfun z
  have h1 := (h.hasWirt_T hz h0).real_comp (hH.d0 _ hT)
  have h2 := (h.hasWirt_T hz h0).real_comp (hH.d1 _ hT)
  have h3 := ((((hs.mul hs).const_mul (1 / 4)).mul h2).mul hy.hasWirt.conj).add
    ((hs.mul h1).mul (hasWirt_id z))
  have h4 := h3.sub ((hs.mul h2).mul (((hasWirt_conj z).const_mul 2).inv (by simpa using h0)))
  refine ⟨_, (h4.congr (Eventually.of_forall fun w => ?_)).congr_vals ?_ rfl⟩
  · simp only [field]; ring
  · simp only [divField, map_zero, mul_zero, add_zero, neg_zero, zero_div, mul_one]
    push_cast
    field_simp
    ring

/-- The real part of the divergence. -/
lemma Univalent.re_divField (h : Univalent f R) (H H₁ H₂ : ℝ → ℝ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) (h0 : z ≠ 0) :
    2 * (divField f H H₁ H₂ z).re = H₂ (Tfun f z) * Tfun f z ^ 2 * Jac f z -
      ((4 * ‖z‖ ^ 2 - 2) * H (Tfun f z) - H₁ (Tfun f z)) := by
  have hd := h.deriv_ne hz
  have hc : conj z ≠ 0 := by simpa using h0
  have hcd : conj (deriv f z) ≠ 0 := by simpa using hd
  have hnz : (‖z‖ : ℂ) ≠ 0 := by simpa using h0
  have hz2 : ((‖z‖ : ℝ) : ℂ) ^ 2 = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have key : ((Tfun f z ^ 2 * Jac f z : ℝ) : ℂ) = (sfun z : ℂ) ^ 2 / 4 * (Yfun f z * conj (Yfun f z))
      - sfun z / 4 * (Yfun f z / conj z + conj (Yfun f z) / z) := by
    have e1 : ∀ a : ℂ, ((‖a‖ : ℝ) : ℂ) ^ 2 = a * conj a := fun a => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [Tfun, Jac]
    push_cast
    rw [div_pow, e1, e1, e1, e1]
    simp only [Bz, Bzb, Yfun, map_add, map_sub, map_mul, map_div₀, map_neg, map_pow,
      Complex.conj_conj, map_ofNat, map_one, sfun_eq]
    field_simp
    ring
  have hre : ∀ a : ℂ, ((2 * a.re : ℝ) : ℂ) = a + conj a := fun a => by
    rw [Complex.add_conj]
  apply Complex.ofReal_injective
  rw [hre]
  have hsplit : ((H₂ (Tfun f z) * Tfun f z ^ 2 * Jac f z -
      ((4 * ‖z‖ ^ 2 - 2) * H (Tfun f z) - H₁ (Tfun f z)) : ℝ) : ℂ) =
      H₂ (Tfun f z) * ((Tfun f z ^ 2 * Jac f z : ℝ) : ℂ) -
      ((4 * (z * conj z) - 2) * H (Tfun f z) - H₁ (Tfun f z)) := by
    rw [← hz2]; push_cast; ring
  rw [hsplit, key]
  simp only [divField, map_add, map_sub, map_mul, map_div₀, map_neg, map_pow, map_inv₀,
    Complex.conj_conj, Complex.conj_ofReal, map_ofNat, map_one, sfun_eq]
  field_simp
  ring

/-! ### Bounds -/

/-- Uniform bounds for the ingredients on the punctured disc. -/
lemma Univalent.exists_bounds (h : Univalent f R) {H H₁ H₂ : ℝ → ℝ} (hH : Test H H₁ H₂) :
    ∃ k L : ℝ, 0 ≤ k ∧ 1 ≤ L ∧ ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      |H (Tfun f z)| ≤ k * ‖z‖ ∧ |H₁ (Tfun f z)| ≤ k * ‖z‖ ∧ |H₂ (Tfun f z)| ≤ k * ‖z‖ ∧
      ‖Yfun f z‖ ≤ L / ‖z‖ := by
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 R := fun z hz => h.mem (by simpa using hz)
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    ⟨0, by simp⟩ (h.hol'.continuousOn.mono hsub).norm
  set m := ‖deriv f z₀‖ with hm
  have hm0 : 0 < m := norm_pos_iff.2 (h.deriv_ne (hsub hz₀))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ((h.hol'.deriv isOpen_ball).continuousOn.mono hsub)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  obtain ⟨C, hC, hCb⟩ := hH.bound (1 / m)
  refine ⟨C / m, 1 + M / m, by positivity, by linarith [div_nonneg hM0 hm0.le], fun z hz h0 => ?_⟩
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have hmz : m ≤ ‖deriv f z‖ := hmin hzc
  have hr : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hT1 : Tfun f z ≤ ‖z‖ / m := div_le_div_of_nonneg_left hr.le hm0 hmz
  have hT0 : 0 ≤ Tfun f z := by unfold Tfun; positivity
  have hT2 : Tfun f z ≤ 1 / m := hT1.trans (div_le_div_of_nonneg_right hz1.le hm0.le)
  have hCT : C * Tfun f z ≤ C / m * ‖z‖ := by
    calc C * Tfun f z ≤ C * (‖z‖ / m) := mul_le_mul_of_nonneg_left hT1 hC
      _ = _ := by ring
  obtain ⟨b0, b1, b2⟩ := hCb _ hT0 hT2
  refine ⟨b0.trans hCT, b1.trans hCT, b2.trans hCT, ?_⟩
  calc ‖Yfun f z‖ ≤ ‖1 / z‖ + ‖deriv (deriv f) z / deriv f z‖ := norm_sub_le _ _
    _ ≤ 1 / ‖z‖ + M / m := by
        rw [norm_div, norm_one, norm_div]
        gcongr
        exact hM z hzc
    _ ≤ 1 / ‖z‖ + M / m / ‖z‖ := by
        refine add_le_add le_rfl ?_
        rw [le_div_iff₀ hr]
        exact mul_le_of_le_one_right (by positivity) hz1.le
    _ = _ := by ring

lemma sfun_le_one (z : ℂ) : sfun z ≤ 1 := by unfold sfun; nlinarith [sq_nonneg ‖z‖]

lemma norm_field_le {H H₁ H₂ : ℝ → ℝ} {k L : ℝ} (hk : 0 ≤ k) (hL : 1 ≤ L) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (h0 : z ≠ 0)
    (hb : |H (Tfun f z)| ≤ k * ‖z‖ ∧ |H₁ (Tfun f z)| ≤ k * ‖z‖ ∧ |H₂ (Tfun f z)| ≤ k * ‖z‖ ∧
      ‖Yfun f z‖ ≤ L / ‖z‖) : ‖field f H H₁ z‖ ≤ (3 * k * L) * sfun z := by
  obtain ⟨b0, b1, -, bY⟩ := hb
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hr : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hs := sfun_pos hz1
  have hs1 := sfun_le_one z
  have t1 : ‖(sfun z : ℂ) ^ 2 / 4 * H₁ (Tfun f z) * conj (Yfun f z)‖ ≤ sfun z * (k * L) := by
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_div, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hs.le, Real.norm_eq_abs, Complex.norm_ofNat]
    calc sfun z ^ 2 / 4 * |H₁ (Tfun f z)| * ‖Yfun f z‖
        ≤ sfun z ^ 2 / 4 * (k * ‖z‖) * (L / ‖z‖) := by gcongr
      _ = sfun z * (k * L) * (sfun z / 4) := by field_simp
      _ ≤ sfun z * (k * L) * 1 := by gcongr; linarith
      _ = _ := mul_one _
  have t2 : ‖(sfun z : ℂ) * H (Tfun f z) * z‖ ≤ sfun z * (k * L) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.le,
      Real.norm_eq_abs]
    calc sfun z * |H (Tfun f z)| * ‖z‖ ≤ sfun z * (k * 1) * 1 := by
          gcongr
          exact b0.trans (by gcongr)
      _ ≤ sfun z * (k * L) := by rw [mul_one]; gcongr
  have t3 : ‖(sfun z : ℂ) * H₁ (Tfun f z) * (2 * conj z)⁻¹‖ ≤ sfun z * (k * L) := by
    rw [norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_conj, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hs.le, Real.norm_eq_abs, Complex.norm_ofNat]
    calc sfun z * |H₁ (Tfun f z)| * (2 * ‖z‖)⁻¹ ≤ sfun z * (k * ‖z‖) * (2 * ‖z‖)⁻¹ := by gcongr
      _ = sfun z * (k * (1 / 2)) := by field_simp
      _ ≤ _ := by gcongr; linarith
  calc ‖field f H H₁ z‖ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ sfun z * (k * L) + sfun z * (k * L) + sfun z * (k * L) := add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

lemma norm_divField_le {H H₁ H₂ : ℝ → ℝ} {k L : ℝ} (hk : 0 ≤ k) (hL : 1 ≤ L) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (h0 : z ≠ 0)
    (hb : |H (Tfun f z)| ≤ k * ‖z‖ ∧ |H₁ (Tfun f z)| ≤ k * ‖z‖ ∧ |H₂ (Tfun f z)| ≤ k * ‖z‖ ∧
      ‖Yfun f z‖ ≤ L / ‖z‖) : ‖divField f H H₁ H₂ z‖ ≤ (7 * k * L ^ 2) / ‖z‖ := by
  obtain ⟨b0, b1, b2, bY⟩ := hb
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hr : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hs := sfun_pos hz1
  have hs1 := sfun_le_one z
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hL1 : 1 ≤ L ^ 2 := by nlinarith
  have hinv : 1 ≤ 1 / ‖z‖ := by rw [le_div_iff₀ hr]; linarith
  have base : ∀ x : ℝ, x ≤ k * L ^ 2 → x ≤ k * L ^ 2 / ‖z‖ := fun x hx => hx.trans (by
    rw [div_eq_mul_one_div]; exact le_mul_of_one_le_right (by positivity) hinv)
  have hsn : ‖(sfun z : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hs1
  have n0 : ‖(H (Tfun f z) : ℂ)‖ ≤ k * ‖z‖ := by rwa [Complex.norm_real]
  have n1 : ‖(H₁ (Tfun f z) : ℂ)‖ ≤ k * ‖z‖ := by rwa [Complex.norm_real]
  have n2 : ‖(H₂ (Tfun f z) : ℂ)‖ ≤ k * ‖z‖ := by rwa [Complex.norm_real]
  have t1 : ‖-(sfun z : ℂ) * conj z / 2 * H₁ (Tfun f z) * conj (Yfun f z)‖ ≤ k * L ^ 2 / ‖z‖ := by
    apply base
    simp only [norm_mul, norm_div, norm_neg, Complex.norm_conj, Complex.norm_ofNat]
    calc _ ≤ 1 * 1 / 1 * (k * ‖z‖) * (L / ‖z‖) := by gcongr; norm_num
      _ = k * L := by field_simp
      _ ≤ _ := by gcongr
  have t2 : ‖(sfun z : ℂ) ^ 2 / 8 * H₂ (Tfun f z) * Yfun f z * conj (Yfun f z)‖ ≤
      k * L ^ 2 / ‖z‖ := by
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_conj, Complex.norm_ofNat]
    calc _ ≤ 1 ^ 2 / 1 * (k * ‖z‖) * (L / ‖z‖) * (L / ‖z‖) := by gcongr; norm_num
      _ = _ := by field_simp
  have t3 : ‖-conj z * H (Tfun f z) * z‖ ≤ k * L ^ 2 / ‖z‖ := by
    apply base
    simp only [norm_mul, norm_neg, Complex.norm_conj]
    calc _ ≤ 1 * (k * 1) * 1 := by gcongr; exact n0.trans (by gcongr)
      _ ≤ _ := by rw [one_mul, mul_one]; gcongr
  have t4 : ‖(sfun z : ℂ) * (H₁ (Tfun f z) * Yfun f z / 2) * z‖ ≤ k * L ^ 2 / ‖z‖ := by
    apply base
    simp only [norm_mul, norm_div, Complex.norm_ofNat]
    calc _ ≤ 1 * (k * ‖z‖ * (L / ‖z‖) / 1) * 1 := by gcongr; norm_num
      _ = k * L := by field_simp
      _ ≤ _ := by gcongr
  have t5 : ‖(sfun z : ℂ) * H (Tfun f z)‖ ≤ k * L ^ 2 / ‖z‖ := by
    apply base
    rw [norm_mul]
    calc _ ≤ 1 * (k * 1) := by gcongr; exact n0.trans (by gcongr)
      _ ≤ _ := by rw [one_mul]; gcongr
  have t6 : ‖-conj z * H₁ (Tfun f z) * (2 * conj z)⁻¹‖ ≤ k * L ^ 2 / ‖z‖ := by
    apply base
    simp only [norm_mul, norm_neg, norm_inv, Complex.norm_conj, Complex.norm_ofNat]
    calc _ ≤ 1 * (k * ‖z‖) * (1 * ‖z‖)⁻¹ := by gcongr; norm_num
      _ = k * 1 := by field_simp
      _ ≤ _ := by gcongr
  have t7 : ‖(sfun z : ℂ) * (H₂ (Tfun f z) * Yfun f z / 2) * (2 * conj z)⁻¹‖ ≤
      k * L ^ 2 / ‖z‖ := by
    simp only [norm_mul, norm_div, norm_inv, Complex.norm_conj, Complex.norm_ofNat]
    calc _ ≤ 1 * (k * ‖z‖ * (L / ‖z‖) / 1) * (1 * ‖z‖)⁻¹ := by gcongr <;> norm_num
      _ = k * L / ‖z‖ := by field_simp
      _ ≤ _ := by gcongr
  have e : divField f H H₁ H₂ z = -(sfun z : ℂ) * conj z / 2 * H₁ (Tfun f z) * conj (Yfun f z) +
      (sfun z : ℂ) ^ 2 / 8 * H₂ (Tfun f z) * Yfun f z * conj (Yfun f z) +
      -conj z * H (Tfun f z) * z + (sfun z : ℂ) * (H₁ (Tfun f z) * Yfun f z / 2) * z +
      (sfun z : ℂ) * H (Tfun f z) - -conj z * H₁ (Tfun f z) * (2 * conj z)⁻¹ -
      (sfun z : ℂ) * (H₂ (Tfun f z) * Yfun f z / 2) * (2 * conj z)⁻¹ := by
    simp only [divField]; ring
  rw [e]
  refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le (norm_add_le_of_le t1 t2) t3) t4) t5) t6) t7).trans (le_of_eq ?_)
  ring

/-! ### The identity -/

/-- The cutoff that vanishes near zero and near the unit circle. -/
def cut (N : ℝ) (z : ℂ) : ℝ := step (N * ‖z‖ ^ 2 - 1) * step (N * sfun z - 1)

/-- The holomorphic derivative of the cutoff. -/
def cutD (N : ℝ) (z : ℂ) : ℂ :=
  ((deriv step (N * ‖z‖ ^ 2 - 1) * step (N * sfun z - 1) -
    step (N * ‖z‖ ^ 2 - 1) * deriv step (N * sfun z - 1) : ℝ) : ℂ) * (N * conj z)

lemma hasWirt_cut (N : ℝ) (z : ℂ) :
    ∃ b, HasWirt (fun w => (cut N w : ℂ)) (cutD N z) b z := by
  have h1 := (((hasWirt_sq_norm z).const_mul N).sub (hasWirt_const 1 z)).congr
    (g := fun w => ((N * ‖w‖ ^ 2 - 1 : ℝ) : ℂ)) (Eventually.of_forall fun w => by push_cast; rfl)
  have h2 := (((hasWirt_sfun z).const_mul N).sub (hasWirt_const 1 z)).congr
    (g := fun w => ((N * sfun w - 1 : ℝ) : ℂ)) (Eventually.of_forall fun w => by push_cast; rfl)
  have h3 := (h1.real_comp (hasDerivAt_step _)).mul (h2.real_comp (hasDerivAt_step _))
  refine ⟨_, (h3.congr (Eventually.of_forall fun w => ?_)).congr_vals ?_ rfl⟩
  · simp [cut]
  · simp only [cutD]; push_cast; ring

lemma contDiff_cut (N : ℝ) : ContDiff ℝ 1 (fun w => (cut N w : ℂ)) := by
  have hs : ContDiff ℝ 1 step := contDiff_step.of_le (by norm_num)
  have hn : ContDiff ℝ 1 fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  refine Complex.ofRealCLM.contDiff.comp (g := Complex.ofRealCLM) (f := cut N) ?_
  change ContDiff ℝ 1 fun w : ℂ => step (N * ‖w‖ ^ 2 - 1) * step (N * (1 - ‖w‖ ^ 2) - 1)
  exact (hs.comp ((contDiff_const.mul hn).sub contDiff_const)).mul
    (hs.comp ((contDiff_const.mul (contDiff_const.sub hn)).sub contDiff_const))

lemma Univalent.contDiffAt_field (h : Univalent f R) {H H₁ H₂ : ℝ → ℝ} (hH : Test H H₁ H₂) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) (h0 : z ≠ 0) : ContDiffAt ℝ 1 (field f H H₁) z := by
  have hT := Tfun_pos h hz h0
  have hd := h.deriv_ne hz
  have c1 : ContDiffAt ℝ 1 (deriv f) z :=
    ((h.hol'.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
  have c2 : ContDiffAt ℝ 1 (deriv (deriv f)) z :=
    (((h.hol'.deriv isOpen_ball).contDiffOn isOpen_ball).contDiffAt
      (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
  have cT : ContDiffAt ℝ 1 (Tfun f) z := by
    unfold Tfun
    exact (contDiffAt_id.norm ℝ h0).div (c1.norm ℝ hd) (norm_ne_zero_iff.2 hd)
  have cH : ContDiffAt ℝ 1 (fun w => (H (Tfun f w) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((hH.s0.contDiffAt (isOpen_Ioi.mem_nhds hT)).comp z cT)
  have cH₁ : ContDiffAt ℝ 1 (fun w => (H₁ (Tfun f w) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((hH.s1.contDiffAt (isOpen_Ioi.mem_nhds hT)).comp z cT)
  have cs : ContDiffAt ℝ 1 (fun w => (sfun w : ℂ)) z := by
    have hn : ContDiff ℝ 1 fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hn)).contDiffAt
  have cc : ContDiffAt ℝ 1 (fun w : ℂ => conj w) z := Complex.conjCLE.contDiff.contDiffAt
  have cY : ContDiffAt ℝ 1 (Yfun f) z := by
    have := (contDiffAt_const (c := (1 : ℂ))).mul ((contDiffAt_id (𝕜 := ℝ) (n := 1)).inv h0)
      |>.sub (c2.mul (c1.inv hd))
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun w => by
      simp [Yfun, div_eq_mul_inv])
  have cYc : ContDiffAt ℝ 1 (fun w => conj (Yfun f w)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z cY
  unfold field
  exact ((((cs.pow 2).div_const _).mul cH₁).mul cYc).add ((cs.mul cH).mul contDiffAt_id) |>.sub
    ((cs.mul cH₁).mul ((contDiffAt_const.mul cc).inv (by simpa using h0)))

lemma measurable_divField {H H₁ H₂ : ℝ → ℝ} (hH : Test H H₁ H₂) :
    Measurable (divField f H H₁ H₂) := by
  have h1 := measurable_deriv f
  have h2 := measurable_deriv (deriv f)
  have h3 := measurable_sfun
  have h4 : Measurable fun z : ℂ => conj z := Complex.continuous_conj.measurable
  have hT := measurable_Tfun f
  have m0 := hH.m0
  have m1 := hH.m1
  have m2 := hH.m2
  have hY : Measurable (Yfun f) := by unfold Yfun; fun_prop
  have hYc : Measurable fun z => conj (Yfun f z) := h4.comp hY
  unfold divField
  fun_prop

lemma volume_ball_diff : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0 := by
  refine (ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae ?_)
  simpa using (countable_singleton (0 : ℂ)).ae_notMem volume

lemma integrableOn_of_le_inv {g : ℂ → ℝ} (hg : Measurable g) {C : ℝ}
    (hb : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → |g z| ≤ C / ‖z‖) : IntegrableOn g (ball 0 1) := by
  refine integrableOn_ball_of_norm_le_rpow (α := 1) (C := C) (by simp) (by simp) ?_
    hg.aestronglyMeasurable
  filter_upwards [volume_ball_diff] with z hz
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  exact hb z hz.1 hz.2

lemma measurable_cut (N : ℝ) : Measurable (cut N) := by
  have := measurable_sfun
  have hs : Measurable step := contDiff_step.continuous.measurable
  unfold cut; fun_prop

lemma measurable_cutD (N : ℝ) : Measurable (cutD N) := by
  have := measurable_sfun
  have hs : Measurable step := contDiff_step.continuous.measurable
  have hd : Measurable (deriv step) := measurable_deriv _
  have h4 : Measurable fun z : ℂ => conj z := Complex.continuous_conj.measurable
  unfold cutD; fun_prop

lemma measurable_field {H H₁ H₂ : ℝ → ℝ} (hH : Test H H₁ H₂) : Measurable (field f H H₁) := by
  have h1 := measurable_deriv f
  have h2 := measurable_deriv (deriv f)
  have h3 := measurable_sfun
  have h4 : Measurable fun z : ℂ => conj z := Complex.continuous_conj.measurable
  have hT := measurable_Tfun f
  have m0 := hH.m0
  have m1 := hH.m1
  have hY : Measurable (Yfun f) := by unfold Yfun; fun_prop
  have hYc : Measurable fun z => conj (Yfun f z) := h4.comp hY
  unfold field
  fun_prop

/-- The divergence of the field has integral zero over the disc. -/
theorem Univalent.integral_divField (h : Univalent f R) {H H₁ H₂ : ℝ → ℝ} (hH : Test H H₁ H₂) :
    IntegrableOn (fun z => 2 * (divField f H H₁ H₂ z).re) (ball 0 1) ∧
      ∫ z in ball (0 : ℂ) 1, 2 * (divField f H H₁ H₂ z).re = 0 := by
  classical
  obtain ⟨k, L, hk, hL, hb⟩ := h.exists_bounds hH
  obtain ⟨K, hK, hKb⟩ := exists_step_bound
  have hmd : Measurable fun z => 2 * (divField f H H₁ H₂ z).re :=
    (Complex.measurable_re.comp (measurable_divField hH)).const_mul 2
  have hre : ∀ a : ℂ, |2 * a.re| ≤ 2 * ‖a‖ := fun a => by
    rw [abs_mul, abs_two]; gcongr; exact Complex.abs_re_le_norm a
  have hbound : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → |2 * (divField f H H₁ H₂ z).re| ≤
      (2 * (7 * k * L ^ 2)) / ‖z‖ := fun z hz h0 => (hre _).trans (by
    rw [mul_div_assoc]; gcongr; exact norm_divField_le hk hL hz h0 (hb z hz h0))
  refine ⟨integrableOn_of_le_inv hmd hbound, ?_⟩
  -- the fields with cutoff
  let A : ℕ → ℂ → ℂ := fun n z => if z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0 then
    cutD (n + 1) z * field f H H₁ z + cut (n + 1) z * divField f H H₁ H₂ z else 0
  have hzero : ∀ n, ∫ z in ball (0 : ℂ) 1, 2 * (A n z).re = 0 := by
    intro n
    have hN : (0 : ℝ) < n + 1 := by positivity
    have hnear : ∀ z : ℂ, ¬ (z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0) → ∀ᶠ w in 𝓝 z, cut (n + 1) w = 0 := by
      intro z hz
      by_cases h0 : z = 0
      · have hc : ContinuousAt (fun w : ℂ => ((n : ℝ) + 1) * ‖w‖ ^ 2 - 1) z := by fun_prop
        filter_upwards [hc.eventually_lt continuousAt_const (show _ < (0 : ℝ) by simp [h0])]
          with w hw
        rw [cut, step_zero hw.le, zero_mul]
      · have hz1 : 1 ≤ ‖z‖ := by
          by_contra hlt; exact hz ⟨by simpa using hlt, h0⟩
        have hc : ContinuousAt (fun w : ℂ => ((n : ℝ) + 1) * sfun w - 1) z := by
          unfold sfun; fun_prop
        have : ((n : ℝ) + 1) * sfun z - 1 < 0 := by
          have : sfun z ≤ 0 := by unfold sfun; nlinarith
          nlinarith
        filter_upwards [hc.eventually_lt continuousAt_const this] with w hw
        rw [cut, step_zero (t := _ * sfun w - 1) hw.le, mul_zero]
    have hw : ∀ z, ∃ b, HasWirt (fun w => (cut (n + 1) w : ℂ) * field f H H₁ w) (A n z) b z := by
      intro z
      by_cases hz : z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0
      · obtain ⟨b1, h1⟩ := hasWirt_cut (n + 1) z
        obtain ⟨b2, h2⟩ := h.hasWirt_field hH (h.mem (mem_ball_zero_iff.1 hz.1).le) hz.2
        refine ⟨_, (h1.mul h2).congr_vals ?_ rfl⟩
        simp only [A, ite_eq_left hz]
      · refine ⟨0, ((hasWirt_const 0 z).congr ?_).congr_vals (by simp only [A, ite_eq_right hz]) rfl⟩
        filter_upwards [hnear z hz] with w hw
        rw [hw]; simp
    choose b hb' using hw
    have hC : ContDiff ℝ 1 fun w => (cut (n + 1) w : ℂ) * field f H H₁ w := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0
      · exact (contDiff_cut _).contDiffAt.mul
          (h.contDiffAt_field hH (h.mem (mem_ball_zero_iff.1 hz.1).le) hz.2)
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [hnear z hz] with w hw
        rw [hw]; simp
    have hcs : HasCompactSupport fun w => (cut (n + 1) w : ℂ) * field f H H₁ w := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz => ?_
      have : ¬ (z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0) := fun h => hz (ball_subset_closedBall h.1)
      rw [(hnear z this).self_of_nhds]; simp
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_div_eq_zero hC hcs hb'
    · intro z hz
      simp only [A, ite_eq_right (show ¬ (z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0) from fun h => hz h.1)]
      simp
  -- the limit
  have hlim : Tendsto (fun n => ∫ z in ball (0 : ℂ) 1, 2 * (A n z).re) atTop
      (𝓝 (∫ z in ball (0 : ℂ) 1, 2 * (divField f H H₁ H₂ z).re)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => (2 * (2 * (2 * K * (3 * k * L)) + 7 * k * L ^ 2)) / ‖z‖) (fun n => ?_) ?_
      (fun n => ?_) ?_
    · have : Measurable (A n) := Measurable.ite
        (measurableSet_ball.inter (measurableSet_singleton 0).compl)
        (((measurable_cutD _).mul (measurable_field hH)).add
          ((Complex.measurable_ofReal.comp (measurable_cut _)).mul (measurable_divField hH)))
        measurable_const
      exact ((Complex.measurable_re.comp this).const_mul 2).aestronglyMeasurable
    · refine integrableOn_of_le_inv (measurable_const.div measurable_norm)
        (C := 2 * (2 * (2 * K * (3 * k * L)) + 7 * k * L ^ 2)) fun z _ _ => ?_
      rw [abs_of_nonneg (by positivity)]
    · filter_upwards [volume_ball_diff] with z hz
      obtain ⟨hz1, h0⟩ := hz
      have hz' : ‖z‖ < 1 := by simpa using hz1
      have hr : 0 < ‖z‖ := norm_pos_iff.2 h0
      have hs := sfun_pos hz'
      have hN : (0 : ℝ) < n + 1 := by positivity
      simp only [A, ite_eq_left (show z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0 from ⟨hz1, h0⟩)]
      refine (hre _).trans ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ two_pos.le
      refine (norm_add_le _ _).trans ?_
      rw [add_div]
      refine add_le_add ?_ ?_
      · have hf := norm_field_le (H := H) (H₁ := H₁) hk hL hz1 h0 (hb z hz1 h0)
        rw [norm_mul]
        have h3 : ‖cutD (n + 1) z‖ * sfun z ≤ 2 * (2 * K) / ‖z‖ := by
          rw [cutD, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_conj]
          have e1 : ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖ = n + 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg hN.le]
          rw [e1]
          set a := ((n : ℝ) + 1) * ‖z‖ ^ 2 - 1 with ha
          set b := ((n : ℝ) + 1) * sfun z - 1 with hbdef
          have p1 : |deriv step a| * ((n + 1) * ‖z‖ * sfun z) ≤ 2 * K / ‖z‖ := by
            by_cases ha1 : 1 ≤ a
            · rw [deriv_step_eq_zero (Or.inr ha1), abs_zero, zero_mul]; positivity
            · rw [le_div_iff₀ hr]
              push Not at ha1
              have h5 : (n + 1) * ‖z‖ * sfun z * ‖z‖ ≤ 2 := by
                have : (n + 1) * ‖z‖ * sfun z * ‖z‖ = ((n + 1) * ‖z‖ ^ 2) * sfun z := by ring
                rw [this]
                have h6 : ((n : ℝ) + 1) * ‖z‖ ^ 2 ≤ 2 := by linarith
                have := mul_le_mul h6 (sfun_le_one z) hs.le (by norm_num)
                linarith
              calc |deriv step a| * ((n + 1) * ‖z‖ * sfun z) * ‖z‖
                  = |deriv step a| * ((n + 1) * ‖z‖ * sfun z * ‖z‖) := by ring
                _ ≤ K * 2 := mul_le_mul (hKb a) h5 (by positivity) hK.le
                _ = _ := by ring
          have p2 : |deriv step b| * ((n + 1) * ‖z‖ * sfun z) ≤ 2 * K / ‖z‖ := by
            by_cases hb1 : 1 ≤ b
            · rw [deriv_step_eq_zero (Or.inr hb1), abs_zero, zero_mul]; positivity
            · rw [le_div_iff₀ hr]
              push Not at hb1
              have h5 : (n + 1) * ‖z‖ * sfun z * ‖z‖ ≤ 2 := by
                have : (n + 1) * ‖z‖ * sfun z * ‖z‖ = ((n + 1) * sfun z) * ‖z‖ ^ 2 := by ring
                rw [this]
                have h6 : ((n : ℝ) + 1) * sfun z ≤ 2 := by linarith
                have := mul_le_mul h6 (show ‖z‖ ^ 2 ≤ 1 by nlinarith) (by positivity) (by norm_num)
                linarith
              calc |deriv step b| * ((n + 1) * ‖z‖ * sfun z) * ‖z‖
                  = |deriv step b| * ((n + 1) * ‖z‖ * sfun z * ‖z‖) := by ring
                _ ≤ K * 2 := mul_le_mul (hKb b) h5 (by positivity) hK.le
                _ = _ := by ring
          have p3 : |deriv step a * step b - step a * deriv step b| ≤
              |deriv step a| + |deriv step b| := by
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (step_nonneg b)]
              exact mul_le_of_le_one_right (abs_nonneg _) (step_le_one b)
            · rw [abs_mul, abs_of_nonneg (step_nonneg a)]
              exact mul_le_of_le_one_left (abs_nonneg _) (step_le_one a)
          calc |deriv step a * step b - step a * deriv step b| * ((n + 1) * ‖z‖) * sfun z
              ≤ (|deriv step a| + |deriv step b|) * ((n + 1) * ‖z‖) * sfun z := by gcongr
            _ = |deriv step a| * ((n + 1) * ‖z‖ * sfun z) +
                |deriv step b| * ((n + 1) * ‖z‖ * sfun z) := by ring
            _ ≤ 2 * K / ‖z‖ + 2 * K / ‖z‖ := add_le_add p1 p2
            _ = _ := by ring
        calc ‖cutD (n + 1) z‖ * ‖field f H H₁ z‖ ≤ ‖cutD (n + 1) z‖ * (3 * k * L * sfun z) := by
              gcongr
          _ = (‖cutD (n + 1) z‖ * sfun z) * (3 * k * L) := by ring
          _ ≤ 2 * (2 * K) / ‖z‖ * (3 * k * L) := by gcongr
          _ = _ := by ring
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, cut, abs_of_nonneg
          (mul_nonneg (step_nonneg _) (step_nonneg _))]
        refine (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (step_nonneg _)
          (step_le_one _)).trans (step_le_one _))).trans (norm_divField_le hk hL hz1 h0 (hb z hz1 h0))
    · filter_upwards [volume_ball_diff] with z hz
      have hz' : ‖z‖ < 1 := by simpa using hz.1
      have hs := sfun_pos hz'
      have hr : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.2 hz.2) 2
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max (2 / ‖z‖ ^ 2) (2 / sfun z))
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have hn' : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : 1 ≤ ((n : ℝ) + 1) * ‖z‖ ^ 2 - 1 := by
        have := (le_max_left _ _).trans hn₀
        rw [div_le_iff₀ hr] at this
        nlinarith
      have h2 : 1 ≤ ((n : ℝ) + 1) * sfun z - 1 := by
        have := (le_max_right _ _).trans hn₀
        rw [div_le_iff₀ hs] at this
        nlinarith
      simp only [A, ite_eq_left hz, cutD, cut, deriv_step_eq_zero (Or.inr h1),
        deriv_step_eq_zero (Or.inr h2), step_one h1, step_one h2]
      simp
  simp only [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **The integration by parts.** -/
theorem Univalent.weighted_inequality (h : Univalent f R) {H H₁ H₂ : ℝ → ℝ} (hH : Test H H₁ H₂)
    (hc : ContinuousOn H₂ (Ici 0)) (hmono : StrictMonoOn (fun t => H₂ t * t ^ 2) (Ici 0)) :
    IntegrableOn (fun z => (4 * ‖z‖ ^ 2 - 2) * H (Tfun f z) - H₁ (Tfun f z)) (ball 0 1) ∧
      ∫ z in ball (0 : ℂ) 1, ((4 * ‖z‖ ^ 2 - 2) * H (Tfun f z) - H₁ (Tfun f z)) ≤ 0 := by
  obtain ⟨k, L, hk, hL, hb⟩ := h.exists_bounds hH
  obtain ⟨hi, h0⟩ := h.integral_divField hH
  have hT := measurable_Tfun f
  have m0 := hH.m0
  have m1 := hH.m1
  have hi2 : IntegrableOn (fun z => (4 * ‖z‖ ^ 2 - 2) * H (Tfun f z) - H₁ (Tfun f z))
      (ball 0 1) := by
    refine integrableOn_of_le_inv (C := 7 * k) (by fun_prop) fun z hz hz0 => ?_
    obtain ⟨b0, b1, -, -⟩ := hb z hz hz0
    have hz1 : ‖z‖ < 1 := by simpa using hz
    have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have h4 : |4 * ‖z‖ ^ 2 - 2| ≤ 6 := by rw [abs_le]; constructor <;> nlinarith
    rw [le_div_iff₀ hr]
    calc |(4 * ‖z‖ ^ 2 - 2) * H (Tfun f z) - H₁ (Tfun f z)| * ‖z‖
        ≤ |(4 * ‖z‖ ^ 2 - 2) * H (Tfun f z) - H₁ (Tfun f z)| * 1 := by gcongr
      _ ≤ 6 * (k * ‖z‖) + k * ‖z‖ := by
          rw [mul_one]
          refine (abs_sub _ _).trans (add_le_add ?_ b1)
          rw [abs_mul]; gcongr
      _ = 7 * k * ‖z‖ := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hz1.le
  have hae : (fun z => 2 * (divField f H H₁ H₂ z).re) =ᵐ[volume.restrict (ball 0 1)]
      fun z => H₂ (Tfun f z) * Tfun f z ^ 2 * Jac f z -
        ((4 * ‖z‖ ^ 2 - 2) * H (Tfun f z) - H₁ (Tfun f z)) := by
    filter_upwards [volume_ball_diff] with z hz
    exact h.re_divField H H₁ H₂ (h.mem (mem_ball_zero_iff.1 hz.1).le) hz.2
  have hi3 : IntegrableOn (fun z => H₂ (Tfun f z) * Tfun f z ^ 2 * Jac f z) (ball 0 1) := by
    have := (hi.congr hae).add hi2
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp
  refine ⟨hi2, ?_⟩
  have h1 := h.integral_weight_nonpos (Φ := fun t => H₂ t * t ^ 2)
    (hH.m2.mul (measurable_id.pow_const 2)) (hc.mul (by fun_prop)) hmono (by simp) hi3
  rw [integral_congr_ae hae, integral_sub hi3 hi2] at h0
  linarith

end

end ErdosContinuumLemniscateArea
