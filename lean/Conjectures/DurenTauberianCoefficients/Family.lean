import Conjectures.DurenTauberianCoefficients.Milin
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The family of univalent functions behind Theorem 2

Everything is written in the variable `H = 1/(1-z)`, which runs through the half-plane
`Re H > 1/2`.
-/

namespace DurenTauberianCoefficients
open Metric Set Filter
open scoped Topology ComplexConjugate
noncomputable section

/-- The hypotheses on the perturbation `v` in Section 4 of the proof. -/
structure Wave (σ η : ℝ) (v : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ v {H | 0 < H.re}
  symm : ∀ H : ℂ, 0 < H.re → v (conj H) = conj (v H)
  bound : ∀ H : ℂ, 0 < H.re → ‖v H‖ ≤ η * ‖H‖ ^ (1 - σ)
  deriv_bound : ∀ H : ℂ, 0 < H.re → ‖deriv v H‖ ≤ η * ‖H‖ ^ (-σ)

/-- The admissible pairs `(σ, χ)`. -/
def Admissible (σ χ : ℝ) : Prop := 0 < σ ∧ ((σ < 1 / 2 ∧ χ = 1) ∨ (σ = 1 / 2 ∧ χ = 0))

/-- The term `χ H^(1-2σ)`. -/
def corr (σ χ : ℝ) (H : ℂ) : ℂ := χ * H ^ ((1 - 2 * σ : ℝ) : ℂ)

/-- The function `q = H + χ H^(1-2σ) + i v`. -/
def qfun (σ χ : ℝ) (v : ℂ → ℂ) (H : ℂ) : ℂ := H + corr σ χ H + Complex.I * v H

variable {σ χ η : ℝ} {v : ℂ → ℂ}

/-! ### Mean value inequalities -/

theorem re_mean_value {S : Set ℂ} (hS : Convex ℝ S) (hSo : IsOpen S) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g S) {c : ℝ} (hc : ∀ w ∈ S, c ≤ (deriv g w).re) {a b : ℂ}
    (ha : a ∈ S) (hb : b ∈ S) : c * ‖a - b‖ ^ 2 ≤ ((g a - g b) * conj (a - b)).re := by
  let γ : ℝ → ℂ := fun t => b + t * (a - b)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht => by
    have := hS hb ha (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
    convert this using 1
    simp only [γ, Complex.real_smul]; push_cast; ring
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (g (γ t) * conj (a - b)).re)
      ((deriv g (γ t)).re * ‖a - b‖ ^ 2) t := fun t ht => by
    have h1 : HasDerivAt γ (a - b) t := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (a - b)).const_add b
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at this
      exact this
    have h2 := ((hg.differentiableAt (hSo.mem_nhds (hγ t ht))).hasDerivAt.comp t h1).mul_const
      (conj (a - b))
    have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2
    refine HasDerivAt.congr_deriv h3 ?_
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.reCLM_apply, Complex.re_mul_ofReal]
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => (g (γ t) * conj (a - b)).re) _
    one_pos (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have h0 : γ 0 = b := by simp [γ]
  have h1 : γ 1 = a := by simp [γ]
  rw [h0, h1, sub_zero, div_one, ← Complex.sub_re, ← sub_mul] at he
  rw [← he]
  exact mul_le_mul_of_nonneg_right (hc _ (hγ t (Ioo_subset_Icc_self ht))) (sq_nonneg _)

theorem norm_mean_value {S : Set ℂ} (hS : Convex ℝ S) (hSo : IsOpen S) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g S) {C : ℝ} (hc : ∀ w ∈ S, ‖deriv g w‖ ≤ C) {a b : ℂ}
    (ha : a ∈ S) (hb : b ∈ S) : ‖g a - g b‖ ≤ C * ‖a - b‖ :=
  hS.norm_image_sub_le_of_norm_deriv_le (fun _ hw => hg.differentiableAt (hSo.mem_nhds hw)) hc hb ha

/-! ### The half-plane -/

/-- The half-plane `Re H > 1/2`. -/
def halfPlane : Set ℂ := {H | 1 / 2 < H.re}

theorem convex_halfPlane : Convex ℝ halfPlane := convex_halfSpace_re_gt _
theorem isOpen_halfPlane : IsOpen halfPlane := isOpen_lt continuous_const Complex.continuous_re

theorem halfPlane_re {H : ℂ} (hH : H ∈ halfPlane) : 0 < H.re :=
  lt_trans (by norm_num) (show 1 / 2 < H.re from hH)

theorem halfPlane_norm {H : ℂ} (hH : H ∈ halfPlane) : 1 / 2 < ‖H‖ :=
  lt_of_lt_of_le (show 1 / 2 < H.re from hH) (Complex.re_le_norm H)

private theorem rpow_neg_le_two {x τ : ℝ} (hx : 1 / 2 ≤ x) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    x ^ (-τ) ≤ 2 := by
  calc x ^ (-τ) ≤ (1 / 2 : ℝ) ^ (-τ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by linarith)
    _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    _ = 2 := by rw [Real.rpow_neg_one]; norm_num

theorem Admissible.le_half (h : Admissible σ χ) : σ ≤ 1 / 2 := by
  rcases h.2 with h | h
  · exact h.1.le
  · exact h.1.le

theorem Admissible.chi_nonneg (h : Admissible σ χ) : 0 ≤ χ := by
  rcases h.2 with h | h <;> rw [h.2]
  norm_num

theorem Admissible.chi_le_one (h : Admissible σ χ) : χ ≤ 1 := by
  rcases h.2 with h | h <;> rw [h.2]
  norm_num

theorem hasDerivAt_corr {H : ℂ} (hH : 0 < H.re) :
    HasDerivAt (corr σ χ) (χ * ((1 - 2 * σ : ℝ) * H ^ ((-(2 * σ) : ℝ) : ℂ))) H := by
  have h := ((hasDerivAt_id' H).cpow_const (c := ((1 - 2 * σ : ℝ) : ℂ)) (Or.inl hH)).const_mul (χ : ℂ)
  refine HasDerivAt.congr_deriv (f := corr σ χ) h ?_
  rw [mul_one]
  congr 3
  push_cast; ring

/-- The real part of a power in the right half-plane. -/
theorem re_cpow {H : ℂ} (hH : 0 < H.re) (a : ℝ) :
    (H ^ (a : ℂ)).re = ‖H‖ ^ a * Real.cos (a * H.arg) := by
  have h0 : H ≠ 0 := by rintro rfl; simp at hH
  rw [Complex.cpow_ofReal_re, mul_comm a]

theorem re_cpow_ge {H : ℂ} (hH : 0 < H.re) {a : ℝ} (ha : |a| ≤ 1) :
    ‖H‖ ^ a * Real.cos (a * (Real.pi / 2)) ≤ (H ^ (a : ℂ)).re := by
  rw [re_cpow hH]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  have h1 : |H.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hH)
  rw [← Real.cos_abs (a * H.arg), ← Real.cos_abs (a * (Real.pi / 2)), abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < Real.pi / 2)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · nlinarith [abs_nonneg a, Real.pi_pos]
  · exact mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)

theorem re_cpow_nonneg {H : ℂ} (hH : 0 < H.re) {a : ℝ} (ha : |a| ≤ 1) : 0 ≤ (H ^ (a : ℂ)).re := by
  refine le_trans (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ?_) (re_cpow_ge hH ha)
  have := abs_le.1 ha
  exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

theorem deriv_corr_bounds (ha : Admissible σ χ) {H : ℂ} (hH : H ∈ halfPlane) :
    0 ≤ (deriv (corr σ χ) H).re ∧ ‖deriv (corr σ χ) H‖ ≤ 2 := by
  have h0 := ha.1
  have h1 := ha.le_half
  have hr := halfPlane_re hH
  have c0 := ha.chi_nonneg
  have c1 := ha.chi_le_one
  rw [(hasDerivAt_corr hr).deriv]
  constructor
  · rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    refine mul_nonneg c0 (mul_nonneg (by linarith) (re_cpow_nonneg hr ?_))
    rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg c0,
      Real.norm_of_nonneg (by linarith), Complex.norm_cpow_real]
    have := rpow_neg_le_two (halfPlane_norm hH).le (by linarith : 0 ≤ 2 * σ) (by linarith)
    have h2 := Real.rpow_nonneg (norm_nonneg H) (-(2 * σ))
    calc _ ≤ 1 * (1 * 2) := mul_le_mul c1 (mul_le_mul (by linarith) this h2 zero_le_one)
          (mul_nonneg (by linarith) h2) zero_le_one
      _ = 2 := by norm_num

theorem corr_differentiableOn : DifferentiableOn ℂ (corr σ χ) {H | 0 < H.re} := fun _ hH =>
  (hasDerivAt_corr hH).differentiableAt.differentiableWithinAt

private theorem halfPlane_sub : halfPlane ⊆ {H | 0 < H.re} := fun _ hH => halfPlane_re hH

private theorem isOpen_right : IsOpen {H : ℂ | 0 < H.re} := isOpen_lt continuous_const Complex.continuous_re

theorem Wave.hasDerivAt (hv : Wave σ η v) {H : ℂ} (hH : 0 < H.re) : HasDerivAt v (deriv v H) H :=
  (hv.diff.differentiableAt (isOpen_right.mem_nhds hH)).hasDerivAt

theorem Wave.eta_nonneg (hv : Wave σ η v) : 0 ≤ η := by
  simpa using (norm_nonneg _).trans (hv.bound 1 (by simp))

theorem Wave.deriv_le (hv : Wave σ η v) (ha : Admissible σ χ) {H : ℂ} (hH : H ∈ halfPlane) :
    ‖deriv v H‖ ≤ 2 * η := by
  have := rpow_neg_le_two (halfPlane_norm hH).le ha.1.le (by linarith [ha.le_half])
  have h2 := hv.deriv_bound H (halfPlane_re hH)
  have := mul_le_mul_of_nonneg_left this hv.eta_nonneg
  linarith

theorem hasDerivAt_qfun (hv : Wave σ η v) {H : ℂ} (hH : 0 < H.re) :
    HasDerivAt (qfun σ χ v) (1 + deriv (corr σ χ) H + Complex.I * deriv v H) H := by
  have h1 := (hasDerivAt_corr (σ := σ) (χ := χ) hH).differentiableAt.hasDerivAt
  exact ((hasDerivAt_id' H).add h1).add ((hv.hasDerivAt hH).const_mul Complex.I)

theorem qfun_differentiableOn (hv : Wave σ η v) :
    DifferentiableOn ℂ (qfun σ χ v) {H | 0 < H.re} := fun _ hH =>
  (hasDerivAt_qfun hv hH).differentiableAt.differentiableWithinAt

/-! ### Lemma 2 -/

/-- **Lemma 2**, first part. -/
theorem qfun_sub_ge (ha : Admissible σ χ) (hv : Wave σ η v) (hη : η ≤ 1 / 32) {H K : ℂ}
    (hH : H ∈ halfPlane) (hK : K ∈ halfPlane) :
    1 / 2 * ‖H - K‖ ≤ ‖qfun σ χ v H - qfun σ χ v K‖ := by
  have h := re_mean_value convex_halfPlane isOpen_halfPlane
    ((qfun_differentiableOn (χ := χ) hv).mono halfPlane_sub) (c := 1 / 2) (fun w hw => by
      rw [(hasDerivAt_qfun hv (halfPlane_re hw)).deriv, Complex.add_re, Complex.add_re,
        Complex.one_re]
      have h1 := (deriv_corr_bounds ha hw).1
      have h2 := hv.deriv_le ha hw
      have h3 := (Complex.abs_re_le_norm (Complex.I * deriv v w))
      rw [norm_mul, Complex.norm_I, one_mul] at h3
      linarith [neg_abs_le (Complex.I * deriv v w).re]) hH hK
  have h2 := (Complex.re_le_norm _).trans_eq
    (norm_mul (qfun σ χ v H - qfun σ χ v K) (conj (H - K)))
  rw [Complex.norm_conj] at h2
  rcases (norm_nonneg (H - K)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h0
    linarith

private theorem im_bound {Δ Z : ℂ} (h1 : 0 ≤ (Z * conj Δ).re) (h2 : ‖Z‖ ≤ 2 * ‖Δ‖) :
    |Δ.im| ≤ |Δ.im + Z.im| + 2 * |Δ.re| := by
  rcases eq_or_ne Δ 0 with rfl | h0
  · simp
  set θ := Z / Δ with hθ
  have hZ : Z = θ * Δ := by rw [hθ, div_mul_cancel₀ _ h0]
  have hn : 0 < ‖Δ‖ := norm_pos_iff.2 h0
  have t1 : 0 ≤ θ.re := by
    rw [hZ, mul_assoc, Complex.mul_conj, Complex.re_mul_ofReal] at h1
    exact nonneg_of_mul_nonneg_left h1 (Complex.normSq_pos.2 h0)
  have t2 : |θ.im| ≤ 2 := by
    refine (Complex.abs_im_le_norm θ).trans ?_
    rw [hθ, norm_div, div_le_iff₀ hn]; exact h2
  have e : (1 + θ.re) * Δ.im = Δ.im + Z.im - θ.im * Δ.re := by
    rw [hZ, Complex.mul_im]; ring
  calc |Δ.im| ≤ (1 + θ.re) * |Δ.im| := le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    _ = |Δ.im + Z.im - θ.im * Δ.re| := by
        rw [← e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + θ.re)]
    _ ≤ |Δ.im + Z.im| + |θ.im * Δ.re| := abs_sub _ _
    _ ≤ _ := by
        rw [abs_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right t2 (abs_nonneg _))

private theorem lemma2_core (ha : Admissible σ χ) (hv : Wave σ η v) (hη : η ≤ 1 / 32)
    (hη2 : 8 * η ^ 2 ≤ Real.sin (Real.pi * σ)) {H K : ℂ} (hH : H ∈ halfPlane) (hK : K ∈ halfPlane)
    (hKH : ‖K‖ ≤ ‖H‖)
    (h1 : (H + corr σ χ H).re + (K + corr σ χ K).re ≤ ‖v H - v K‖ + 1 / 64)
    (h2 : |(H + corr σ χ H).im - (K + corr σ χ K).im| ≤ ‖v H‖ + ‖v K‖ + 1 / 64) : False := by
  have hσ0 := ha.1
  have hσ1 := ha.le_half
  have hη0 := hv.eta_nonneg
  set x := ‖H‖ with hx
  have hx1 : 1 / 2 < x := halfPlane_norm hH
  have hx0 : 0 < x := by linarith
  set sg := (H + corr σ χ H).re + (K + corr σ χ K).re with hsg
  have hdc := corr_differentiableOn (σ := σ) (χ := χ).mono halfPlane_sub
  have m1 := re_mean_value convex_halfPlane isOpen_halfPlane hdc (c := 0)
    (fun w hw => (deriv_corr_bounds ha hw).1) hH hK
  rw [zero_mul] at m1
  have m2 := norm_mean_value convex_halfPlane isOpen_halfPlane hdc
    (fun w hw => (deriv_corr_bounds ha hw).2) hH hK
  have m3 := norm_mean_value convex_halfPlane isOpen_halfPlane (hv.diff.mono halfPlane_sub)
    (fun w hw => hv.deriv_le ha hw) hH hK
  have hUre {w : ℂ} (hw : w ∈ halfPlane) :
      χ * (‖w‖ ^ (1 - 2 * σ) * Real.sin (Real.pi * σ)) ≤ (corr σ χ w).re := by
    rw [corr, Complex.re_ofReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ ha.chi_nonneg
    have := re_cpow_ge (halfPlane_re hw) (a := 1 - 2 * σ) (by rw [abs_of_nonneg] <;> linarith)
    rwa [show (1 - 2 * σ) * (Real.pi / 2) = Real.pi / 2 - Real.pi * σ by ring,
      Real.cos_pi_div_two_sub] at this
  have hsin : 0 ≤ Real.sin (Real.pi * σ) := le_trans (by positivity) hη2
  have hUnn {w : ℂ} (hw : w ∈ halfPlane) : 0 ≤ (corr σ χ w).re :=
    le_trans (mul_nonneg ha.chi_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hsin))
      (hUre hw)
  have rH : 1 / 2 < H.re := hH
  have rK : 1 / 2 < K.re := hK
  have hre : |(H - K).re| ≤ sg := by
    rw [Complex.sub_re, hsg, Complex.add_re, Complex.add_re]
    have := hUnn hH; have := hUnn hK
    rw [abs_le]; constructor <;> linarith
  have him := im_bound m1 m2
  have e1 : (H - K).im + (corr σ χ H - corr σ χ K).im =
      (H + corr σ χ H).im - (K + corr σ χ K).im := by simp; ring
  rw [e1] at him
  have hsum := Complex.norm_le_abs_re_add_abs_im (H - K)
  have hp : 0 < x ^ (1 - σ) := Real.rpow_pos_of_pos hx0 _
  have hvH : ‖v H‖ ≤ η * x ^ (1 - σ) := hv.bound H (halfPlane_re hH)
  have hvK : ‖v K‖ ≤ η * x ^ (1 - σ) := (hv.bound K (halfPlane_re hK)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hKH (by linarith)) hη0)
  have hD0 := norm_nonneg (H - K)
  have hηD : η * ‖H - K‖ ≤ 1 / 32 * ‖H - K‖ := mul_le_mul_of_nonneg_right hη hD0
  have hD : ‖H - K‖ ≤ 4 * (η * x ^ (1 - σ)) + 1 / 8 := by linarith
  have hneg : x ^ (-σ) ≤ 2 := rpow_neg_le_two hx1.le hσ0.le (by linarith)
  have hneg0 : 0 < x ^ (-σ) := Real.rpow_pos_of_pos hx0 _
  have hsplit : x ^ (1 - σ) = x * x ^ (-σ) := by
    rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one]
  have hD2 : ‖H - K‖ ≤ x / 2 := by
    have : η * x ^ (1 - σ) ≤ 1 / 32 * (x * 2) := by
      rw [hsplit]; exact mul_le_mul hη (mul_le_mul_of_nonneg_left hneg hx0.le) (by positivity)
        (by norm_num)
    linarith
  have m4 : ‖v H - v K‖ ≤ 2 * η * x ^ (-σ) * ‖H - K‖ := by
    refine (convex_halfPlane.inter (convex_closedBall H (x / 2))).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hv.hasDerivAt (halfPlane_re hw.1)).differentiableAt) (fun w hw => ?_)
      ⟨hK, by rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hD2⟩
      ⟨hH, mem_closedBall_self (by positivity)⟩
    have hw2 : x / 2 ≤ ‖w‖ := by
      have a1 := hw.2
      rw [mem_closedBall, dist_eq_norm] at a1
      have a2 := norm_sub_norm_le H w
      rw [norm_sub_rev] at a2
      linarith
    refine (hv.deriv_bound w (halfPlane_re hw.1)).trans ?_
    have a3 : ‖w‖ ^ (-σ) ≤ (x / 2) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hw2 (by linarith)
    have a4 : (x / 2) ^ (-σ) = x ^ (-σ) * (1 / 2 : ℝ) ^ (-σ) := by
      rw [← Real.mul_rpow hx0.le (by norm_num)]; congr 1; ring
    have a5 : (1 / 2 : ℝ) ^ (-σ) ≤ 2 := rpow_neg_le_two le_rfl hσ0.le (by linarith)
    calc η * ‖w‖ ^ (-σ) ≤ η * (x ^ (-σ) * 2) := by
          rw [a4] at a3
          exact mul_le_mul_of_nonneg_left (a3.trans (mul_le_mul_of_nonneg_left a5 hneg0.le)) hη0
      _ = _ := by ring
  have hpow : x ^ (-σ) * x ^ (1 - σ) = x ^ (1 - 2 * σ) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have m5 : ‖v H - v K‖ ≤ 8 * η ^ 2 * x ^ (1 - 2 * σ) + 1 / 64 := by
    calc _ ≤ 2 * η * x ^ (-σ) * (4 * (η * x ^ (1 - σ)) + 1 / 8) :=
          m4.trans (mul_le_mul_of_nonneg_left hD (by positivity))
      _ = 8 * η ^ 2 * (x ^ (-σ) * x ^ (1 - σ)) + 1 / 4 * (η * x ^ (-σ)) := by ring
      _ ≤ _ := by
          rw [hpow]
          have : η * x ^ (-σ) ≤ 1 / 32 * 2 := mul_le_mul hη hneg hneg0.le (by norm_num)
          linarith
  have hs1 : H.re + K.re + χ * (x ^ (1 - 2 * σ) * Real.sin (Real.pi * σ)) ≤ sg := by
    rw [hsg, Complex.add_re, Complex.add_re]
    linarith [hUre hH, hUnn hK]
  rcases ha.2 with ⟨-, h⟩ | ⟨hs, h⟩
  · have hq : 0 ≤ x ^ (1 - 2 * σ) := Real.rpow_nonneg hx0.le _
    have := mul_le_mul_of_nonneg_left hη2 hq
    rw [h, one_mul] at hs1
    linarith
  · rw [h, zero_mul] at hs1
    rw [show 1 - 2 * σ = 0 by rw [hs]; norm_num, Real.rpow_zero] at m5
    nlinarith

/-- **Lemma 2**, second part. -/
theorem qfun_add_ge (ha : Admissible σ χ) (hv : Wave σ η v) (hη : η ≤ 1 / 32)
    (hη2 : 8 * η ^ 2 ≤ Real.sin (Real.pi * σ)) {H L : ℂ} (hH : H ∈ halfPlane) (hL : L ∈ halfPlane) :
    1 / 64 ≤ ‖qfun σ χ v H + qfun σ χ v L‖ := by
  by_contra! hc
  set K := conj L with hK
  have hKP : K ∈ halfPlane := by
    have : 1 / 2 < L.re := hL
    simpa only [halfPlane, mem_ofPred_eq, hK, Complex.conj_re] using this
  have hLK : L = conj K := by rw [hK, Complex.conj_conj]
  have hKr := halfPlane_re hKP
  have hcorr : corr σ χ L = conj (corr σ χ K) := by
    have harg : K.arg ≠ Real.pi := by
      have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hKr)
      intro h
      rw [h, abs_of_pos Real.pi_pos] at this
      linarith [Real.pi_pos]
    rw [corr, corr, hLK, Complex.conj_cpow _ _ harg, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal]
  have hvL : v L = conj (v K) := by rw [hLK, hv.symm K hKr]
  have hqL : qfun σ χ v H + qfun σ χ v L =
      H + corr σ χ H + Complex.I * v H + (conj (K + corr σ χ K) + Complex.I * conj (v K)) := by
    rw [qfun, qfun, hcorr, hvL, map_add, ← hLK]
  have r1 := (Complex.abs_re_le_norm _).trans hc.le
  have r2 := (Complex.abs_im_le_norm _).trans hc.le
  rw [hqL] at r1 r2
  have e1 : (H + corr σ χ H + Complex.I * v H +
      (conj (K + corr σ χ K) + Complex.I * conj (v K))).re =
      (H + corr σ χ H).re + (K + corr σ χ K).re - (v H - v K).im := by simp; ring
  have e2 : (H + corr σ χ H + Complex.I * v H +
      (conj (K + corr σ χ K) + Complex.I * conj (v K))).im =
      (H + corr σ χ H).im - (K + corr σ χ K).im + ((v H).re + (v K).re) := by simp; ring
  rw [e1] at r1
  rw [e2] at r2
  have r3 := abs_le.1 r1
  have r4 := abs_le.1 r2
  have i1 := abs_le.1 (Complex.abs_im_le_norm (v H - v K))
  have i2 := abs_le.1 (Complex.abs_re_le_norm (v H))
  have i3 := abs_le.1 (Complex.abs_re_le_norm (v K))
  have f1 : (H + corr σ χ H).re + (K + corr σ χ K).re ≤ ‖v H - v K‖ + 1 / 64 := by linarith
  have f2 : |(H + corr σ χ H).im - (K + corr σ χ K).im| ≤ ‖v H‖ + ‖v K‖ + 1 / 64 := by
    rw [abs_le]; constructor <;> linarith
  rcases le_total ‖K‖ ‖H‖ with h | h
  · exact lemma2_core ha hv hη hη2 hH hKP h f1 f2
  · refine lemma2_core ha hv hη hη2 hKP hH h ?_ ?_
    · rw [norm_sub_rev]; linarith
    · rw [abs_sub_comm]; linarith

end
end DurenTauberianCoefficients
