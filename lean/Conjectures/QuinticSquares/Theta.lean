import Conjectures.QuinticSquares.Gaussian
import Conjectures.QuinticSquares.LevelOne
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Theta series of unimodular lattices of even rank

If all characteristic vectors of a positive definite unimodular lattice of rank `n = 2m` have
squared length at least `n`, the theta series agrees with the theta series of `ℤⁿ`.
-/

namespace QuinticSquares

open Complex Matrix Filter Topology

set_option linter.unusedSectionVars false

section ExpSum

variable {κ : Type*}

/-- A series of exponentials `∑ ε(u) exp(πi τ q(u))`. -/
noncomputable def eSum (ε : κ → ℂ) (q : κ → ℝ) (τ : ℂ) : ℂ :=
  ∑' u, ε u * cexp (Real.pi * I * τ * q u)

/-- Bounded coefficients, nonnegative exponents and absolute convergence. -/
structure Admissible (ε : κ → ℂ) (q : κ → ℝ) (C : ℝ) : Prop where
  bound : ∀ u, ‖ε u‖ ≤ C
  nonneg : ∀ u, 0 ≤ q u
  summable : ∀ δ > 0, Summable fun u ↦ Real.exp (-(δ * q u))

variable {ε : κ → ℂ} {q : κ → ℝ} {C : ℝ}

theorem norm_term (ε : κ → ℂ) (q : κ → ℝ) (τ : ℂ) (u : κ) :
    ‖ε u * cexp (Real.pi * I * τ * q u)‖ = ‖ε u‖ * Real.exp (-(Real.pi * τ.im * q u)) := by
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, Complex.mul_im]

theorem Admissible.C_nonneg (h : Admissible ε q C) (u : κ) : 0 ≤ C :=
  (norm_nonneg _).trans (h.bound u)

theorem Admissible.summable_term (h : Admissible ε q C) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun u ↦ ε u * cexp (Real.pi * I * τ * q u) := by
  refine Summable.of_norm_bounded ((h.summable (Real.pi * τ.im) (by positivity)).mul_left C)
    fun u ↦ ?_
  rw [norm_term]
  gcongr
  exact h.bound u

theorem Admissible.differentiableAt (h : Admissible ε q C) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (eSum ε q) τ := by
  let U : Set ℂ := {z | τ.im / 2 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have h1 : DifferentiableOn ℂ (fun z ↦ ∑' u, ε u * cexp (Real.pi * I * z * q u)) U := by
    refine differentiableOn_tsum_of_summable_norm
      ((h.summable (Real.pi * (τ.im / 2)) (by positivity)).mul_left C) (fun u ↦ ?_) hU
      fun u z hz ↦ ?_
    · fun_prop
    · rw [norm_term]
      have hz' : τ.im / 2 < z.im := hz
      have := h.C_nonneg u
      have := h.nonneg u
      gcongr
      exact h.bound u
  exact h1.differentiableAt (hU.mem_nhds (by change τ.im / 2 < τ.im; linarith))

theorem Admissible.norm_le (h : Admissible ε q C) {r : ℝ} (hr : ∀ u, ε u ≠ 0 → r ≤ q u) {τ : ℂ}
    (hτ : 1 ≤ τ.im) : ‖eSum ε q τ‖ ≤
      (C * ∑' u, Real.exp (-(Real.pi * q u))) * Real.exp (Real.pi * r) *
        Real.exp (-(Real.pi * r * τ.im)) := by
  have hs := (h.summable Real.pi Real.pi_pos).mul_left
    (C * Real.exp (Real.pi * r) * Real.exp (-(Real.pi * r * τ.im)))
  refine (tsum_of_norm_bounded hs.hasSum fun u ↦ ?_).trans (le_of_eq ?_)
  · rw [norm_term]
    by_cases hu : ε u = 0
    · rw [hu, norm_zero, zero_mul]
      have := h.C_nonneg u
      positivity
    · have h1 := hr u hu
      rw [mul_assoc C, mul_assoc C, ← Real.exp_add, ← Real.exp_add]
      have := h.C_nonneg u
      gcongr
      · exact h.bound u
      · have h2 : 0 ≤ Real.pi * ((q u - r) * (τ.im - 1)) :=
          mul_nonneg Real.pi_pos.le (mul_nonneg (by linarith) (by linarith))
        nlinarith
  · rw [tsum_mul_left]; ring

theorem Admissible.exists_norm_le (h : Admissible ε q C) {r : ℝ}
    (hr : ∀ u, ε u ≠ 0 → r ≤ q u) : ∃ K : ℝ, ∀ τ : ℂ, 1 ≤ τ.im →
      ‖eSum ε q τ‖ ≤ K * Real.exp (-(Real.pi * r * τ.im)) :=
  ⟨_, fun _ hτ ↦ h.norm_le hr hτ⟩

/-- Extraction of the lowest coefficient. -/
theorem Admissible.tendsto (h : Admissible ε q C) {r : ℝ} (hr : ∀ u, ε u ≠ 0 → r ≤ q u) :
    Tendsto (fun y : ℝ ↦ (Real.exp (Real.pi * r * y) : ℂ) * eSum ε q (y * I)) atTop
      (𝓝 (∑' u, if q u = r then ε u else 0)) := by
  have h1 : ∀ y : ℝ, (Real.exp (Real.pi * r * y) : ℂ) * eSum ε q (y * I) =
      ∑' u, ε u * (Real.exp (-(Real.pi * (q u - r) * y)) : ℂ) := by
    intro y
    rw [eSum, ← tsum_mul_left]
    refine tsum_congr fun u ↦ ?_
    push_cast
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    linear_combination (Real.pi * y * q u : ℂ) * I_sq
  simp_rw [h1]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun u ↦ C * Real.exp (Real.pi * r) * Real.exp (-(Real.pi * q u)))
    ((h.summable Real.pi Real.pi_pos).mul_left _) (fun u ↦ ?_) ?_
  · by_cases hu : ε u = 0
    · simp [hu]
    by_cases hq : q u = r
    · simp [hq]
    · rw [ite_eq_right hq]
      have h2 : 0 < q u - r := sub_pos.2 (lt_of_le_of_ne (hr u hu) (Ne.symm hq))
      have h3 : Tendsto (fun y : ℝ ↦ Real.exp (-(Real.pi * (q u - r) * y))) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
        exact tendsto_id.const_mul_atTop (by positivity)
      have h4 := ((Complex.continuous_ofReal.tendsto 0).comp h3).const_mul (ε u)
      simpa using h4
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy u
    by_cases hu : ε u = 0
    · rw [hu, zero_mul, norm_zero]
      have := h.C_nonneg u
      positivity
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc C,
        ← Real.exp_add]
      have := h.C_nonneg u
      have h1 := hr u hu
      gcongr
      · exact h.bound u
      · have h2 : 0 ≤ Real.pi * ((q u - r) * (y - 1)) :=
          mul_nonneg Real.pi_pos.le (mul_nonneg (by linarith) (by linarith))
        nlinarith

end ExpSum

section Theta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The integral quadratic form of a Gram matrix. -/
def qz (G : Matrix ι ι ℤ) (u : ι → ℤ) : ℤ := (G *ᵥ u) ⬝ᵥ u

/-- The theta series. -/
noncomputable def theta (G : Matrix ι ι ℤ) : ℂ → ℂ :=
  eSum (fun _ ↦ 1) fun u : ι → ℤ ↦ (qz G u : ℝ)

/-- The theta series of the characteristic vectors, scaled by a quarter. -/
noncomputable def shadow (G : Matrix ι ι ℤ) (c : ι → ℤ) : ℂ → ℂ :=
  eSum (fun _ ↦ 1) fun k : ι → ℤ ↦ (qz G (c + 2 • k) : ℝ) / 4

/-- Coordinates of a characteristic vector. -/
def IsCharVec (G : Matrix ι ι ℤ) (c : ι → ℤ) : Prop :=
  ∀ u : ι → ℤ, (2 : ℤ) ∣ (G *ᵥ u) ⬝ᵥ c - qz G u

namespace GramData

variable {G : Matrix ι ι ℤ} {S : Matrix ι ι ℝ} (h : GramData G S)
include h

theorem qf_toR (u : ι → ℤ) : qf S (toR u) = qz G u := by
  have := h.pairing u (toR u)
  rw [qf, qz, dotProduct]
  push_cast
  simp only [toR] at this ⊢
  rw [this]
  exact Finset.sum_congr rfl fun i _ ↦ pow_two _

theorem qf_half (c k : ι → ℤ) :
    qf S ((fun i ↦ (c i : ℝ) / 2) + toR k) = (qz G (c + 2 • k) : ℝ) / 4 := by
  have h1 : (fun i ↦ (c i : ℝ) / 2) + toR k = (1 / 2 : ℝ) • toR (c + 2 • k) := by
    ext i; simp [toR]; ring
  rw [h1, ← h.qf_toR, qf, qf, mulVec_smul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem qz_nonneg (u : ι → ℤ) : 0 ≤ qz G u := by
  have := qf_nonneg S (toR u)
  rw [h.qf_toR] at this
  exact_mod_cast this

theorem admissible_theta : Admissible (fun _ ↦ 1) (fun u : ι → ℤ ↦ (qz G u : ℝ)) 1 where
  bound u := by simp
  nonneg u := by exact_mod_cast h.qz_nonneg u
  summable δ hδ := by
    have := summable_gauss h.det_ne_zero hδ 0
    simp_rw [zero_add, h.qf_toR] at this
    exact this

theorem admissible_shadow (c : ι → ℤ) :
    Admissible (fun _ ↦ 1) (fun k : ι → ℤ ↦ (qz G (c + 2 • k) : ℝ) / 4) 1 where
  bound u := by simp
  nonneg u := by
    have : (0 : ℝ) ≤ qz G (c + 2 • u) := by exact_mod_cast h.qz_nonneg _
    positivity
  summable δ hδ := by
    have := summable_gauss h.det_ne_zero hδ fun i ↦ (c i : ℝ) / 2
    simp_rw [h.qf_half] at this
    exact this

theorem gauss_poisson' {m : ℕ} (hm : Fintype.card ι = 2 * m) {τ : ℂ} (hτ : 0 < τ.im)
    (a : ι → ℝ) :
    ∑' k : ι → ℤ, cexp (Real.pi * I * τ * qf S (a + toR k)) =
      (I / τ) ^ m * ∑' u : ι → ℤ,
        cexp (Real.pi * I * (-1 / τ) * qz G u) * chr (G *ᵥ u) a := by
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have hb : 0 < (-(Real.pi * I * τ)).re := by
    simp [Complex.mul_re, Complex.mul_im]; positivity
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have key := h.gauss_poisson hb a
  rw [neg_neg] at key
  rw [key]
  congr 1
  · rw [hm, show ((2 * m : ℕ) : ℂ) / 2 = (m : ℂ) by push_cast; ring, cpow_natCast]
    congr 1
    rw [div_eq_div_iff (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hπ I_ne_zero) hτ0)) hτ0]
    linear_combination (Real.pi * τ : ℂ) * I_sq
  · refine tsum_congr fun u ↦ ?_
    rw [h.qf_toR]
    congr 2
    have := I_ne_zero
    push_cast
    field_simp
    linear_combination (qz G u : ℂ) * I_sq

theorem theta_inversion {m : ℕ} (hm : Fintype.card ι = 2 * m) {τ : ℂ} (hτ : 0 < τ.im) :
    theta G τ = (I / τ) ^ m * theta G (-1 / τ) := by
  have := h.gauss_poisson' hm hτ 0
  simp_rw [zero_add, h.qf_toR] at this
  simp only [theta, eSum, one_mul, ofReal_intCast] at this ⊢
  rw [this]
  congr 2
  ext u
  simp [chr]

theorem shadow_eq {m : ℕ} (hm : Fintype.card ι = 2 * m) {c : ι → ℤ} (hc : IsCharVec G c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    shadow G c τ = (I / τ) ^ m * theta G (-1 / τ + 1) := by
  have := h.gauss_poisson' hm hτ fun i ↦ (c i : ℝ) / 2
  simp_rw [h.qf_half] at this
  simp only [shadow, theta, eSum, one_mul] at this ⊢
  rw [this]
  congr 2
  ext u
  rw [chr, ← Complex.exp_add]
  obtain ⟨n, hn⟩ := hc u
  have h1 : (∑ i, (((G *ᵥ u) i : ℤ) : ℂ) * (((c i : ℝ) / 2 : ℝ) : ℂ)) = (qz G u + 2 * n) / 2 := by
    have h2 : (((G *ᵥ u) ⬝ᵥ c : ℤ) : ℂ) = qz G u + 2 * n := by
      rw [show (G *ᵥ u) ⬝ᵥ c = qz G u + 2 * n by linarith]; push_cast; ring
    rw [← h2, dotProduct]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

theorem theta_add_two (τ : ℂ) : theta G (τ + 2) = theta G τ := by
  simp only [theta, eSum]
  refine tsum_congr fun u ↦ ?_
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨qz G u, by push_cast; ring⟩

theorem qz_pos {u : ι → ℤ} (hu : u ≠ 0) : 0 < qz G u := by
  refine lt_of_le_of_ne (h.qz_nonneg u) fun h0 ↦ hu ?_
  obtain ⟨ε, hε, hl⟩ := exists_qf_lower h.det_ne_zero
  have h2 := hl (toR u)
  rw [h.qf_toR, ← h0, Int.cast_zero] at h2
  have h3 : ‖toR u‖ = 0 := by
    have : ‖toR u‖ ^ 2 ≤ 0 := by nlinarith
    nlinarith [norm_nonneg (toR u)]
  ext i
  simpa [toR] using congrFun (norm_eq_zero.1 h3) i

/-- The theta series without its constant term. -/
theorem theta_eq_one_add {τ : ℂ} (hτ : 0 < τ.im) :
    theta G τ = 1 + eSum (fun u : ι → ℤ ↦ if u = 0 then 0 else 1)
      (fun u ↦ (qz G u : ℝ)) τ := by
  rw [theta, eSum, (h.admissible_theta.summable_term hτ).tsum_eq_add_tsum_ite 0, eSum]
  congr 1
  · simp [qz]
  · refine tsum_congr fun u ↦ ?_
    split_ifs <;> simp

theorem admissible_theta' :
    Admissible (fun u : ι → ℤ ↦ if u = 0 then 0 else 1) (fun u : ι → ℤ ↦ (qz G u : ℝ)) 1 where
  bound u := by split_ifs <;> simp
  nonneg := h.admissible_theta.nonneg
  summable := h.admissible_theta.summable

theorem lower_theta' (u : ι → ℤ) (hu : (if u = 0 then 0 else 1 : ℂ) ≠ 0) :
    (1 : ℝ) ≤ qz G u := by
  have : u ≠ 0 := by rintro rfl; simp at hu
  exact_mod_cast h.qz_pos this

end GramData

theorem im_add_one (τ : ℂ) : (τ + 1).im = τ.im := by simp

theorem im_neg_inv_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have h0 : τ ≠ 0 := by rintro rfl; simp at hτ
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hτ (Complex.normSq_pos.2 h0)

/-- The effect of `τ ↦ τ + 1` on the transform of a function invariant under `τ ↦ τ + 2` and
of weight `m` under inversion. -/
theorem shadow_step {D E : ℂ → ℂ} {m : ℕ} (hD2 : ∀ τ, D (τ + 2) = D τ)
    (hDS : ∀ τ : ℂ, 0 < τ.im → D τ = (I / τ) ^ m * D (-1 / τ))
    (hE : ∀ τ : ℂ, 0 < τ.im → E τ = (I / τ) ^ m * D (-1 / τ + 1)) {τ : ℂ} (hτ : 0 < τ.im) :
    E (τ + 1) = I ^ m * E τ := by
  have im1 := im_add_one
  have imS : ∀ τ : ℂ, 0 < τ.im → 0 < (-1 / τ).im := fun τ ↦ im_neg_inv_pos
  have hDS' : ∀ τ : ℂ, 0 < τ.im → D (-1 / τ) = (τ / I) ^ m * D τ := by
    intro τ hτ
    have h0 : τ ≠ 0 := by rintro rfl; simp at hτ
    rw [hDS τ hτ, ← mul_assoc, ← mul_pow]
    have : τ / I * (I / τ) = 1 := by have := I_ne_zero; field_simp
    rw [this, one_pow, one_mul]
  have h0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have hI := I_ne_zero
  have h1 : τ + 1 ≠ 0 := by
    intro h1; have := im1 τ; rw [h1] at this; simp at this; linarith
  have hτ1 : 0 < (τ + 1).im := by rwa [im1]
  have hz : 0 < (-1 / τ + 1).im := by rw [im1]; exact imS τ hτ
  have hz0 : -1 / τ + 1 ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hz1 : 0 < (-1 / τ - 1).im := by rw [Complex.sub_im, Complex.one_im, sub_zero]; exact imS τ hτ
  have hz10 : -1 / τ - 1 ≠ 0 := by intro h; rw [h] at hz1; simp at hz1
  rw [hE _ hτ1, hE τ hτ]
  have e1 : -1 / (τ + 1) + 1 = -1 / (-1 / τ - 1) := by
    have : -1 - τ ≠ 0 := by intro h; apply h1; linear_combination -h
    field_simp
    ring
  have e2 : D (-1 / τ + 1) = D (-1 / τ - 1) := by
    rw [← hD2 (-1 / τ - 1)]; congr 1; ring
  rw [e1, hDS' _ hz1, e2, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
  congr 2
  field_simp
  linear_combination (-1 - τ) * I_sq

/-- Comparison of two theta series when all characteristic vectors are long. -/
theorem theta_eq_theta {G G' : Matrix ι ι ℤ} {S S' : Matrix ι ι ℝ} (h : GramData G S)
    (h' : GramData G' S') {m : ℕ} (hm : Fintype.card ι = 2 * m) {c c' : ι → ℤ}
    (hc : IsCharVec G c) (hc' : IsCharVec G' c')
    (hmin : ∀ k, (2 * m : ℤ) ≤ qz G (c + 2 • k)) (hmin' : ∀ k, (2 * m : ℤ) ≤ qz G' (c' + 2 • k))
    {τ : ℂ} (hτ : 0 < τ.im) : theta G τ = theta G' τ := by
  let D : ℂ → ℂ := fun τ ↦ theta G τ - theta G' τ
  let E : ℂ → ℂ := fun τ ↦ shadow G c τ - shadow G' c' τ
  have im1 := im_add_one
  have imS : ∀ τ : ℂ, 0 < τ.im → 0 < (-1 / τ).im := fun τ ↦ im_neg_inv_pos
  have hD2 : ∀ τ, D (τ + 2) = D τ := by
    intro τ; simp only [D, h.theta_add_two, h'.theta_add_two]
  have hDS : ∀ τ : ℂ, 0 < τ.im → D τ = (I / τ) ^ m * D (-1 / τ) := by
    intro τ hτ
    simp only [D]
    rw [h.theta_inversion hm hτ, h'.theta_inversion hm hτ]; ring
  have hE : ∀ τ : ℂ, 0 < τ.im → E τ = (I / τ) ^ m * D (-1 / τ + 1) := by
    intro τ hτ
    simp only [D, E]
    rw [h.shadow_eq hm hc hτ, h'.shadow_eq hm hc' hτ]; ring
  have hDd : ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ D τ := fun τ hτ ↦
    (h.admissible_theta.differentiableAt hτ).sub (h'.admissible_theta.differentiableAt hτ)
  have hEd : ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ E τ := fun τ hτ ↦
    ((h.admissible_shadow c).differentiableAt hτ).sub
      ((h'.admissible_shadow c').differentiableAt hτ)
  have hD1d : ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ (fun τ ↦ D (τ + 1)) τ := by
    intro τ hτ
    have h1 : DifferentiableAt ℂ D (τ + 1) := hDd _ (by rwa [im1])
    exact DifferentiableAt.comp (f := fun z : ℂ ↦ z + 1) τ h1 (by fun_prop)
  -- transformation of the three pieces
  have hDS' : ∀ τ : ℂ, 0 < τ.im → D (-1 / τ) = (τ / I) ^ m * D τ := by
    intro τ hτ
    have h0 : τ ≠ 0 := by rintro rfl; simp at hτ
    rw [hDS τ hτ, ← mul_assoc, ← mul_pow]
    have : τ / I * (I / τ) = 1 := by have := I_ne_zero; field_simp
    rw [this, one_pow, one_mul]
  have hES : ∀ τ : ℂ, 0 < τ.im → D (-1 / τ + 1) = (τ / I) ^ m * E τ := by
    intro τ hτ
    have h0 : τ ≠ 0 := by rintro rfl; simp at hτ
    rw [hE τ hτ, ← mul_assoc, ← mul_pow]
    have : τ / I * (I / τ) = 1 := by have := I_ne_zero; field_simp
    rw [this, one_pow, one_mul]
  have hE' : ∀ τ : ℂ, 0 < τ.im → E (-1 / τ) = (τ / I) ^ m * D (τ + 1) := by
    intro τ hτ
    have h0 : τ ≠ 0 := by rintro rfl; simp at hτ
    have hI := I_ne_zero
    rw [hE _ (imS τ hτ)]
    have e1 : -1 / (-1 / τ) = τ := by field_simp
    have e2 : I / (-1 / τ) = τ / I := by field_simp; linear_combination (-1 : ℂ) * I_sq
    rw [e1, e2]
  have hET : ∀ τ : ℂ, 0 < τ.im → E (τ + 1) = I ^ m * E τ :=
    fun τ hτ ↦ shadow_step hD2 hDS hE hτ
  let P : ℂ → ℂ := fun τ ↦ (D τ * D (τ + 1) * E τ) ^ 4
  have hPT : ∀ τ : ℂ, 0 < τ.im → P (τ + 1) = P τ := by
    intro τ hτ
    simp only [P]
    rw [hET τ hτ, show τ + 1 + 1 = τ + 2 by ring, hD2]
    have : (I ^ m) ^ 4 = 1 := by rw [← pow_mul, mul_comm, pow_mul, I_pow_four, one_pow]
    linear_combination (D τ * D (τ + 1) * E τ) ^ 4 * this
  have hPS : ∀ τ : ℂ, 0 < τ.im → P (-1 / τ) = τ ^ (12 * m) * P τ := by
    intro τ hτ
    simp only [P]
    rw [hDS' τ hτ, hES τ hτ, hE' τ hτ]
    have e1 : ((τ / I) ^ m) ^ 12 = τ ^ (12 * m) := by
      rw [← pow_mul, mul_comm m 12, div_pow, pow_mul I, show I ^ 12 = (I ^ 4) ^ 3 by rw [← pow_mul],
        I_pow_four, one_pow, one_pow, div_one]
    rw [← e1]; ring
  obtain ⟨C₁, hC₁⟩ : ∃ C : ℝ, ∀ τ : ℂ, 1 ≤ τ.im → ‖D τ‖ ≤ C * Real.exp (-(Real.pi * τ.im)) := by
    obtain ⟨K, hK⟩ := h.admissible_theta'.exists_norm_le h.lower_theta'
    obtain ⟨K', hK'⟩ := h'.admissible_theta'.exists_norm_le h'.lower_theta'
    refine ⟨K + K', fun τ hτ ↦ ?_⟩
    have hτ' : 0 < τ.im := by linarith
    have b1 := hK τ hτ
    have b2 := hK' τ hτ
    have e : D τ = eSum (fun u : ι → ℤ ↦ if u = 0 then 0 else 1) (fun u ↦ (qz G u : ℝ)) τ -
        eSum (fun u : ι → ℤ ↦ if u = 0 then 0 else 1) (fun u ↦ (qz G' u : ℝ)) τ := by
      simp only [D]
      rw [h.theta_eq_one_add hτ', h'.theta_eq_one_add hτ']; ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
    rw [← add_mul, mul_one]
  obtain ⟨C₂, hC₂⟩ : ∃ C : ℝ, ∀ τ : ℂ, 1 ≤ τ.im →
      ‖E τ‖ ≤ C * Real.exp (-(Real.pi * (m / 2) * τ.im)) := by
    have low : ∀ (x : ℤ), (2 * m : ℤ) ≤ x → (m / 2 : ℝ) ≤ (x : ℝ) / 4 := by
      intro x hx
      have : (2 * m : ℝ) ≤ x := by exact_mod_cast hx
      linarith
    obtain ⟨K, hK⟩ := (h.admissible_shadow c).exists_norm_le (r := m / 2)
      (fun u _ ↦ low _ (hmin u))
    obtain ⟨K', hK'⟩ := (h'.admissible_shadow c').exists_norm_le (r := m / 2)
      (fun u _ ↦ low _ (hmin' u))
    refine ⟨K + K', fun τ hτ ↦ ?_⟩
    have b1 := hK τ hτ
    have b2 := hK' τ hτ
    refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
    rw [← add_mul]
  have hPbd : ∀ τ : ℂ, 1 ≤ τ.im →
      ‖P τ‖ ≤ (C₁ * C₁ * C₂) ^ 4 * Real.exp (-(2 * Real.pi * m + Real.pi) * τ.im) := by
    intro τ hτ
    have b1 := hC₁ τ hτ
    have b2 := hC₁ (τ + 1) (by rwa [im1])
    have b3 := hC₂ τ hτ
    rw [im1] at b2
    simp only [P]
    rw [norm_pow, norm_mul, norm_mul]
    have b4 : ‖D τ‖ * ‖D (τ + 1)‖ * ‖E τ‖ ≤ (C₁ * Real.exp (-(Real.pi * τ.im))) *
        (C₁ * Real.exp (-(Real.pi * τ.im))) * (C₂ * Real.exp (-(Real.pi * (m / 2) * τ.im))) := by
      have n1 := (norm_nonneg _).trans b1
      gcongr
    refine (pow_le_pow_left₀ (by positivity) b4 4).trans ?_
    have e1 : ((C₁ * Real.exp (-(Real.pi * τ.im))) *
        (C₁ * Real.exp (-(Real.pi * τ.im))) * (C₂ * Real.exp (-(Real.pi * (m / 2) * τ.im)))) ^ 4 =
        (C₁ * C₁ * C₂) ^ 4 * Real.exp (-(Real.pi * (8 + 2 * m) * τ.im)) := by
      have : Real.exp (-(Real.pi * (8 + 2 * m) * τ.im)) = (Real.exp (-(Real.pi * τ.im)) *
          Real.exp (-(Real.pi * τ.im)) * Real.exp (-(Real.pi * (m / 2) * τ.im))) ^ 4 := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      rw [this]; ring
    rw [e1]
    have hp := Real.pi_pos
    have : 0 ≤ Real.pi * τ.im := by positivity
    gcongr
    nlinarith
  have hP0 := levelOne_eq_zero (P := P) (m := m)
    (fun τ hτ ↦ ((hDd τ hτ).mul (hD1d τ hτ)).mul (hEd τ hτ) |>.pow 4) hPT hPS hPbd
  let U : Set ℂ := {z | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have an : ∀ f : ℂ → ℂ, (∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ f τ) → AnalyticOnNhd ℂ f U :=
    fun f hf ↦ DifferentiableOn.analyticOnNhd (fun z hz ↦ (hf z hz).differentiableWithinAt) hUo
  have hprod : ∀ τ ∈ U, (D τ * D (τ + 1)) * E τ = 0 := fun τ hτ ↦
    pow_eq_zero_iff (by norm_num : 4 ≠ 0) |>.1 (hP0 τ hτ)
  have hD0 : ∀ τ ∈ U, D τ = 0 := by
    rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero
      (an _ fun τ hτ ↦ (hDd τ hτ).mul (hD1d τ hτ)) (an _ hEd) hprod hUc with h1 | h1
    · rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (an _ hDd) (an _ hD1d) h1 hUc
        with h2 | h2
      · exact h2
      · intro τ hτ
        have hτ' : 0 < τ.im := hτ
        have := h2 (τ - 1) (by change 0 < (τ - 1).im; simpa using hτ')
        simpa using this
    · intro τ hτ
      have hτ1 : 0 < (τ + 1).im := by rw [im1]; exact hτ
      have h3 := hES (-1 / (τ + 1)) (imS _ hτ1)
      have hne : τ + 1 ≠ 0 := by intro h; rw [h] at hτ1; simp at hτ1
      rw [h1 _ (imS _ hτ1), mul_zero] at h3
      have e1 : -1 / (-1 / (τ + 1)) + 1 = τ + 2 := by field_simp; ring
      rwa [e1, hD2] at h3
  exact sub_eq_zero.1 (hD0 τ hτ)

/-- Lattices with equal theta series have equally many vectors of squared length one. -/
theorem tsum_indicator_eq {G G' : Matrix ι ι ℤ} {S S' : Matrix ι ι ℝ} (h : GramData G S)
    (h' : GramData G' S') (heq : ∀ τ : ℂ, 0 < τ.im → theta G τ = theta G' τ) :
    (∑' u : ι → ℤ, if qz G u = 1 then (1 : ℂ) else 0) =
      ∑' u : ι → ℤ, if qz G' u = 1 then (1 : ℂ) else 0 := by
  have t1 := h.admissible_theta'.tendsto h.lower_theta'
  have t2 := h'.admissible_theta'.tendsto h'.lower_theta'
  have e : ∀ {G : Matrix ι ι ℤ}, (∑' u : ι → ℤ, if (qz G u : ℝ) = 1 then
      (if u = 0 then (0 : ℂ) else 1) else 0) = ∑' u : ι → ℤ, if qz G u = 1 then (1 : ℂ) else 0 := by
    intro G
    refine tsum_congr fun u ↦ ?_
    by_cases hu : u = 0
    · subst hu; simp [qz]
    · simp [hu]
  rw [e] at t1 t2
  refine tendsto_nhds_unique_of_eventuallyEq t1 t2 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have him : 0 < ((y : ℂ) * I).im := by simpa using hy
  have := heq _ him
  rw [h.theta_eq_one_add him, h'.theta_eq_one_add him] at this
  rw [add_left_cancel this]

/-- The squared length of a characteristic vector is congruent to the rank modulo eight. -/
theorem GramData.norm_congr {G : Matrix ι ι ℤ} {S : Matrix ι ι ℝ} (h : GramData G S) {m : ℕ}
    (hm : Fintype.card ι = 2 * m) {c : ι → ℤ} (hc : IsCharVec G c) (k : ι → ℤ) :
    (8 : ℤ) ∣ qz G (c + 2 • k) - 2 * m := by
  let q : (ι → ℤ) → ℝ := fun k ↦ (qz G (c + 2 • k) : ℝ) / 4
  let ε : (ι → ℤ) → ℂ := fun k ↦ cexp (Real.pi * I * q k) - I ^ m
  have hε : ∀ k, ε k = 0 ↔ (8 : ℤ) ∣ qz G (c + 2 • k) - 2 * m := by
    intro k
    have hI : I ^ m = cexp (Real.pi * I * (m / 2)) := by
      conv_lhs => rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_nat_mul]
      congr 1; ring
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hI0 := I_ne_zero
    simp only [ε, q]
    rw [sub_eq_zero, hI, Complex.exp_eq_exp_iff_exists_int]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h1 : (Real.pi * I : ℂ) * (qz G (c + 2 • k)) = (Real.pi * I) * (2 * m + 8 * n) := by
        push_cast at hn
        linear_combination 4 * hn
      have h2 := mul_left_cancel₀ (mul_ne_zero hπ hI0) h1
      have h3 : qz G (c + 2 • k) = 2 * m + 8 * n := by exact_mod_cast h2
      linarith
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h3 : qz G (c + 2 • k) = 2 * m + 8 * n := by linarith
      rw [h3]; push_cast; ring
  have adm : Admissible ε q 2 :=
    { bound := fun u ↦ by
        refine (norm_sub_le _ _).trans ?_
        have h1 : ‖cexp (Real.pi * I * q u)‖ = 1 := by
          rw [show (Real.pi * I * q u : ℂ) = ((Real.pi * q u : ℝ) : ℂ) * I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [h1, norm_pow, Complex.norm_I, one_pow]; norm_num
      nonneg := (h.admissible_shadow c).nonneg
      summable := (h.admissible_shadow c).summable }
  have hzero : ∀ τ : ℂ, 0 < τ.im → eSum ε q τ = 0 := by
    intro τ hτ
    have h1 := shadow_step (D := theta G) (E := shadow G c) h.theta_add_two
      (fun τ hτ ↦ h.theta_inversion hm hτ) (fun τ hτ ↦ h.shadow_eq hm hc hτ) hτ
    have s1 := (h.admissible_shadow c).summable_term hτ
    have s2 := (h.admissible_shadow c).summable_term (τ := τ + 1) (by rwa [im_add_one])
    rw [← sub_eq_zero, shadow, eSum, eSum, ← tsum_mul_left, ← s2.tsum_sub (s1.mul_left _)] at h1
    rw [eSum, ← h1]
    refine tsum_congr fun u ↦ ?_
    simp only [ε, q]
    rw [mul_add, add_mul, mul_one, Complex.exp_add]; ring
  by_contra hcon
  obtain ⟨k₀, hk₀, hmin⟩ : ∃ k₀, ε k₀ ≠ 0 ∧ ∀ u, ε u ≠ 0 → q k₀ ≤ q u := by
    let B : Set ℕ := {n | ∃ k, ε k ≠ 0 ∧ (qz G (c + 2 • k)).toNat = n}
    have hB : B.Nonempty := ⟨_, k, fun h0 ↦ hcon ((hε k).1 h0), rfl⟩
    obtain ⟨k₀, hk₀, hn⟩ := Nat.sInf_mem hB
    refine ⟨k₀, hk₀, fun u hu ↦ ?_⟩
    have h1 : sInf B ≤ (qz G (c + 2 • u)).toNat := Nat.sInf_le ⟨u, hu, rfl⟩
    rw [← hn] at h1
    have h2 := h.qz_nonneg (c + 2 • u)
    have h3 := h.qz_nonneg (c + 2 • k₀)
    have h4 : qz G (c + 2 • k₀) ≤ qz G (c + 2 • u) := by omega
    have h5 : (qz G (c + 2 • k₀) : ℝ) ≤ qz G (c + 2 • u) := by exact_mod_cast h4
    simp only [q]; linarith
  have t := adm.tendsto hmin
  have t0 : Tendsto (fun y : ℝ ↦ (Real.exp (Real.pi * q k₀ * y) : ℂ) * eSum ε q (y * I)) atTop
      (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [hzero _ (by simpa using hy), mul_zero]
  have h1 := tendsto_nhds_unique t t0
  have h2 : ∀ u, (if q u = q k₀ then ε u else 0) = ε k₀ * (if q u = q k₀ then 1 else 0) := by
    intro u
    by_cases hu : q u = q k₀
    · simp [hu, ε]
    · simp [hu]
  simp_rw [h2] at h1
  rw [tsum_mul_left] at h1
  have h3 := (mul_eq_zero.1 h1).resolve_left hk₀
  have h4 : Summable fun u ↦ if q u = q k₀ then (1 : ℝ) else 0 := by
    refine Summable.of_nonneg_of_le (fun u ↦ by split_ifs <;> norm_num) (fun u ↦ ?_)
      ((adm.summable 1 one_pos).mul_left (Real.exp (q k₀)))
    split_ifs with hu
    · rw [hu, ← Real.exp_add]; simp
    · positivity
  have h5 : (1 : ℝ) ≤ ∑' u, if q u = q k₀ then (1 : ℝ) else 0 := by
    have := h4.le_tsum k₀ fun u _ ↦ by split_ifs <;> norm_num
    simpa using this
  have h6 : ((∑' u, if q u = q k₀ then (1 : ℝ) else 0 : ℝ) : ℂ) = 0 := by
    rw [← h3, Complex.ofReal_tsum]
    refine tsum_congr fun u ↦ ?_
    split_ifs <;> simp
  rw [Complex.ofReal_eq_zero] at h6
  linarith

end Theta

end QuinticSquares
