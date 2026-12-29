import Conjectures.ErdosContinuumLemniscateArea.Energy

/-!
# Truncated logarithms as test functions

For a smooth potential `F ≥ 0` we bound integrals against its Laplacian over a disc of radius `d`
by `d⁻²` times an integral of `F` over the disc of radius `2 d`. The test function is a smooth
cutoff of `½ log (4 / (s + η))` with `s = |z - a|² / d²`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate

namespace ErdosContinuumLemniscateArea

noncomputable section

lemma hasDerivAt_dstep (t : ℝ) : HasDerivAt (deriv step) (deriv (deriv step) t) t :=
  ((contDiff_step.differentiable_deriv_two) t).hasDerivAt

lemma continuous_ddstep : Continuous (deriv (deriv step)) := by
  have h : ContDiff ℝ 1 (deriv step) := by
    have := (contDiff_succ_iff_deriv (n := 1) (f := step)).1
      (by simpa [one_add_one_eq_two] using contDiff_step)
    exact this.2.2
  exact h.continuous_deriv (by norm_num)

lemma ddstep_eq_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) : deriv (deriv step) t = 0 := by
  have : deriv step =ᶠ[𝓝 t] fun _ => 0 := by
    rcases ht with ht | ht
    · filter_upwards [Iio_mem_nhds ht] with s hs using deriv_step_eq_zero (Or.inl (le_of_lt hs))
    · filter_upwards [Ioi_mem_nhds ht] with s hs using deriv_step_eq_zero (Or.inr (le_of_lt hs))
  rw [this.deriv_eq, deriv_const]

lemma exists_step_bounds : ∃ B : ℝ, 0 < B ∧ ∀ t, |deriv step t| ≤ B ∧ |deriv (deriv step) t| ≤ B := by
  obtain ⟨B₁, hB₁, h₁⟩ := exists_step_bound
  obtain ⟨B₂, h₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_ddstep.continuousOn
  refine ⟨B₁ + |B₂|, by positivity, fun t => ⟨(h₁ t).trans (by linarith [abs_nonneg B₂]), ?_⟩⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (h₂ t ht).trans (by linarith [le_abs_self B₂])
  · rw [ddstep_eq_zero, abs_zero]
    · positivity
    · rw [mem_Icc, not_and_or, not_le, not_le] at ht; exact ht

/-- The radial profile of the test function, with two derivatives. -/
def tl (η s : ℝ) : ℝ := (Real.log 4 - Real.log (s + η)) / 2

def tp (η s : ℝ) : ℝ := (1 - step (s - 1)) * tl η s

def tp₁ (η s : ℝ) : ℝ := -deriv step (s - 1) * tl η s - (1 - step (s - 1)) / (2 * (s + η))

def tp₂ (η s : ℝ) : ℝ := -deriv (deriv step) (s - 1) * tl η s +
  deriv step (s - 1) / (s + η) + (1 - step (s - 1)) / (2 * (s + η) ^ 2)

variable {η s : ℝ}

lemma hasDerivAt_tl (h : 0 < s + η) : HasDerivAt (tl η) (-(1 / (2 * (s + η)))) s := by
  have h1 := ((((hasDerivAt_id s).add_const η).log h.ne').const_sub (Real.log 4)).div_const 2
  refine h1.congr_deriv ?_
  simp only [id]; field_simp

lemma hasDerivAt_tp (h : 0 < s + η) : HasDerivAt (tp η) (tp₁ η s) s := by
  have h1 := (((hasDerivAt_step (s - 1)).comp s ((hasDerivAt_id s).sub_const 1)).const_sub 1).mul
    (hasDerivAt_tl h)
  refine h1.congr_deriv ?_
  simp only [tp₁, Function.comp_apply, id]; ring

lemma hasDerivAt_tp₁ (h : 0 < s + η) : HasDerivAt (tp₁ η) (tp₂ η s) s := by
  have h2 := ((hasDerivAt_dstep (s - 1)).comp s ((hasDerivAt_id s).sub_const 1)).neg.mul
    (hasDerivAt_tl h)
  have h3 := (((hasDerivAt_step (s - 1)).comp s ((hasDerivAt_id s).sub_const 1)).const_sub 1).div
    (((hasDerivAt_id s).add_const η).const_mul 2) (by simpa using h.ne')
  refine (h2.sub h3).congr_deriv ?_
  simp only [tp₂, Function.comp_apply, id, Pi.neg_apply]
  field_simp
  ring

/-- The Laplacian of the profile, up to a factor. -/
def tv (η s : ℝ) : ℝ := tp₁ η s + s * tp₂ η s

lemma tl_bounds (h1 : 1 ≤ s + η) (h2 : s + η ≤ 3) : 0 ≤ tl η s ∧ tl η s ≤ 1 := by
  have h3 : Real.log (s + η) ≤ Real.log 4 := Real.log_le_log (by linarith) (by linarith)
  have h4 : 0 ≤ Real.log (s + η) := Real.log_nonneg h1
  have h5 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  unfold tl; constructor <;> linarith

lemma tv_eq_zero (hs : 2 < s) : tv η s = 0 := by
  simp [tv, tp₁, tp₂, step_one (show (1 : ℝ) ≤ s - 1 by linarith),
    deriv_step_eq_zero (Or.inr (show (1 : ℝ) ≤ s - 1 by linarith)),
    ddstep_eq_zero (Or.inr (show (1 : ℝ) < s - 1 by linarith))]

lemma tv_inner (hs0 : 0 ≤ s) (hs : s < 1) (hη : 0 < η) : tv η s = -(η / (2 * (s + η) ^ 2)) := by
  have h : 0 < s + η := by linarith
  simp only [tv, tp₁, tp₂, step_zero (show s - 1 ≤ 0 by linarith),
    deriv_step_eq_zero (Or.inl (show s - 1 ≤ 0 by linarith)),
    ddstep_eq_zero (Or.inl (show s - 1 < 0 by linarith))]
  field_simp
  ring

lemma tv_middle {B : ℝ} (hB : ∀ t, |deriv step t| ≤ B ∧ |deriv (deriv step) t| ≤ B)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hη : 0 < η) (hη1 : η ≤ 1) : |tv η s| ≤ 5 * B + 2 := by
  have h1 : 1 ≤ s + η := by linarith
  have h0 : 0 < s + η := by linarith
  obtain ⟨l0, l1⟩ := tl_bounds h1 (by linarith)
  obtain ⟨b1, b2⟩ := hB (s - 1)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans b1
  have c0 := step_nonneg (s - 1)
  have c1 := step_le_one (s - 1)
  have i1 : (1 - step (s - 1)) / (2 * (s + η)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have i1' : 0 ≤ (1 - step (s - 1)) / (2 * (s + η)) := div_nonneg (by linarith) (by positivity)
  have i2 : (1 - step (s - 1)) / (2 * (s + η) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have i2' : 0 ≤ (1 - step (s - 1)) / (2 * (s + η) ^ 2) := div_nonneg (by linarith) (by positivity)
  have j1 : |deriv step (s - 1) * tl η s| ≤ B := by
    rw [abs_mul, abs_of_nonneg l0]
    calc _ ≤ B * 1 := by gcongr
      _ = B := mul_one B
  have j2 : |deriv (deriv step) (s - 1) * tl η s| ≤ B := by
    rw [abs_mul, abs_of_nonneg l0]
    calc _ ≤ B * 1 := by gcongr
      _ = B := mul_one B
  have j3 : |deriv step (s - 1) / (s + η)| ≤ B := by
    rw [abs_div, abs_of_pos h0]; exact (div_le_self (abs_nonneg _) h1).trans b1
  have k1 : |tp₁ η s| ≤ B + 1 / 2 := by
    rw [abs_le] at j1 ⊢; unfold tp₁; constructor <;> linarith [j1.1, j1.2]
  have k2 : |tp₂ η s| ≤ 2 * B + 1 / 2 := by
    rw [abs_le] at j2 j3 ⊢; unfold tp₂; constructor <;> linarith [j2.1, j2.2, j3.1, j3.2]
  calc |tv η s| ≤ |tp₁ η s| + s * |tp₂ η s| := by
        unfold tv
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (show 0 ≤ s by linarith)]
    _ ≤ (B + 1 / 2) + 2 * (2 * B + 1 / 2) := by gcongr
    _ ≤ _ := by linarith

lemma tp_nonneg (hs0 : 0 ≤ s) (hη : 0 < η) (hη1 : η ≤ 1) : 0 ≤ tp η s := by
  by_cases h : 2 ≤ s
  · rw [tp, step_one (by linarith)]; simp
  · push Not at h
    refine mul_nonneg (sub_nonneg.2 (step_le_one _)) ?_
    have : Real.log (s + η) ≤ Real.log 4 := Real.log_le_log (by linarith) (by linarith)
    unfold tl; linarith

lemma tp_inner (hs : s ≤ 1) : tp η s = tl η s := by
  rw [tp, step_zero (by linarith)]; ring

/-! ### The test function on the plane -/

def tfun (a : ℂ) (d η : ℝ) (z : ℂ) : ℝ := tp η (‖z - a‖ ^ 2 / d ^ 2)

def dtfun (a : ℂ) (d η : ℝ) (z : ℂ) : ℂ :=
  ((tp₁ η (‖z - a‖ ^ 2 / d ^ 2) / d ^ 2 : ℝ) : ℂ) * conj (z - a)

def vtfun (a : ℂ) (d η : ℝ) (z : ℂ) : ℝ := tv η (‖z - a‖ ^ 2 / d ^ 2) / d ^ 2

variable {a : ℂ} {d : ℝ}

lemma contDiffAt_step (t : ℝ) : ContDiffAt ℝ 1 step t :=
  (contDiff_step.of_le (by norm_num)).contDiffAt

lemma contDiff_dstep : ContDiff ℝ 1 (deriv step) := contDiff_one_iff_deriv.2
  ⟨fun t => (hasDerivAt_dstep t).differentiableAt, continuous_ddstep⟩

lemma contDiffAt_tl (h : 0 < s + η) : ContDiffAt ℝ 1 (tl η) s :=
  (contDiffAt_const.sub ((contDiffAt_id.add contDiffAt_const).log h.ne')).div_const 2

lemma smoothPot_tfun (hd : 0 < d) (hη : 0 < η) :
    SmoothPot (tfun a d η) (dtfun a d η) (vtfun a d η) := by
  have hpos : ∀ z : ℂ, 0 < ‖z - a‖ ^ 2 / d ^ 2 + η := fun z => by positivity
  have hsh : ∀ z : ℂ, HasWirt (fun w => w - a) 1 0 z := fun z =>
    ((hasWirt_id z).sub (hasWirt_const a z)).congr_vals (by simp) (by simp)
  have hsq : ∀ z : ℂ, HasWirt (fun w => ((‖w - a‖ ^ 2 / d ^ 2 : ℝ) : ℂ))
      (((1 / d ^ 2 : ℝ) : ℂ) * conj (z - a)) (((1 / d ^ 2 : ℝ) : ℂ) * (z - a)) z := fun z => by
    refine (((hsh z).sq_norm.const_mul ((1 / d ^ 2 : ℝ) : ℂ)).congr
      (Eventually.of_forall fun w => ?_)).congr_vals ?_ ?_
    · push_cast; ring
    · simp
    · simp
  have hcq : ∀ z : ℂ, ContDiffAt ℝ 1 (fun w : ℂ => ‖w - a‖ ^ 2 / d ^ 2) z := fun z =>
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt.div_const _
  have hcs : ∀ s : ℝ, ContDiffAt ℝ 1 (fun s : ℝ => step (s - 1)) s := fun s =>
    (contDiffAt_step (s - 1)).comp s (contDiffAt_id.sub contDiffAt_const)
  have hcd : ∀ s : ℝ, ContDiffAt ℝ 1 (fun s : ℝ => deriv step (s - 1)) s := fun s =>
    contDiff_dstep.contDiffAt.comp s (contDiffAt_id.sub contDiffAt_const)
  have hnz : ∀ s : ℝ, 0 < s + η → (2 : ℝ) * (s + η) ≠ 0 := fun s h => by positivity
  constructor
  · intro z
    refine ((hsq z).real_comp (hasDerivAt_tp (hpos z))).congr_vals ?_ ?_
    · simp only [dtfun]; push_cast; ring
    · simp only [dtfun, map_mul, Complex.conj_ofReal, Complex.conj_conj]; push_cast; ring
  · intro z
    refine ⟨_, (((hsq z).real_comp (hasDerivAt_tp₁ (hpos z))).mul
      ((hsh z).conj.const_mul ((1 / d ^ 2 : ℝ) : ℂ))).congr
        (Eventually.of_forall fun w => ?_) |>.congr_vals rfl ?_⟩
    · simp only [dtfun]; push_cast; ring
    · have e : ((‖z - a‖ : ℝ) : ℂ) ^ 2 = (z - a) * conj (z - a) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      simp only [vtfun, tv, map_one]
      push_cast
      rw [e]; ring
  · rw [contDiff_iff_contDiffAt]
    intro z
    exact ((contDiffAt_const.sub (hcs _)).mul (contDiffAt_tl (hpos z))).comp z (hcq z)
  · rw [contDiff_iff_contDiffAt]
    intro z
    have h1 : ContDiffAt ℝ 1 (tp₁ η) (‖z - a‖ ^ 2 / d ^ 2) :=
      ((hcd _).neg.mul (contDiffAt_tl (hpos z))).sub ((contDiffAt_const.sub (hcs _)).div
        (contDiffAt_const.mul (contDiffAt_id.add contDiffAt_const)) (hnz _ (hpos z)))
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z ((h1.comp z (hcq z)).div_const _)).mul
      (Complex.conjCLE.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
  · have hq : Continuous fun z : ℂ => ‖z - a‖ ^ 2 / d ^ 2 := by fun_prop
    have h1 : Continuous fun z : ℂ => step (‖z - a‖ ^ 2 / d ^ 2 - 1) :=
      contDiff_step.continuous.comp (hq.sub continuous_const)
    have h2 : Continuous fun z : ℂ => deriv step (‖z - a‖ ^ 2 / d ^ 2 - 1) :=
      continuous_deriv_step.comp (hq.sub continuous_const)
    have h3 : Continuous fun z : ℂ => deriv (deriv step) (‖z - a‖ ^ 2 / d ^ 2 - 1) :=
      continuous_ddstep.comp (hq.sub continuous_const)
    have h4 : Continuous fun z : ℂ => tl η (‖z - a‖ ^ 2 / d ^ 2) :=
      (continuous_const.sub ((hq.add continuous_const).log fun z => (hpos z).ne')).div_const 2
    have h5 : Continuous fun z : ℂ => ‖z - a‖ ^ 2 / d ^ 2 + η := hq.add continuous_const
    unfold vtfun tv tp₁ tp₂
    refine ((((h2.neg.mul h4).sub ((continuous_const.sub h1).div (continuous_const.mul h5)
      fun z => hnz _ (hpos z)))).add (hq.mul (((h3.neg.mul h4).add (h2.div h5
      fun z => (hpos z).ne')).add ((continuous_const.sub h1).div (continuous_const.mul (h5.pow 2))
      fun z => ?_)))).div_const _
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (hpos z).ne')
  · refine HasCompactSupport.intro (isCompact_closedBall a (2 * d)) fun z hz => ?_
    have hz' : 2 * d < ‖z - a‖ := by rw [← dist_eq_norm]; simpa using hz
    rw [vtfun, tv_eq_zero, zero_div]
    rw [lt_div_iff₀ (by positivity)]; nlinarith

lemma far_of_not_mem (hd : 0 < d) {z : ℂ} (hz : z ∉ ball a (2 * d)) : 2 < ‖z - a‖ ^ 2 / d ^ 2 := by
  have hz' : 2 * d ≤ ‖z - a‖ := by rw [← dist_eq_norm]; simpa using hz
  rw [lt_div_iff₀ (by positivity)]; nlinarith [pow_pos hd 2]

lemma tfun_eq_zero (hd : 0 < d) {z : ℂ} (hz : z ∉ ball a (2 * d)) :
    tfun a d η z = 0 ∧ dtfun a d η z = 0 ∧ vtfun a d η z = 0 := by
  have h := far_of_not_mem hd hz
  refine ⟨?_, ?_, by rw [vtfun, tv_eq_zero h, zero_div]⟩
  · rw [tfun, tp, step_one (by linarith)]; simp
  · rw [dtfun, tp₁, step_one (by linarith), deriv_step_eq_zero (Or.inr (by linarith))]; simp

variable {F : ℂ → ℝ} {dF : ℂ → ℂ} {w : ℂ → ℝ}

/-- Green's identity with the test function. A constant `c` may be subtracted from `F`. -/
lemma integral_test (h : SmoothPot F dF w) (hd : 0 < d) (hη : 0 < η) (c : ℝ) :
    ∫ z, tfun a d η z * w z = ∫ z, (F z - c) * vtfun a d η z := by
  have ht := smoothPot_tfun (a := a) hd hη
  have hcs : ∀ g : ℂ → ℝ, HasCompactSupport fun z => tfun a d η z * g z := fun g =>
    HasCompactSupport.intro (isCompact_closedBall a (2 * d)) fun z hz => by
      rw [(tfun_eq_zero hd fun h => hz (ball_subset_closedBall h)).1, zero_mul]
  have hi1 : Integrable fun z => tfun a d η z * w z :=
    (ht.smooth.continuous.mul h.cont).integrable_of_hasCompactSupport (hcs w)
  have hi2 : Integrable fun z => (F z - c) * vtfun a d η z :=
    ((h.smooth.continuous.sub continuous_const).mul ht.cont).integrable_of_hasCompactSupport
      ht.supp.mul_left
  have hw : ∀ z, ∃ A B, HasWirt (fun z => tfun a d η z * conj (dF z) -
      ((F z - c : ℝ) : ℂ) * conj (dtfun a d η z)) A B z ∧
      A.re = tfun a d η z * w z - (F z - c) * vtfun a d η z := by
    intro z
    obtain ⟨b₁, hb₁⟩ := h.wirt' z
    obtain ⟨b₂, hb₂⟩ := ht.wirt' z
    have h0 : HasWirt (fun u => ((F u - c : ℝ) : ℂ)) (dF z) (conj (dF z)) z :=
      (((h.wirt z).sub (hasWirt_const (c : ℂ) z)).congr
        (Eventually.of_forall fun u => by push_cast; rfl)).congr_vals (by simp) (by simp)
    refine ⟨_, _, ((ht.wirt z).mul hb₁.conj).sub (h0.mul hb₂.conj), ?_⟩
    simp; ring
  choose A B hAB hre using hw
  have h1 := integral_div_eq_zero (((contDiff_ofReal ht.smooth).mul (contDiff_conj h.smooth')).sub
    ((contDiff_ofReal (h.smooth.sub contDiff_const)).mul (contDiff_conj ht.smooth')))
    (HasCompactSupport.intro (isCompact_closedBall a (2 * d)) fun z hz => by
      obtain ⟨e1, e2, -⟩ := tfun_eq_zero (η := η) hd fun h => hz (ball_subset_closedBall h)
      simp [e1, e2]) hAB
  simp only [hre] at h1
  rw [integral_const_mul, integral_sub hi1 hi2] at h1
  linarith

/-- The mass of a disc. -/
theorem mass_le (h : SmoothPot F dF w) (hw : ∀ z, 0 ≤ w z) (hd : 0 < d) {B : ℝ} (hB0 : 0 < B)
    (hB : ∀ t, |deriv step t| ≤ B ∧ |deriv (deriv step) t| ≤ B) (b : ℂ) :
    ∫ z in ball b d, w z ≤ 4 * (5 * B + 2) / d ^ 2 * ∫ z in ball b (2 * d), |F z - F b| := by
  have ht := smoothPot_tfun (a := b) (η := 1) hd one_pos
  have hiw : Integrable w := h.cont.integrable_of_hasCompactSupport h.supp
  have hi1 : Integrable fun z => tfun b d 1 z * w z :=
    (ht.smooth.continuous.mul h.cont).integrable_of_hasCompactSupport h.supp.mul_left
  have hcF : Continuous fun z => |F z - F b| := (h.smooth.continuous.sub continuous_const).abs
  have h1 : ∫ z in ball b d, w z ≤ 4 * ∫ z, tfun b d 1 z * w z := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_ball]
    refine integral_mono (hiw.indicator measurableSet_ball) (hi1.const_mul 4) fun z => ?_
    have hs0 : 0 ≤ ‖z - b‖ ^ 2 / d ^ 2 := by positivity
    have hn := tp_nonneg hs0 one_pos le_rfl
    by_cases hz : z ∈ ball b d
    · simp only [indicator_of_mem hz]
      have hz' : ‖z - b‖ < d := by rw [← dist_eq_norm]; exact hz
      have hs : ‖z - b‖ ^ 2 / d ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) hz'.le 2
      have h4 : 1 / 4 ≤ tfun b d 1 z := by
        rw [tfun, tp_inner hs, tl]
        have h5 : Real.log (‖z - b‖ ^ 2 / d ^ 2 + 1) ≤ Real.log 2 :=
          Real.log_le_log (by positivity) (by linarith)
        have h6 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        have h7 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
        rw [Real.log_inv] at h7
        norm_num at h7
        linarith
      nlinarith [hw z]
    · simp only [indicator_of_notMem hz]
      exact mul_nonneg (by norm_num) (mul_nonneg hn (hw z))
  have h2 : ∫ z, tfun b d 1 z * w z ≤ (5 * B + 2) / d ^ 2 * ∫ z in ball b (2 * d), |F z - F b| := by
    rw [integral_test h hd one_pos (F b), ← integral_const_mul,
      ← integral_indicator measurableSet_ball]
    refine integral_mono (((h.smooth.continuous.sub continuous_const).mul
      ht.cont).integrable_of_hasCompactSupport ht.supp.mul_left)
      (IntegrableOn.integrable_indicator (((hcF.continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall).const_mul
        _) measurableSet_ball) fun z => ?_
    by_cases hz : z ∈ ball b (2 * d)
    · simp only [indicator_of_mem hz]
      have hv : |vtfun b d 1 z| ≤ (5 * B + 2) / d ^ 2 := by
        rw [vtfun, abs_div, abs_of_pos (pow_pos hd 2)]
        gcongr
        have hs0 : 0 ≤ ‖z - b‖ ^ 2 / d ^ 2 := by positivity
        by_cases hs1 : ‖z - b‖ ^ 2 / d ^ 2 < 1
        · rw [tv_inner hs0 hs1 one_pos, abs_neg, abs_of_nonneg (by positivity)]
          refine le_trans ?_ (show (1 : ℝ) ≤ 5 * B + 2 by linarith)
          rw [div_le_one (by positivity)]; nlinarith
        · push Not at hs1
          by_cases hs2 : ‖z - b‖ ^ 2 / d ^ 2 ≤ 2
          · exact tv_middle hB hs1 hs2 one_pos le_rfl
          · rw [tv_eq_zero (not_le.1 hs2), abs_zero]; positivity
      calc (F z - F b) * vtfun b d 1 z ≤ |F z - F b| * |vtfun b d 1 z| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ |F z - F b| * ((5 * B + 2) / d ^ 2) := by gcongr
        _ = _ := mul_comm _ _
    · simp only [indicator_of_notMem hz]
      rw [(tfun_eq_zero hd hz).2.2, mul_zero]
  calc _ ≤ 4 * ∫ z, tfun b d 1 z * w z := h1
    _ ≤ 4 * ((5 * B + 2) / d ^ 2 * ∫ z in ball b (2 * d), |F z - F b|) := by gcongr
    _ = _ := by ring

/-- The integral of a truncated logarithm with pole at a point near which `w` vanishes. -/
theorem log_mass_le (h : SmoothPot F dF w) (hF : ∀ z, 0 ≤ F z) (hw : ∀ z, 0 ≤ w z) (hd : 0 < d)
    {B : ℝ} (hB0 : 0 < B) (hB : ∀ t, |deriv step t| ≤ B ∧ |deriv (deriv step) t| ≤ B) {ρ : ℝ}
    (hρ : 0 < ρ) (ha : ∀ z, ‖z - a‖ < ρ → w z = 0) :
    ∫ z, max 0 (Real.log d - Real.log ‖z - a‖) * w z ≤
      (5 * B + 2) / d ^ 2 * ∫ z in ball a (2 * d), F z := by
  set η := min 1 (3 * ρ ^ 2 / d ^ 2) with hηd
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have ht := smoothPot_tfun (a := a) (η := η) hd hη
  have hi1 : Integrable fun z => tfun a d η z * w z :=
    (ht.smooth.continuous.mul h.cont).integrable_of_hasCompactSupport h.supp.mul_left
  have hpt : ∀ z, max 0 (Real.log d - Real.log ‖z - a‖) * w z ≤ tfun a d η z * w z := by
    intro z
    by_cases hz : ‖z - a‖ < ρ
    · rw [ha z hz, mul_zero, mul_zero]
    · push Not at hz
      have hr : 0 < ‖z - a‖ := by linarith
      refine mul_le_mul_of_nonneg_right (max_le (tp_nonneg (by positivity) hη hη1) ?_) (hw z)
      by_cases hzd : ‖z - a‖ ≤ d
      · have hs : ‖z - a‖ ^ 2 / d ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) hzd 2
        rw [tfun, tp_inner hs, tl]
        have h1 : ‖z - a‖ ^ 2 / d ^ 2 + η ≤ 4 * (‖z - a‖ ^ 2 / d ^ 2) := by
          have h2 : η ≤ 3 * ρ ^ 2 / d ^ 2 := min_le_right _ _
          have h3 : 3 * ρ ^ 2 / d ^ 2 ≤ 3 * ‖z - a‖ ^ 2 / d ^ 2 := by gcongr
          have h4 : 3 * ‖z - a‖ ^ 2 / d ^ 2 = 3 * (‖z - a‖ ^ 2 / d ^ 2) := by ring
          linarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by positivity)
          (by positivity), Real.log_pow, Real.log_pow] at h2
        push_cast at h2
        linarith
      · push Not at hzd
        have := Real.log_le_log hd hzd.le
        exact (by linarith : Real.log d - Real.log ‖z - a‖ ≤ 0).trans
          (tp_nonneg (by positivity) hη hη1)
  have hm : Measurable fun z => max 0 (Real.log d - Real.log ‖z - a‖) * w z :=
    (measurable_const.max (measurable_const.sub
      (Real.measurable_log.comp (measurable_id.sub_const a).norm))).mul h.cont.measurable
  have h1 : ∫ z, max 0 (Real.log d - Real.log ‖z - a‖) * w z ≤ ∫ z, tfun a d η z * w z := by
    refine integral_mono (hi1.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_))
      hi1 hpt
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_left _ _) (hw z))]
    exact hpt z
  refine h1.trans ?_
  rw [integral_test h hd hη 0, ← integral_const_mul, ← integral_indicator measurableSet_ball]
  simp only [sub_zero]
  refine integral_mono ((h.smooth.continuous.mul ht.cont).integrable_of_hasCompactSupport
    ht.supp.mul_left) (IntegrableOn.integrable_indicator (((h.smooth.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall).const_mul _) measurableSet_ball) fun z => ?_
  by_cases hz : z ∈ ball a (2 * d)
  · simp only [indicator_of_mem hz]
    have hv : vtfun a d η z ≤ (5 * B + 2) / d ^ 2 := by
      rw [vtfun]
      gcongr
      have hs0 : 0 ≤ ‖z - a‖ ^ 2 / d ^ 2 := by positivity
      by_cases hs1 : ‖z - a‖ ^ 2 / d ^ 2 < 1
      · rw [tv_inner hs0 hs1 hη]
        have : 0 ≤ η / (2 * (‖z - a‖ ^ 2 / d ^ 2 + η) ^ 2) := by positivity
        linarith
      · push Not at hs1
        by_cases hs2 : ‖z - a‖ ^ 2 / d ^ 2 ≤ 2
        · exact (le_abs_self _).trans (tv_middle hB hs1 hs2 hη hη1)
        · rw [tv_eq_zero (not_le.1 hs2)]; positivity
    calc F z * vtfun a d η z ≤ F z * ((5 * B + 2) / d ^ 2) := mul_le_mul_of_nonneg_left hv (hF z)
      _ = _ := mul_comm _ _
  · simp only [indicator_of_notMem hz]
    rw [(tfun_eq_zero hd hz).2.2, mul_zero]

end

end ErdosContinuumLemniscateArea
