import Conjectures.ErdosContinuumLemniscateArea.Identity
import Conjectures.ErdosContinuumLemniscateArea.Distortion
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The weak fourth-power bound for inverse derivatives

For a normalized injective analytic function `f` on the unit disc the set of `ζ` in the image with
`|(f⁻¹)' ζ| > L` has area at most `C L⁻⁴`.
-/

open MeasureTheory Set Metric Filter Topology Function DurenTauberianCoefficients

namespace ErdosContinuumLemniscateArea

noncomputable section

variable {f : ℂ → ℂ} {R : ℝ}

/-! ### The two test functions -/

lemma test_id : Test (fun t => t) (fun t => t) (fun t => t) where
  d0 t ht := by simpa [div_self ht.ne'] using hasDerivAt_id' t
  d1 t ht := by simpa [div_self ht.ne'] using hasDerivAt_id' t
  s0 := contDiffOn_id
  s1 := contDiffOn_id
  m0 := measurable_id
  m1 := measurable_id
  m2 := measurable_id
  bound M := ⟨1, zero_le_one, fun t ht _ => by simp [abs_of_nonneg ht]⟩

/-- The truncated square. -/
def trunc (q t : ℝ) : ℝ := q * t ^ 2 / (q + t)

def trunc₁ (q t : ℝ) : ℝ := q * t ^ 2 * (2 * q + t) / (q + t) ^ 2

def trunc₂ (q t : ℝ) : ℝ := q * t ^ 2 * (t ^ 2 + 3 * t * q + 4 * q ^ 2) / (q + t) ^ 3

lemma test_trunc {q : ℝ} (hq : 0 < q) : Test (trunc q) (trunc₁ q) (trunc₂ q) where
  d0 t ht := by
    have h : q + t ≠ 0 := by positivity
    have h1 := (((hasDerivAt_id' t).pow 2).const_mul q).div ((hasDerivAt_id' t).const_add q) h
    refine h1.congr_deriv ?_
    simp only [trunc₁, Pi.pow_apply]; field_simp; push_cast; ring
  d1 t ht := by
    have h : q + t ≠ 0 := by positivity
    have h1 := ((((hasDerivAt_id' t).pow 2).const_mul q).mul
      ((hasDerivAt_id' t).const_add (2 * q))).div (((hasDerivAt_id' t).const_add q).pow 2)
      (pow_ne_zero 2 h)
    refine h1.congr_deriv ?_
    simp only [trunc₂, Pi.mul_apply, Pi.pow_apply]; field_simp; push_cast; ring
  s0 := by
    unfold trunc
    exact ContDiffOn.div (by fun_prop) (by fun_prop) fun t ht => by
      have := mem_Ioi.1 ht; positivity
  s1 := by
    unfold trunc₁
    exact ContDiffOn.div (by fun_prop) (by fun_prop) fun t ht => by
      have := mem_Ioi.1 ht; positivity
  m0 := by unfold trunc; fun_prop
  m1 := by unfold trunc₁; fun_prop
  m2 := by unfold trunc₂; fun_prop
  bound M := by
    refine ⟨4 * q, by positivity, fun t ht _ => ?_⟩
    have h : 0 < q + t := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [trunc, abs_of_nonneg (by positivity), div_le_iff₀ h]
      nlinarith [mul_nonneg (mul_nonneg hq.le hq.le) ht, mul_nonneg hq.le (sq_nonneg t)]
    · rw [trunc₁, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      have : 0 ≤ q * t * (4 * q ^ 2 + 6 * q * t + 3 * t ^ 2) := by positivity
      nlinarith
    · rw [trunc₂, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      have : 0 ≤ q * t * (4 * q ^ 3 + 8 * q ^ 2 * t + 9 * q * t ^ 2 + 3 * t ^ 3) := by positivity
      nlinarith

lemma continuousOn_trunc₂ {q : ℝ} (hq : 0 < q) : ContinuousOn (trunc₂ q) (Ici 0) := by
  unfold trunc₂
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => by
    have := mem_Ici.1 ht; positivity

lemma strictMonoOn_trunc₂ {q : ℝ} (hq : 0 < q) :
    StrictMonoOn (fun t => trunc₂ q t * t ^ 2) (Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 < b := ha0.trans_lt hab
  have e : ∀ t, 0 ≤ t → trunc₂ q t * t ^ 2 =
      (t / (q + t)) ^ 3 * (q * t * (t ^ 2 + 3 * t * q + 4 * q ^ 2)) := fun t ht => by
    have : q + t ≠ 0 := by positivity
    unfold trunc₂; field_simp
  simp only
  rw [e a ha0, e b hb0.le]
  have h1 : a / (q + a) ≤ b / (q + b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h2 : (a / (q + a)) ^ 3 ≤ (b / (q + b)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  have h3 : 0 < (b / (q + b)) ^ 3 := by positivity
  have h4 : q * a * (a ^ 2 + 3 * a * q + 4 * q ^ 2) < q * b * (b ^ 2 + 3 * b * q + 4 * q ^ 2) := by
    gcongr
  calc _ ≤ (b / (q + b)) ^ 3 * (q * a * (a ^ 2 + 3 * a * q + 4 * q ^ 2)) := by gcongr
    _ < _ := mul_lt_mul_of_pos_left h4 h3

/-! ### The area where the derivative is small -/

lemma Tfun_le (hS : IsS f) {z : ℂ} (hz : ‖z‖ < 1) : Tfun f z ≤ 8 * ‖z‖ / (1 - ‖z‖) := by
  have h := deriv_lower hS hz
  have h1 : 0 < 1 - ‖z‖ := by linarith
  calc Tfun f z ≤ ‖z‖ / ((1 - ‖z‖) / 8) :=
        div_le_div_of_nonneg_left (norm_nonneg z) (by positivity) h
    _ = _ := by field_simp

lemma Tfun_nonneg (f : ℂ → ℂ) (z : ℂ) : 0 ≤ Tfun f z := by unfold Tfun; positivity

lemma Univalent.exists_Tfun_le (h : Univalent f R) : ∃ M, ∀ z ∈ ball (0 : ℂ) 1, Tfun f z ≤ M := by
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 R := fun z hz => h.mem (by simpa using hz)
  have hc : ContinuousOn (Tfun f) (closedBall 0 1) :=
    continuous_norm.continuousOn.div (h.hol'.continuousOn.mono hsub).norm fun z hz =>
      norm_ne_zero_iff.2 (h.deriv_ne (hsub hz))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  exact ⟨M, fun z hz => (le_abs_self _).trans (hM z (ball_subset_closedBall hz))⟩

lemma integrableOn_of_bound {g : ℂ → ℝ} (hg : Measurable g) {C : ℝ}
    (hb : ∀ z ∈ ball (0 : ℂ) 1, |g z| ≤ C) : IntegrableOn g (ball 0 1) := by
  refine Measure.integrableOn_of_bounded (M := C) measure_ball_lt_top.ne hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz using hb z hz

lemma volume_real_ball : volume.real (ball (0 : ℂ) 1) = Real.pi := by
  simp [measureReal_def, Complex.volume_ball]

theorem Univalent.integral_T_le (h : Univalent f R) (hS : IsS f) :
    ∫ z in ball (0 : ℂ) 1, Tfun f z ≤ 972 * Real.pi := by
  obtain ⟨hi, h1⟩ := h.weighted_inequality test_id continuousOn_id (by
    intro a ha b _ hab
    have ha0 : 0 ≤ a := ha
    simp only
    gcongr)
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, Tfun f z ≤
      (1 / 0.24) * ((4 * ‖z‖ ^ 2 - 2) * Tfun f z - Tfun f z) + 972 := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    have hT := Tfun_nonneg f z
    by_cases hr : 9 / 10 ≤ ‖z‖
    · have : 0.24 ≤ 4 * ‖z‖ ^ 2 - 3 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this hT]
    · push Not at hr
      have hT2 : Tfun f z ≤ 72 := (Tfun_le hS hz1).trans (by
        rw [div_le_iff₀ (by linarith)]; linarith)
      nlinarith [mul_nonneg (sq_nonneg ‖z‖) hT]
  obtain ⟨M, hM⟩ := h.exists_Tfun_le
  have hTi : IntegrableOn (Tfun f) (ball 0 1) := integrableOn_of_bound (measurable_Tfun f)
    (C := M) fun z hz => by rw [abs_of_nonneg (Tfun_nonneg f z)]; exact hM z hz
  have hc : IntegrableOn (fun _ : ℂ => (972 : ℝ)) (ball 0 1) :=
    integrableOn_const measure_ball_lt_top.ne
  have hs : IntegrableOn (fun z => (1 / 0.24) * ((4 * ‖z‖ ^ 2 - 2) * Tfun f z - Tfun f z) + 972)
      (ball 0 1) := (hi.const_mul _).add hc
  calc ∫ z in ball (0 : ℂ) 1, Tfun f z ≤ ∫ z in ball (0 : ℂ) 1,
        ((1 / 0.24) * ((4 * ‖z‖ ^ 2 - 2) * Tfun f z - Tfun f z) + 972) :=
        setIntegral_mono_on hTi hs measurableSet_ball hpt
    _ = (1 / 0.24) * (∫ z in ball (0 : ℂ) 1, ((4 * ‖z‖ ^ 2 - 2) * Tfun f z - Tfun f z)) +
        972 * Real.pi := by
        rw [integral_add (hi.const_mul _) hc, integral_const_mul, setIntegral_const,
          volume_real_ball, smul_eq_mul, mul_comm Real.pi]
    _ ≤ _ := by nlinarith

/-- The area of the set where `T` is at least `q`, for functions analytic on a larger disc. -/
theorem Univalent.volume_T_ge (h : Univalent f R) (hS : IsS f) {q : ℝ} (hq : 0 < q) :
    volume.real {z | z ∈ ball (0 : ℂ) 1 ∧ q ≤ Tfun f z} ≤ 248832 * Real.pi / q ^ 2 := by
  obtain ⟨hi, h1⟩ := h.weighted_inequality (test_trunc hq) (continuousOn_trunc₂ hq)
    (strictMonoOn_trunc₂ hq)
  obtain ⟨M, hM⟩ := h.exists_Tfun_le
  have hmT := measurable_Tfun f
  have hTi : IntegrableOn (Tfun f) (ball 0 1) := integrableOn_of_bound hmT
    (C := M) fun z hz => by rw [abs_of_nonneg (Tfun_nonneg f z)]; exact hM z hz
  set S := {z | z ∈ ball (0 : ℂ) 1 ∧ q ≤ Tfun f z} with hSdef
  have hSm : MeasurableSet S := measurableSet_ball.inter (measurableSet_le measurable_const hmT)
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, S.indicator (fun _ => q ^ 2 / 4) z ≤
      ((4 * ‖z‖ ^ 2 - 2) * trunc q (Tfun f z) - trunc₁ q (Tfun f z)) + 64 * Tfun f z := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    set t := Tfun f z with ht
    have ht0 : 0 ≤ t := Tfun_nonneg f z
    have hqt : 0 < q + t := by positivity
    set s := 1 - ‖z‖ ^ 2 with hs
    have hs0 : 0 ≤ s := by rw [hs]; nlinarith [norm_nonneg z]
    have e : (4 * ‖z‖ ^ 2 - 2) * trunc q t - trunc₁ q t =
        (t / (q + t)) * trunc q t - 4 * s * trunc q t := by
      unfold trunc trunc₁; rw [hs]; field_simp; ring
    have hst : s * t ≤ 16 := by
      have h2 := Tfun_le hS hz1
      have h3 : 0 < 1 - ‖z‖ := by linarith
      rw [← ht, le_div_iff₀ h3] at h2
      have : s * t = (1 + ‖z‖) * (t * (1 - ‖z‖)) := by rw [hs]; ring
      rw [this]
      nlinarith [norm_nonneg z, mul_nonneg ht0 h3.le]
    have hH : trunc q t ≤ t ^ 2 := by
      unfold trunc; rw [div_le_iff₀ hqt]; nlinarith [pow_nonneg ht0 3]
    have h4 : 4 * s * trunc q t ≤ 64 * t := by
      calc 4 * s * trunc q t ≤ 4 * s * t ^ 2 := by gcongr
        _ = 4 * t * (s * t) := by ring
        _ ≤ 4 * t * 16 := by gcongr
        _ = _ := by ring
    have h5 : 0 ≤ (t / (q + t)) * trunc q t := by unfold trunc; positivity
    rw [e]
    by_cases hzS : z ∈ S
    · rw [indicator_of_mem hzS]
      have hqt' : q ≤ t := hzS.2
      have h6 : 1 / 2 ≤ t / (q + t) := by rw [le_div_iff₀ hqt]; linarith
      have h7 : q ^ 2 / 2 ≤ trunc q t := by
        unfold trunc; rw [le_div_iff₀ hqt]
        nlinarith [mul_nonneg hq.le (sub_nonneg.2 hqt'), mul_nonneg (mul_nonneg hq.le ht0)
          (sub_nonneg.2 hqt'), mul_nonneg (mul_nonneg hq.le hq.le) (sub_nonneg.2 hqt')]
      have : q ^ 2 / 4 ≤ (t / (q + t)) * trunc q t := by
        calc q ^ 2 / 4 = 1 / 2 * (q ^ 2 / 2) := by ring
          _ ≤ _ := mul_le_mul h6 h7 (by positivity) (by positivity)
      linarith
    · rw [indicator_of_notMem hzS]; linarith
  have hind : IntegrableOn (S.indicator fun _ => q ^ 2 / 4) (ball 0 1) :=
    (integrableOn_const measure_ball_lt_top.ne).indicator hSm
  have hs : IntegrableOn (fun z => ((4 * ‖z‖ ^ 2 - 2) * trunc q (Tfun f z) -
      trunc₁ q (Tfun f z)) + 64 * Tfun f z) (ball 0 1) := hi.add (hTi.const_mul 64)
  have h8 := setIntegral_mono_on hind hs measurableSet_ball hpt
  rw [integral_add hi (hTi.const_mul 64), integral_const_mul, setIntegral_indicator hSm,
    setIntegral_const, smul_eq_mul, inter_eq_self_of_subset_right (fun z hz => hz.1)] at h8
  have h9 := h.integral_T_le hS
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Dilation of a function in the class `S`. -/
def dil (f : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : ℂ := (ρ : ℂ)⁻¹ * f (ρ * z)

lemma dil_props (hS : IsS f) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    IsS (dil f ρ) ∧ Univalent (dil f ρ) ρ⁻¹ ∧
      ∀ z ∈ ball (0 : ℂ) 1, deriv (dil f ρ) z = deriv f (ρ * z) := by
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hmap : ∀ z ∈ ball (0 : ℂ) ρ⁻¹, (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    calc ρ * ‖z‖ < ρ * ρ⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ h0.ne'
  have hd : ∀ z ∈ ball (0 : ℂ) ρ⁻¹, HasDerivAt (dil f ρ) (deriv f (ρ * z)) z := by
    intro z hz
    have h2 := (hS.hol.differentiableAt (isOpen_ball.mem_nhds (hmap z hz))).hasDerivAt
    refine ((h2.comp z ((hasDerivAt_id z).const_mul (ρ : ℂ))).const_mul (ρ : ℂ)⁻¹).congr_deriv ?_
    field_simp
  have h2 : (1 : ℝ) < ρ⁻¹ := (one_lt_inv₀ h0).2 h1
  have hsub : ball (0 : ℂ) 1 ⊆ ball 0 ρ⁻¹ := ball_subset_ball h2.le
  have hU : Univalent (dil f ρ) ρ⁻¹ := ⟨h2,
    fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, fun x hx y hy hxy =>
      mul_left_cancel₀ hρ (hS.inj (hmap x hx) (hmap y hy)
        (mul_left_cancel₀ (inv_ne_zero hρ) hxy))⟩
  refine ⟨⟨hU.hol.mono hsub, hU.inj.mono hsub, by simp [dil, hS.zero], ?_⟩, hU,
    fun z hz => (hd z (hsub hz)).deriv⟩
  rw [(hd 0 (mem_ball_self (by positivity))).deriv, mul_zero, hS.one]

/-- The absolute constant of the weak bound. -/
def weakConst : ℝ := 995328 * Real.pi

lemma weakConst_pos : 0 < weakConst := by unfold weakConst; positivity

/-- The area of the set where `T` exceeds `q`, for all functions in the class `S`. -/
theorem volume_T_gt (hS : IsS f) {q : ℝ} (hq : 0 < q) :
    volume {z | z ∈ ball (0 : ℂ) 1 ∧ q < Tfun f z} ≤
      ENNReal.ofReal (248832 * Real.pi / q ^ 2) := by
  set ρ : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2) with hρ
  have hρ0 : ∀ n, 0 < ρ n ∧ ρ n < 1 := fun n => by
    have h2 : (0 : ℝ) < n + 2 := by positivity
    have : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one h2]; linarith [n.cast_nonneg (α := ℝ)]
    exact ⟨by simp only [hρ]; linarith, by simp only [hρ]; linarith [one_div_pos.2 h2]⟩
  have hρl : Tendsto ρ atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [hρ] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  set S : ℕ → Set ℂ := fun n => {z | z ∈ ball (0 : ℂ) 1 ∧ q ≤ Tfun (dil f (ρ n)) z} with hSd
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    measurableSet_ball.inter (measurableSet_le measurable_const (measurable_Tfun _))
  have hle : ∀ n, volume (S n) ≤ ENNReal.ofReal (248832 * Real.pi / q ^ 2) := fun n => by
    obtain ⟨p1, p2, -⟩ := dil_props hS (hρ0 n).1 (hρ0 n).2
    have hfin : volume (S n) ≠ ⊤ :=
      ((measure_mono fun z hz => hz.1).trans_lt measure_ball_lt_top).ne
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (p2.volume_T_ge p1 hq)
  have hev : ∀ z, z ∈ ball (0 : ℂ) 1 ∧ q < Tfun f z → ∀ᶠ n in atTop, z ∈ S n := by
    rintro z ⟨hz, hzT⟩
    have hd := (Grinshpan.Flow.Radial.Loewner.DiskMap.mk hS.hol hS.inj).regular hz
    have hc : ContinuousAt (deriv f) z :=
      (hS.hol.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds hz)
    have h1 : Tendsto (fun n => (ρ n : ℂ) * z) atTop (𝓝 z) := by
      simpa using (((Complex.continuous_ofReal.tendsto 1).comp hρl).mul_const z)
    have h2 : Tendsto (fun n => ‖z‖ / ‖deriv f (ρ n * z)‖) atTop (𝓝 (Tfun f z)) :=
      tendsto_const_nhds.div (hc.tendsto.comp h1).norm (norm_ne_zero_iff.2 hd)
    filter_upwards [h2.eventually_const_lt hzT] with n hn
    refine ⟨hz, ?_⟩
    rw [Tfun, (dil_props hS (hρ0 n).1 (hρ0 n).2).2.2 z hz]
    exact hn.le
  set S₀ := {z | z ∈ ball (0 : ℂ) 1 ∧ q < Tfun f z} with hS₀
  have hS₀m : MeasurableSet S₀ := measurableSet_ball.inter
    (measurableSet_lt measurable_const (measurable_Tfun _))
  calc volume S₀ = ∫⁻ z, S₀.indicator 1 z := (lintegral_indicator_one hS₀m).symm
    _ ≤ ∫⁻ z, liminf (fun n => (S n).indicator (1 : ℂ → ENNReal) z) atTop := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ S₀
        · rw [indicator_of_mem hz]
          refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [hev z hz] with n hn
          rw [indicator_of_mem hn]
        · rw [indicator_of_notMem hz]; exact zero_le
    _ ≤ liminf (fun n => ∫⁻ z, (S n).indicator (1 : ℂ → ENNReal) z) atTop :=
        lintegral_liminf_le fun n => measurable_one.indicator (hSm n)
    _ ≤ _ := by
        simp only [lintegral_indicator_one (hSm _)]
        exact liminf_le_of_le (by isBoundedDefault) fun b hb => by
          obtain ⟨n, hn⟩ := hb.exists
          exact hn.trans (hle n)

/-- The area of the set where the derivative of a function in the class `S` is small. -/
theorem volume_deriv_lt (hS : IsS f) {L : ℝ} (hL : 0 < L) :
    volume {z | z ∈ ball (0 : ℂ) 1 ∧ ‖deriv f z‖ < 1 / L} ≤ ENNReal.ofReal (weakConst / L ^ 2) := by
  by_cases h16 : L < 16
  · calc volume {z | z ∈ ball (0 : ℂ) 1 ∧ ‖deriv f z‖ < 1 / L} ≤ volume (ball (0 : ℂ) 1) :=
          measure_mono fun z hz => hz.1
      _ = ENNReal.ofReal Real.pi := by
          rw [← volume_real_ball, measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ (by positivity), weakConst]
          nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left (show L ^ 2 ≤ 256 by nlinarith)
            Real.pi_pos.le]
  · push Not at h16
    refine (measure_mono ?_).trans ((volume_T_gt hS (q := L / 2) (by positivity)).trans_eq ?_)
    · rintro z ⟨hz, hd⟩
      have hz1 : ‖z‖ < 1 := by simpa using hz
      have h1 := deriv_lower hS hz1
      have h2 : 1 / L ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) h16
      have hr : 1 / 2 < ‖z‖ := by linarith
      have hd0 : 0 < ‖deriv f z‖ := by linarith
      refine ⟨hz, ?_⟩
      rw [Tfun, lt_div_iff₀ hd0]
      rw [lt_div_iff₀ hL] at hd
      linarith
    · rw [weakConst]; congr 1; field_simp; ring

/-- The inverse of an injective function on the disc has derivative `1 / f'`. -/
lemma deriv_inverse (hS : IsS f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (invFunOn f (ball 0 1)) (f z) = (deriv f z)⁻¹ := by
  have hD : Grinshpan.Flow.Radial.Loewner.DiskMap f 1 := ⟨hS.hol, hS.inj⟩
  have hu := isOpen_ball.mem_nhds hz
  refine ((hS.hol.analyticAt hu).hasStrictDerivAt.to_local_left_inverse (hD.regular hz) ?_
    ).hasDerivAt.deriv
  filter_upwards [hu] with w hw using hS.inj.leftInvOn_invFunOn hw

/-- **The weak fourth-power bound for the inverse derivative**, for the class `S`. -/
theorem volume_inverse_deriv (hS : IsS f) {L : ℝ} (hL : 0 < L) :
    volume {ζ | ζ ∈ f '' ball 0 1 ∧ L < ‖deriv (invFunOn f (ball 0 1)) ζ‖} ≤
      ENNReal.ofReal (weakConst / L ^ 4) := by
  have hD : Grinshpan.Flow.Radial.Loewner.DiskMap f 1 := ⟨hS.hol, hS.inj⟩
  set S := {z | z ∈ ball (0 : ℂ) 1 ∧ ‖deriv f z‖ < 1 / L} with hSd
  have hSm : MeasurableSet S := measurableSet_ball.inter
    (measurableSet_lt (measurable_deriv f).norm measurable_const)
  have himg : {ζ | ζ ∈ f '' ball 0 1 ∧ L < ‖deriv (invFunOn f (ball 0 1)) ζ‖} ⊆ f '' S := by
    rintro _ ⟨⟨z, hz, rfl⟩, h⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rw [deriv_inverse hS hz, norm_inv] at h
    have hd := norm_pos_iff.2 (hD.regular hz)
    rw [lt_inv_comm₀ hL hd] at h
    rwa [one_div]
  refine (measure_mono himg).trans ?_
  have hF : ∀ z ∈ S, HasFDerivWithinAt f (wirt (deriv f z) 0) S z := fun z hz =>
    HasFDerivAt.hasFDerivWithinAt
      (hS.hol.differentiableAt (isOpen_ball.mem_nhds hz.1)).hasDerivAt.hasWirt
  have hle := addHaar_image_le_lintegral_abs_det_fderiv volume hSm hF
  refine hle.trans ?_
  calc _ ≤ ∫⁻ _ in S, ENNReal.ofReal (1 / L ^ 2) := by
        refine setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal ?_
        rw [det_wirt, norm_zero, zero_pow two_ne_zero, sub_zero, abs_of_nonneg (by positivity),
          ← one_div_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hz.2.le 2
    _ = ENNReal.ofReal (1 / L ^ 2) * volume S := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (1 / L ^ 2) * ENNReal.ofReal (weakConst / L ^ 2) := by
        gcongr; exact volume_deriv_lt hS hL
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp

end

end ErdosContinuumLemniscateArea
