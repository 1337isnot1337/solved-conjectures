import Conjectures.PartialCubeProfiles.Exit
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Mixtures, means and simple competitors -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

lemma Hom.locInt (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} (H : Hom h D) : LocallyIntegrable h :=
  locInt_of_balls ((H.grow hd).locInt H.meas)

/-- The energy dominates all smooth tests. -/
lemma Hom.tst_le (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} (H : Hom h D) {φ : Eu d → ℝ} (hφ : Smooth φ) (hc : HasCompactSupport φ) :
    ∫ x, tst φ x * h x ^ 2 ≤ D := by
  obtain ⟨G, h2, h3, h4⟩ := H.2
  have h5 := (gap H.meas (H.grow hd).int (H.locInt hd) h2 h3 hφ hc).2
  have h6 : 0 ≤ ∫ x, ‖G x - h x • grad φ x‖ ^ 2 := integral_nonneg fun x => by positivity
  linarith

/-- **The energy is convex in the density.** -/
theorem mix (hd : 3 ≤ d) {h₀ h₁ : Eu d → ℝ} {D₀ D₁ : ℝ} {b₀ b₁ : ℝ≥0∞} (H₀ : Prof h₀ D₀ b₀) (H₁ : Prof h₁ D₁ b₁) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∃ h, Prof h ((1 - s) * D₀ + s * D₁) (ENNReal.ofReal (1 - s) * b₀ + ENNReal.ofReal s * b₁) ∧
      ∀ᵐ x, h x ^ 2 = (1 - s) * h₀ x ^ 2 + s * h₁ x ^ 2 := by
  have h1' : 0 ≤ 1 - s := by linarith
  set w : Eu d → ℝ := fun x => (1 - s) * h₀ x ^ 2 + s * h₁ x ^ 2 with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x => by positivity
  have hwm : Measurable w := ((H₀.meas.pow_const 2).const_mul _).add ((H₁.meas.pow_const 2).const_mul _)
  set m := volume.withDensity fun x => ENNReal.ofReal (w x)
  have hA0 : 0 ≤ (1 - s) * gA d D₀ + s * gA d D₁ := by have := gA_nonneg (d := d) D₀; have := gA_nonneg (d := d) D₁; positivity
  have hwi : ∀ x, ENNReal.ofReal (w x) = ENNReal.ofReal (1 - s) * ENNReal.ofReal (h₀ x ^ 2) + ENNReal.ofReal s * ENNReal.ofReal (h₁ x ^ 2) := fun x => by
    rw [← ENNReal.ofReal_mul h1', ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hmi : ∀ g : Eu d → ℝ, ∫ x, g x ∂m = ∫ x, g x * w x := fun g => by
    rw [integral_withDensity_eq_integral_toReal_smul hwm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (hw0 y), smul_eq_mul, mul_comm]
  obtain ⟨h, a1, a2, a3, -, -, a6⟩ := dual hd (m := m) hA0 (fun x R hR => by
      have hR0 : 0 < R := by linarith
      obtain ⟨i0, j0⟩ := H₀.hom.ball hd x hR0
      obtain ⟨i1, j1⟩ := H₁.hom.ball hd x hR0
      have i2 : Integrable w (volume.restrict (Metric.ball x R)) := (Integrable.const_mul i0 _).add (Integrable.const_mul i1 _)
      rw [withDensity_apply _ Metric.isOpen_ball.measurableSet, ← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ hw0)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hw, integral_add (Integrable.const_mul i0 _) (Integrable.const_mul i1 _), integral_const_mul, integral_const_mul]
      have := mul_le_mul_of_nonneg_left j0 h1'
      have := mul_le_mul_of_nonneg_left j1 h0
      linarith) (D := (1 - s) * D₀ + s * D₁) (fun φ hφ hc => by
      have i0 := (H₀.hom.grow hd).integrable_mul (tst_cont hφ) (tst_supp hc)
      have i1 := (H₁.hom.grow hd).integrable_mul (tst_cont hφ) (tst_supp hc)
      have e : ∀ x, tst φ x * w x = (1 - s) * (tst φ x * h₀ x ^ 2) + s * (tst φ x * h₁ x ^ 2) := fun x => by rw [hw]; ring
      rw [hmi]; simp only [e]
      rw [integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (H₀.hom.tst_le hd hφ hc) h1') (mul_le_mul_of_nonneg_left (H₁.hom.tst_le hd hφ hc) h0))
  have hae : ∀ᵐ x, h x ^ 2 = w x := by
    have := (withDensity_eq_iff_of_sigmaFinite hwm.ennreal_ofReal.aemeasurable (a1.pow_const 2).ennreal_ofReal.aemeasurable).1 a6
    filter_upwards [this] with x hx
    exact ((ENNReal.ofReal_eq_ofReal_iff (hw0 x) (by positivity)).1 hx).symm
  refine ⟨h, ⟨a1, a2, a3, ?_⟩, hae⟩
  have e : ∫⁻ x, ENNReal.ofReal (h x ^ 2) = ∫⁻ x, ENNReal.ofReal (w x) := lintegral_congr_ae (hae.mono fun x hx => by simp only [hx])
  rw [e]; simp only [hwi]
  rw [lintegral_add_left ((H₀.meas.pow_const 2).ennreal_ofReal.const_mul _), lintegral_const_mul _ (H₀.meas.pow_const 2).ennreal_ofReal,
    lintegral_const_mul _ (H₁.meas.pow_const 2).ennreal_ofReal]
  exact add_le_add (mul_le_mul_right H₀.mass _) (mul_le_mul_right H₁.mass _)

lemma WG.add (hd : 3 ≤ d) {h₀ h₁ : Eu d → ℝ} {G₀ G₁ : Eu d → Eu d} {D₀ D₁ : ℝ} (a₀ : Hom h₀ D₀) (a₁ : Hom h₁ D₁)
    (g₀ : MemLp G₀ 2 volume) (g₁ : MemLp G₁ 2 volume) (H₀ : WG h₀ G₀) (H₁ : WG h₁ G₁) :
    WG (fun x => h₀ x + h₁ x) fun x => G₀ x + G₁ x := by
  intro i φ hφ hc
  have j : ∀ {h : Eu d → ℝ} {D : ℝ}, Hom h D → Integrable fun x => h x * pd i φ x := fun a => by
    have := (a.locInt hd).integrable_smul_left_of_hasCompactSupport (pd_smooth hφ i).continuous (pd_supp hc i)
    exact this.congr (ae_of_all _ fun x => by simp [mul_comm])
  have k : ∀ {G : Eu d → Eu d}, MemLp G 2 volume → Integrable fun x => G x i * φ x := fun g => by
    have h1 : MemLp (fun x => _) 2 volume := (EuclideanSpace.proj (𝕜 := ℝ) i : Eu d →L[ℝ] ℝ).comp_memLp' g
    have := (h1.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    exact this.congr (ae_of_all _ fun x => by simp [mul_comm])
  simp only [add_mul, PiLp.add_apply]
  rw [integral_add (j a₀) (j a₁), integral_add (k g₀) (k g₁), H₀ i φ hφ hc, H₁ i φ hφ hc]; ring

/-- A function of energy zero vanishes. -/
lemma Hom.zero (hd : 3 ≤ d) {h : Eu d → ℝ} (H : Hom h 0) : ∀ᵐ x, h x = 0 := by
  have h1 := H.norm_le hd
  rw [nS, mul_zero, Real.sqrt_zero, ENNReal.ofReal_zero, mul_zero, nonpos_iff_eq_zero] at h1
  have h2 : ps d ≠ 0 := by
    have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact (ENNReal.ofReal_pos.2 (div_pos (by linarith) (by linarith))).ne'
  exact (eLpNorm_eq_zero_iff h2).1 h1

/-- **The mean of two different profiles has less energy.** -/
lemma mean_hom (hd : 3 ≤ d) {h₀ h₁ : Eu d → ℝ} {D : ℝ} (H₀ : Hom h₀ D) (H₁ : Hom h₁ D) (hne : ¬ ∀ᵐ x, h₀ x = h₁ x) :
    ∃ D' < D, Hom (fun x => 1 / 2 * (h₀ x + h₁ x)) D' := by
  obtain ⟨G₀, a1, a2, a3⟩ := H₀.2
  obtain ⟨G₁, b1, b2, b3⟩ := H₁.2
  have sq : ∀ {G : Eu d → Eu d}, MemLp G 2 volume → Integrable fun x => ‖G x‖ ^ 2 := fun h => (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  have hs : Integrable fun x => ‖G₀ x - G₁ x‖ ^ 2 := sq (a1.sub b1)
  have b1' : MemLp (fun x => (-1 : ℝ) • G₁ x) 2 volume := b1.const_smul (-1 : ℝ)
  have hpos : 0 < ∫ x, ‖G₀ x - G₁ x‖ ^ 2 := by
    refine lt_of_le_of_ne (integral_nonneg fun x => by positivity) fun h => hne ?_
    have w := a2.add hd H₀ (H₁.const_mul (-1)) a1 b1' (b2.const_mul (-1))
    have e : ∫ x, ‖G₀ x + (-1 : ℝ) • G₁ x‖ ^ 2 = 0 := by
      rw [h]; refine integral_congr_ae (ae_of_all _ fun x => ?_)
      beta_reduce; rw [neg_one_smul, ← sub_eq_add_neg]
    have h3 : Hom (fun x => h₀ x + -1 * h₁ x) 0 := ⟨H₀.1.add (H₁.1.const_mul (-1)), _, a1.add b1', w, e.le⟩
    filter_upwards [h3.zero hd] with x hx
    linarith
  have w := (a2.add hd H₀ H₁ a1 b1 b2).const_mul (1 / 2)
  have e : ∀ x, ‖(1 / 2 : ℝ) • (G₀ x + G₁ x)‖ ^ 2 = (1 / 2) * ‖G₀ x‖ ^ 2 + (1 / 2) * ‖G₁ x‖ ^ 2 - (1 / 4) * ‖G₀ x - G₁ x‖ ^ 2 := fun x => by
    have := parallelogram_law_with_norm ℝ (G₀ x) (G₁ x)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; nlinarith
  refine ⟨D - (1 / 4) * ∫ x, ‖G₀ x - G₁ x‖ ^ 2, by linarith, (H₀.1.add H₁.1).const_mul (1 / 2), _, (a1.add b1).const_smul (1 / 2 : ℝ), w, ?_⟩
  have i1 := (sq a1).const_mul (1 / 2)
  have i2 := (sq b1).const_mul (1 / 2)
  have e1 : ∫ x, ‖(1 / 2 : ℝ) • (G₀ x + G₁ x)‖ ^ 2 = (1 / 2) * (∫ x, ‖G₀ x‖ ^ 2) + (1 / 2) * (∫ x, ‖G₁ x‖ ^ 2) - (1 / 4) * ∫ x, ‖G₀ x - G₁ x‖ ^ 2 := by
    simp only [e]
    have i12 : Integrable fun x => 1 / 2 * ‖G₀ x‖ ^ 2 + 1 / 2 * ‖G₁ x‖ ^ 2 := i1.add i2
    rw [integral_sub i12 (hs.const_mul _), integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]
  refine (le_of_eq e1).trans ?_
  linarith

/-- The mean of two different profiles has less energy and not more mass. -/
theorem mean_lt (hd : 3 ≤ d) {h₀ h₁ : Eu d → ℝ} {D : ℝ} {b : ℝ≥0∞} (H₀ : Prof h₀ D b) (H₁ : Prof h₁ D b) (hne : ¬ ∀ᵐ x, h₀ x = h₁ x) :
    ∃ D' < D, Prof (fun x => 1 / 2 * (h₀ x + h₁ x)) D' b := by
  obtain ⟨D', h1, h2⟩ := mean_hom hd H₀.hom H₁.hom hne
  refine ⟨D', h1, (H₀.meas.add H₁.meas).const_mul _, fun x => by have := H₀.nonneg x; have := H₁.nonneg x; positivity, h2, ?_⟩
  have m0 := (H₀.meas.pow_const 2).ennreal_ofReal
  have m1 := (H₁.meas.pow_const 2).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal ((1 / 2 * (h₀ x + h₁ x)) ^ 2) ≤ ∫⁻ x, (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (h₀ x ^ 2) + ENNReal.ofReal (1 / 2) * ENNReal.ofReal (h₁ x ^ 2)) := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (h₀ x - h₁ x)])
    _ ≤ ENNReal.ofReal (1 / 2) * b + ENNReal.ofReal (1 / 2) * b := by
        rw [lintegral_add_left (m0.const_mul _), lintegral_const_mul _ m0, lintegral_const_mul _ m1]
        exact add_le_add (mul_le_mul_right H₀.mass _) (mul_le_mul_right H₁.mass _)
    _ = b := by rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- Smooth functions of compact support are profiles. -/
lemma prof_smooth {g : Eu d → ℝ} (h : Smooth g) (hc : HasCompactSupport g) (h0 : ∀ x, 0 ≤ g x) :
    Prof g (∫ x, gsq g x) (ENNReal.ofReal (∫ x, g x ^ 2)) := by
  refine ⟨h.continuous.measurable, h0, ⟨h.continuous.memLp_of_hasCompactSupport hc, grad g, ?_, wg_smooth h, ?_⟩, ?_⟩
  · refine memLp_of_sq (grad_cont h).aestronglyMeasurable ?_
    simpa only [norm_grad_sq] using (gsq_cont h).integrable_of_hasCompactSupport (gsq_supp hc)
  · simp only [norm_grad_sq]; exact le_rfl
  · have hi : Integrable fun x => g x ^ 2 := (h.continuous.pow 2).integrable_of_hasCompactSupport (sq_supp hc)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg _)]

/-- A smooth cutoff of the cube `[-1,1]^d`. -/
lemma plateau {δ : ℝ} (hδ : 0 < δ) : ∃ f : Eu d → ℝ, Smooth f ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∈ Qb d 1, f x = 1) ∧
    ∀ x ∉ Qb d (1 + δ), f x = 0 := by
  have hc : 0 < (1 + δ) ^ 2 - 1 := by nlinarith
  let f : Eu d → ℝ := fun x => ∏ i, Real.smoothTransition (((1 + δ) ^ 2 - x i ^ 2) / ((1 + δ) ^ 2 - 1))
  have f0 : ∀ x ∉ Qb d (1 + δ), f x = 0 := fun x hx => by
    simp only [Qb, mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨i, hi⟩ := hx
    refine Finset.prod_eq_zero (Finset.mem_univ i) (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hc.le))
    have := pow_le_pow_left₀ (by positivity) hi.le 2
    rw [sq_abs] at this; linarith
  refine ⟨f, ?_, HasCompactSupport.intro (Qb_compact (1 + δ)) f0, fun x => ⟨Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _,
    Finset.prod_le_one₀ (fun _ _ => Real.smoothTransition.nonneg _) fun _ _ => Real.smoothTransition.le_one _⟩, fun x hx => ?_, f0⟩
  · refine contDiff_prod fun i _ => Real.smoothTransition.contDiff.comp ?_
    have hi : Smooth fun x : Eu d => x i := (EuclideanSpace.proj (𝕜 := ℝ) i : Eu d →L[ℝ] ℝ).contDiff
    exact (contDiff_const.sub (hi.pow 2)).div_const _
  · refine Finset.prod_eq_one fun i _ => Real.smoothTransition.one_of_one_le ((one_le_div hc).2 ?_)
    have := pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    rw [sq_abs] at this; linarith

end PartialCubeProfiles
