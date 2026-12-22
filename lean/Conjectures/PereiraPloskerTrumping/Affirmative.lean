module

public import Conjectures.PereiraPloskerTrumping.Conjecture
public import Conjectures.PereiraPloskerTrumping.Dini
public import Mathlib.Analysis.Calculus.MeanValue

/-! # The conjecture holds under a Dini condition at the zero -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PereiraPloskerTrumping

/-- A Dini integral controls the dyadic values of a monotone modulus. -/
lemma dini_summable {ω : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hmono : MonotoneOn ω (Icc 0 a))
    (h0 : ∀ t ∈ Ico 0 a, 0 ≤ ω t) (hint : IntegrableOn (fun t => ω t / t) (Ioc 0 a)) :
    Summable fun j : ℕ => ω (a / 2 / 2 ^ j) := by
  have hpt : ∀ j : ℕ, 0 < a / 2 / 2 ^ j ∧ a / 2 / 2 ^ j < a := fun j => by
    refine ⟨by positivity, ?_⟩
    have : a / 2 / 2 ^ j ≤ a / 2 := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
    linarith
  have hn : ∀ j : ℕ, 0 ≤ ω (a / 2 / 2 ^ j) := fun j => h0 _ ⟨(hpt j).1.le, (hpt j).2⟩
  have hnonneg : ∀ t ∈ Ioc 0 a, 0 ≤ ω t / t := fun t ht => by
    refine div_nonneg ?_ ht.1.le
    exact (h0 0 ⟨le_rfl, ha⟩).trans (hmono ⟨le_rfl, ha.le⟩ ⟨ht.1.le, ht.2⟩ ht.1.le)
  have hsub : ∀ x y : ℝ, 0 < x → y ≤ a → Ioc x y ⊆ Ioc 0 a := fun x y hx hy t ht =>
    ⟨hx.trans ht.1, ht.2.trans hy⟩
  have hstep : ∀ j : ℕ, ω (a / 2 / 2 ^ j) ≤ 2 * ∫ t in Ioc (a / 2 / 2 ^ j) (a / 2 ^ j), ω t / t := by
    intro j
    set x := a / 2 / 2 ^ j with hx
    have hx0 : 0 < x := (hpt j).1
    have hy : a / 2 ^ j = 2 * x := by rw [hx]; ring
    have hya : 2 * x ≤ a := by rw [← hy]; exact div_le_self ha.le (one_le_pow₀ (by norm_num))
    rw [hy]
    have h1 : ∫ _t in Ioc x (2 * x), ω x / (2 * x) ≤ ∫ t in Ioc x (2 * x), ω t / t := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (hint.mono_set (hsub _ _ hx0 hya)) measurableSet_Ioc fun t ht => ?_
      have ht0 : 0 < t := hx0.trans ht.1
      have hle : ω x ≤ ω t := hmono ⟨hx0.le, (hpt j).2.le⟩ ⟨ht0.le, ht.2.trans hya⟩ ht.1.le
      have := hn j
      exact div_le_div₀ (this.trans hle) hle ht0 ht.2
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul] at h1
    have h2 : (2 * x - x) * (ω x / (2 * x)) = ω x / 2 := by field_simp; ring
    rw [h2] at h1; linarith
  have htel : ∀ J : ℕ, ∑ j ∈ Finset.range J, ∫ t in Ioc (a / 2 / 2 ^ j) (a / 2 ^ j), ω t / t =
      ∫ t in Ioc (a / 2 ^ J) a, ω t / t := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      have e : a / 2 / 2 ^ J = a / 2 ^ (J + 1) := by rw [pow_succ]; field_simp
      have h1 : a / 2 ^ (J + 1) ≤ a / 2 ^ J := by
        gcongr <;> norm_num
      have h2 : a / 2 ^ J ≤ a := div_le_self ha.le (one_le_pow₀ (by norm_num))
      have h3 : 0 < a / 2 ^ (J + 1) := by positivity
      rw [Finset.sum_range_succ, ih, e, add_comm, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc (hint.mono_set (hsub _ _ h3 h2))
        (hint.mono_set (hsub _ _ (h3.trans_le h1) le_rfl)), Ioc_union_Ioc_eq_Ioc h1 h2]
  refine summable_of_sum_range_le (c := 2 * ∫ t in Ioc 0 a, ω t / t) hn fun J => ?_
  calc _ ≤ ∑ j ∈ Finset.range J, 2 * ∫ t in Ioc (a / 2 / 2 ^ j) (a / 2 ^ j), ω t / t :=
        Finset.sum_le_sum fun j _ => hstep j
    _ = 2 * ∫ t in Ioc (a / 2 ^ J) a, ω t / t := by rw [← Finset.mul_sum, htel]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hint ?_
          (hsub _ _ (by positivity) le_rfl).eventuallyLE) (by norm_num)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hnonneg t ht

namespace GenDirichlet

variable (Z : GenDirichlet)

lemma GG_eq (x : ℝ) : GG Z.atom Z.expo x = Z.evalC (1 + (-2 * Real.pi * x : ℝ) * Complex.I) := by
  refine tsum_congr fun n => ?_
  rw [atom]
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- **A Dini condition on the boundary derivative makes the cumulative sum integrable.**  Only
the boundary trace `ξ ↦ Z(1 + iξ)` near `0` enters. -/
theorem integrable_cumulative_of_dini (h1 : Z.evalC 1 = 0) {d : ℂ} {h : ℝ → ℂ} {ω : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a)
    (hder : ∀ ξ : ℝ, |ξ| < a →
      HasDerivAt (fun ξ : ℝ => Z.evalC (1 + ξ * Complex.I)) (h ξ * Complex.I) ξ)
    (hω : ∀ ξ : ℝ, |ξ| < a → ‖h ξ - d‖ ≤ ω |ξ|) (hmono : MonotoneOn ω (Icc 0 a))
    (hint : IntegrableOn (fun t => ω t / t) (Ioc 0 a)) : Integrable Z.cumulative := by
  have hpi := Real.pi_pos
  have hω0 : ∀ t ∈ Ico 0 a, 0 ≤ ω t := fun t ht => by
    have := hω t (by rw [abs_of_nonneg ht.1]; exact ht.2)
    rw [abs_of_nonneg ht.1] at this
    exact (norm_nonneg _).trans this
  set k : ℝ → ℂ := fun ξ => Z.evalC (1 + ξ * Complex.I) - d * Complex.I * ξ with hk
  have hkd : ∀ ξ : ℝ, |ξ| < a → HasDerivAt k ((h ξ - d) * Complex.I) ξ := fun ξ hξ => by
    have h2 : HasDerivAt (fun ξ : ℝ => d * Complex.I * (ξ : ℂ)) (d * Complex.I * 1) ξ :=
      (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul (d * Complex.I)
    exact ((hder ξ hξ).sub h2).congr_deriv (by ring)
  have hk0 : k 0 = 0 := by simp [hk, h1]
  have hkb : ∀ ξ : ℝ, |ξ| < a → ‖k ξ‖ ≤ ω |ξ| * |ξ| := by
    intro ξ hξ
    have hmem : ∀ y ∈ Metric.closedBall (0 : ℝ) |ξ|, |y| ≤ |ξ| := fun y hy => by
      rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at hy
    have := (convex_closedBall (0 : ℝ) |ξ|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := k) (f' := fun y => (h y - d) * Complex.I) (C := ω |ξ|) (x := 0) (y := ξ)
      (fun y hy => (hkd y ((hmem y hy).trans_lt hξ)).hasDerivWithinAt)
      (fun y hy => by
        rw [norm_mul, Complex.norm_I, mul_one]
        exact (hω y ((hmem y hy).trans_lt hξ)).trans (hmono ⟨abs_nonneg _, ((hmem y hy).trans_lt hξ).le⟩
          ⟨abs_nonneg _, hξ.le⟩ (hmem y hy)))
      (by simp) (by simp)
    rwa [hk0, sub_zero, sub_zero, Real.norm_eq_abs] at this
  set r : ℝ → ℂ := fun ξ => k ξ / (Complex.I * ξ) with hr
  have hrd : ∀ ξ : ℝ, ξ ≠ 0 → |ξ| < a → HasDerivAt r
      (((h ξ - d) * Complex.I * (Complex.I * ξ) - k ξ * Complex.I) / (Complex.I * ξ) ^ 2) ξ := by
    intro ξ h0 hξ
    have h2 : HasDerivAt (fun ξ : ℝ => Complex.I * (ξ : ℂ)) (Complex.I * 1) ξ :=
      (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul Complex.I
    rw [mul_one] at h2
    exact (hkd ξ hξ).fun_div h2 (by simp [h0])
  have hrb : ∀ ξ : ℝ, ξ ≠ 0 → |ξ| < a → ‖r ξ‖ ≤ ω |ξ| := fun ξ h0 hξ => by
    have := abs_pos.2 h0
    rw [hr]; dsimp only
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      div_le_iff₀ this]
    exact hkb ξ hξ
  have hrb' : ∀ ξ : ℝ, ξ ≠ 0 → |ξ| < a →
      ‖((h ξ - d) * Complex.I * (Complex.I * ξ) - k ξ * Complex.I) / (Complex.I * ξ) ^ 2‖ ≤
        2 * ω |ξ| / |ξ| := fun ξ h0 hξ => by
    have hp := abs_pos.2 h0
    rw [norm_div, norm_pow, norm_mul Complex.I, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, div_le_div_iff₀ (by positivity) hp]
    have h2 : ‖(h ξ - d) * Complex.I * (Complex.I * ξ) - k ξ * Complex.I‖ ≤ 2 * ω |ξ| * |ξ| := by
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_I, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_right (hω ξ hξ) hp.le
      linarith [hkb ξ hξ]
    calc _ ≤ 2 * ω |ξ| * |ξ| * |ξ| := by gcongr
      _ = _ := by ring
  have hatom : ∑' n, Z.atom n = 0 := by
    have h2 := Z.GG_eq 0
    have h3 : GG Z.atom Z.expo 0 = ((∑' n, Z.atom n : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; exact tsum_congr fun n => by simp
    rw [h3] at h2
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero, h1] at h2
    exact_mod_cast h2
  set b := a / (4 * Real.pi) with hb
  have hb0 : 0 < b := by positivity
  have hab : ∀ x : ℝ, |-2 * Real.pi * x| = 2 * Real.pi * |x| := fun x => by
    rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos hpi]
  have hlt : ∀ x : ℝ, |x| < 2 * b → |-2 * Real.pi * x| < a := fun x hx => by
    rw [hab]
    calc 2 * Real.pi * |x| < 2 * Real.pi * (2 * b) := by gcongr
      _ = a := by rw [hb]; field_simp; ring
  have hscale : ∀ (j : ℕ) (x : ℝ), |x| ≤ b / 2 ^ j →
      |-2 * Real.pi * x| < a ∧ ω |-2 * Real.pi * x| ≤ ω (a / 2 / 2 ^ j) := by
    intro j x hx
    have h2 : |x| < 2 * b := by
      have : b / 2 ^ j ≤ b := div_le_self hb0.le (one_le_pow₀ (by norm_num))
      linarith
    have h3 : a / 2 / 2 ^ j ≤ a / 2 := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
    refine ⟨hlt x h2, hmono ⟨abs_nonneg _, (hlt x h2).le⟩ ⟨by positivity, by linarith⟩ ?_⟩
    rw [hab]
    calc 2 * Real.pi * |x| ≤ 2 * Real.pi * (b / 2 ^ j) := by gcongr
      _ = _ := by rw [hb]; field_simp; ring
  have hqd : ∀ x : ℝ, x ≠ 0 → |x| < 2 * b → HasDerivAt (fun x => r (-2 * Real.pi * x))
      ((-2 * Real.pi) • (((h (-2 * Real.pi * x) - d) * Complex.I * (Complex.I * (-2 * Real.pi * x : ℝ))
        - k (-2 * Real.pi * x) * Complex.I) / (Complex.I * (-2 * Real.pi * x : ℝ)) ^ 2)) x := by
    intro x h0 hx
    have h2 : HasDerivAt (fun x : ℝ => -2 * Real.pi * x) (-2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 * Real.pi)
    exact (hrd (-2 * Real.pi * x) (by simp [h0, hpi.ne']) (hlt x hx)).scomp x h2
  have hctrl : Cutoff.Control b (fun x => r (-2 * Real.pi * x)) fun j => ω (a / 2 / 2 ^ j) := by
    refine ⟨fun x h0 hx => (hqd x h0 hx).differentiableAt, fun j x h0 hx => ?_, fun j x h0 hx => ?_,
      fun j => ?_, dini_summable ha hmono hω0 hint⟩
    · obtain ⟨h2, h3⟩ := hscale j x hx
      exact (hrb _ (by simp [h0, hpi.ne']) h2).trans h3
    · obtain ⟨h2, h3⟩ := hscale j x hx
      have h4 : |x| < 2 * b := by
        have : b / 2 ^ j ≤ b := div_le_self hb0.le (one_le_pow₀ (by norm_num))
        linarith
      have hp := abs_pos.2 h0
      rw [(hqd x h0 h4).deriv, norm_smul]
      have h5 := hrb' _ (by simp [h0, hpi.ne'] : -2 * Real.pi * x ≠ 0) h2
      have h6 : ‖-2 * Real.pi‖ = 2 * Real.pi := by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_two, abs_of_pos hpi]
      rw [h6]
      calc _ ≤ 2 * Real.pi * (2 * ω |-2 * Real.pi * x| / |-2 * Real.pi * x|) := by gcongr
        _ = 2 * ω |-2 * Real.pi * x| / |x| := by rw [hab]; field_simp
        _ ≤ _ := by gcongr
    · have : a / 2 / 2 ^ j ≤ a / 2 := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
      exact hω0 _ ⟨by positivity, by linarith⟩
  refine integrable_cum_of_control Z.atom_summable hatom hb0 hctrl (d := d) fun x h0 hx => ?_
  rw [Z.GG_eq]
  have h0' : (x : ℂ) ≠ 0 := by exact_mod_cast h0
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  simp only [hr, hk]
  push_cast
  field_simp
  ring

/-- A simple zero at `1` with a boundary derivative satisfying a Dini condition: near `1` the
series has a derivative `Z'` from the closed half-plane, `Z'(1) ≠ 0`, and
`|Z'(1 + iξ) - Z'(1)| ≤ ω(|ξ|)` for a nondecreasing `ω` with `∫₀ᵃ ω(t) dt / t < ∞`. -/
def SimpleZeroDini : Prop :=
  Z.evalC 1 = 0 ∧ ∃ (Z' : ℂ → ℂ) (ω : ℝ → ℝ) (a : ℝ), 0 < a ∧ Z' 1 ≠ 0 ∧
    (∀ s ∈ closedHalfPlane, ‖s - 1‖ < a → HasDerivWithinAt Z.evalC (Z' s) closedHalfPlane s) ∧
    (∀ ξ : ℝ, |ξ| < a → ‖Z' (1 + ξ * Complex.I) - Z' 1‖ ≤ ω |ξ|) ∧
    MonotoneOn ω (Icc 0 a) ∧ IntegrableOn (fun t => ω t / t) (Ioc 0 a)

lemma SimpleZeroDini.fromHalfPlane {Z : GenDirichlet} (h : Z.SimpleZeroDini) :
    Z.SimpleZeroFromHalfPlane := by
  obtain ⟨h1, Z', ω, a, ha, hd, hder, -⟩ := h
  exact ⟨h1, Z' 1, hd, hder 1 (by simp [closedHalfPlane]) (by simpa using ha)⟩

lemma SimpleZeroDini.integrable {Z : GenDirichlet} (h : Z.SimpleZeroDini) :
    Integrable Z.cumulative := by
  obtain ⟨h1, Z', ω, a, ha, hd, hder, hω, hmono, hint⟩ := h
  refine Z.integrable_cumulative_of_dini h1 ha (h := fun ξ => Z' (1 + ξ * Complex.I)) (d := Z' 1)
    (fun ξ hξ => ?_) hω hmono hint
  have hmem : ∀ y : ℝ, (1 + y * Complex.I : ℂ) ∈ closedHalfPlane := fun y => by
    simp [closedHalfPlane]
  have h2 : HasDerivAt (fun y : ℝ => (1 + y * Complex.I : ℂ)) Complex.I ξ := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := ξ)).mul_const Complex.I).const_add 1
    refine this.congr_deriv ?_
    simp
  have h3 := hder _ (hmem ξ) (by simpa using hξ)
  have h4 := HasDerivWithinAt.comp (h₂ := Z.evalC) (h := fun y : ℝ => (1 + y * Complex.I : ℂ))
    (s := univ) ξ h3 h2.hasDerivWithinAt fun y _ => hmem y
  exact hasDerivWithinAt_univ.1 h4

lemma SimpleZeroOfExtension.dini {Z : GenDirichlet} (h : Z.SimpleZeroOfExtension) :
    Z.SimpleZeroDini := by
  obtain ⟨h1, G, hG, hG', he⟩ := h
  -- a ball where `G` is analytic, agrees with the series, and `G'` is Lipschitz at `1`
  have hdd : DifferentiableAt ℂ (deriv G) 1 := hG.deriv.differentiableAt
  obtain ⟨C, hC⟩ := hdd.isBigO_sub.bound
  have he' := eventually_nhdsWithin_iff.1 he
  obtain ⟨a, ha, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hC.and hG.eventually_analyticAt).and he')
  have hC0 : 0 ≤ |C| := abs_nonneg C
  refine ⟨h1, deriv G, fun t => |C| * t, a, ha, hG', fun s hs hsa => ?_, fun ξ hξ => ?_, ?_, ?_⟩
  · have hsb : s ∈ Metric.ball (1 : ℂ) a := by rwa [mem_ball_iff_norm]
    have h2 := (hball s hsb).1.2.differentiableAt.hasDerivAt.hasDerivWithinAt (s := closedHalfPlane)
    refine h2.congr_of_eventuallyEq ?_ ((hball s hsb).2 hs)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hsb)]
      with y hy hyb using (hball y hyb).2 hy
  · have hb : (1 + ξ * Complex.I : ℂ) ∈ Metric.ball (1 : ℂ) a := by
      rw [mem_ball_iff_norm]; simpa using hξ
    refine ((hball _ hb).1.1).trans ?_
    rw [show (1 + ξ * Complex.I - 1 : ℂ) = ξ * Complex.I by ring, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _)
  · intro x _ y _ hxy
    exact mul_le_mul_of_nonneg_left hxy hC0
  · refine (integrableOn_const (C := |C|) (by simp)).congr_fun (fun t ht => ?_) measurableSet_Ioc
    have ht : t ≠ 0 := ht.1.ne'
    field_simp

end GenDirichlet

/-- **Conjecture 1 holds** at simple zeros with a Dini condition on the boundary derivative. -/
theorem conjecture_dini : PereiraPloskerConjecture GenDirichlet.SimpleZeroDini := by
  intro Z _ hZ
  rw [Z.multiplier_iff_integrable hZ.fromHalfPlane]
  exact ⟨fun h => ⟨h, hZ.integrable.integrableOn⟩, fun h => h.1⟩

/-- **Conjecture 1 holds** when a simple zero is that of a holomorphic extension through `1`. -/
theorem conjecture_holomorphic : PereiraPloskerConjecture GenDirichlet.SimpleZeroOfExtension :=
  fun Z hpos hZ => conjecture_dini Z hpos hZ.dini

end PereiraPloskerTrumping
