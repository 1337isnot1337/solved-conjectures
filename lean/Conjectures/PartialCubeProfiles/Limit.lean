import Conjectures.PartialCubeProfiles.Vague
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Limits of visit statistics along ultrafilters -/

open MeasureTheory Set Filter CompactlySupported
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

/-- Functionals with uniform quadratic growth have a limiting measure along an ultrafilter. -/
theorem ultra_measure {ι : Type*} (L : Ultrafilter ι) (T : ι → (Eu d → ℝ) → ℝ) {A : ℝ}
    (hadd : ∀ᶠ i in L, ∀ g g' : Eu d → ℝ, Continuous g → HasCompactSupport g → Continuous g' → HasCompactSupport g' →
      T i (fun y => g y + g' y) = T i g + T i g')
    (hmul : ∀ᶠ i in L, ∀ (a : ℝ) (g : Eu d → ℝ), Continuous g → HasCompactSupport g → T i (fun y => a * g y) = a * T i g)
    (hnn : ∀ᶠ i in L, ∀ g : Eu d → ℝ, Continuous g → HasCompactSupport g → (∀ y, 0 ≤ g y) → 0 ≤ T i g)
    (hA : ∀ y : Eu d, ∀ R : ℝ, 1 ≤ R → ∀ᶠ i in L, ∀ g : Eu d → ℝ, Continuous g → HasCompactSupport g →
      (∀ y, 0 ≤ g y) → (∀ z, g z ≤ indicator (Metric.ball y R) 1 z) → T i g ≤ A * R ^ 2) :
    ∃ m : Measure (Eu d), (∀ g : Eu d → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun i => T i g) L (𝓝 (∫ y, g y ∂m))) ∧
      (∀ y R, 1 ≤ R → m (Metric.ball y R) ≤ ENNReal.ofReal (A * R ^ 2)) ∧
      ∀ c : ℝ≥0∞, (∀ᶠ i in L, ∀ g : Eu d → ℝ, Continuous g → HasCompactSupport g → (∀ y, 0 ≤ g y) → (∀ y, g y ≤ 1) →
        ENNReal.ofReal (T i g) ≤ c) → m univ ≤ c := by
  have hmono : ∀ᶠ i in L, ∀ g g' : Eu d → ℝ, Continuous g → HasCompactSupport g → Continuous g' → HasCompactSupport g' →
      (∀ y, g y ≤ g' y) → T i g ≤ T i g' := by
    filter_upwards [hadd, hmul, hnn] with i h1 h2 h3 g g' a b a' b' hgg
    have e1 := h1 g' (fun y => -1 * g y) a' b' (by fun_prop) (b.mul_left)
    have e2 := h3 (fun y => g' y + -1 * g y) (by fun_prop) (b'.add b.mul_left) fun y => by linarith [hgg y]
    rw [e1, h2 _ _ a b] at e2; linarith
  have hlim : ∀ g : Eu d → ℝ, Continuous g → HasCompactSupport g → ∃ l : ℝ, Tendsto (fun i => T i g) L (𝓝 l) := by
    intro g hg hc
    obtain ⟨M, hM0, hM⟩ := bdd_of_supp hg hc
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball 0
    obtain ⟨χ, h1, h2, h3, h4⟩ := exists_continuous_one_zero_of_isCompact hc.isCompact
      (Metric.isOpen_ball (x := (0 : Eu d)) (ε := max R 1)).isClosed_compl
      (disjoint_compl_right_iff_subset.2 (hR.trans (Metric.ball_subset_ball (le_max_left _ _))))
    have hle : ∀ y, |g y| ≤ M * χ y := fun y => by
      by_cases hy : y ∈ tsupport g
      · rw [h1 hy]; simpa using hM y
      · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]; exact mul_nonneg hM0 (h4 y).1
    have hb : ∀ᶠ i in L, T i g ∈ Icc (-(M * (A * (max R 1) ^ 2))) (M * (A * (max R 1) ^ 2)) := by
      filter_upwards [hmono, hmul, hA 0 (max R 1) (le_max_right _ _)] with i m1 m2 m3
      have k1 := m3 χ χ.continuous h3 (fun y => (h4 y).1) fun z => by
        by_cases hz : z ∈ Metric.ball 0 (max R 1)
        · rw [indicator_of_mem hz]; exact (h4 z).2
        · rw [indicator_of_notMem hz, h2 hz]; rfl
      have k2 := m1 g (fun y => M * χ y) hg hc (by fun_prop) h3.mul_left fun y => (le_abs_self _).trans (hle y)
      have k3 := m1 (fun y => -M * χ y) g (by fun_prop) h3.mul_left hg hc fun y => by
        have := (abs_le.1 (hle y)).1; linarith
      rw [m2 _ _ χ.continuous h3] at k2 k3
      have k4 := mul_le_mul_of_nonneg_left k1 hM0
      constructor <;> linarith
    obtain ⟨l, _, hl⟩ := isCompact_Icc.ultrafilter_le_nhds' (L.map fun i => T i g) hb
    exact ⟨l, hl⟩
  choose l hl using hlim
  let Λ₀ : C_c(Eu d, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => l g g.continuous g.hasCompactSupport
      map_add' := fun g g' => by
        refine tendsto_nhds_unique (hl _ _ _) (((hl g g.continuous g.hasCompactSupport).add
          (hl g' g'.continuous g'.hasCompactSupport)).congr' ?_)
        filter_upwards [hadd] with i hi
        exact (hi g g' g.continuous g.hasCompactSupport g'.continuous g'.hasCompactSupport).symm
      map_smul' := fun a g => by
        refine tendsto_nhds_unique (hl _ _ _) (((hl g g.continuous g.hasCompactSupport).const_mul a).congr' ?_)
        filter_upwards [hmul] with i hi
        exact (hi a g g.continuous g.hasCompactSupport).symm }
  let Λ : C_c(Eu d, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λ₀ fun g hg => by
    refine ge_of_tendsto (hl g g.continuous g.hasCompactSupport) ?_
    filter_upwards [hnn] with i hi
    exact hi g g.continuous g.hasCompactSupport hg
  have key : ∀ g : Eu d → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun i => T i g) L (𝓝 (∫ y, g y ∂(RealRMK.rieszMeasure Λ))) := fun g hg hc => by
    have h1 := RealRMK.integral_rieszMeasure Λ ⟨⟨g, hg⟩, hc⟩
    have h2 : ∫ y, g y ∂(RealRMK.rieszMeasure Λ) = l g hg hc := h1
    rw [h2]; exact hl g hg hc
  have hopen : ∀ (U : Set (Eu d)), IsOpen U → ∀ c : ℝ≥0∞, (∀ᶠ i in L, ∀ g : Eu d → ℝ, Continuous g → HasCompactSupport g →
      (∀ y, 0 ≤ g y) → (∀ z, g z ≤ indicator U 1 z) → ENNReal.ofReal (T i g) ≤ c) → RealRMK.rieszMeasure Λ U ≤ c := by
    intro U hU c hc
    have : (RealRMK.rieszMeasure Λ).Regular := RealRMK.regular_rieszMeasure Λ
    rw [hU.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
      (disjoint_compl_right_iff_subset.2 hKU)
    refine (RealRMK.rieszMeasure_le_of_eq_one Λ (f := ⟨g, g3⟩) (fun y => (g4 y).1) hK fun y hy => g1 hy).trans ?_
    refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp (hl g g.continuous g3)) ?_
    filter_upwards [hc] with i hi
    refine hi g g.continuous g3 (fun y => (g4 y).1) fun z => ?_
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz]; exact (g4 z).2
    · rw [indicator_of_notMem hz, g2 hz]; rfl
  refine ⟨_, key, fun y R hR => hopen _ Metric.isOpen_ball _ ?_, fun c hc => hopen _ isOpen_univ _ ?_⟩
  · filter_upwards [hA y R hR] with i hi g h1 h2 h3 h4
    exact ENNReal.ofReal_le_ofReal (hi g h1 h2 h3 h4)
  · filter_upwards [hc] with i hi g h1 h2 h3 h4
    exact hi g h1 h2 h3 fun y => by simpa using h4 y

/-- A nonnegative profile with energy bound `D` and mass bound `b`. -/
structure Prof (h : Eu d → ℝ) (D : ℝ) (b : ℝ≥0∞) : Prop where
  meas : Measurable h
  nonneg : ∀ x, 0 ≤ h x
  hom : Hom h D
  mass : ∫⁻ x, ENNReal.ofReal (h x ^ 2) ≤ b

/-- A measure of quadratic growth passing the tests is the square of a profile. -/
theorem dual_prof (hd : 3 ≤ d) {m : Measure (Eu d)} {A D : ℝ} {b : ℝ≥0∞} (hA0 : 0 ≤ A)
    (hA : ∀ x R, 1 ≤ R → m (Metric.ball x R) ≤ ENNReal.ofReal (A * R ^ 2))
    (hD : ∀ φ : Eu d → ℝ, Smooth φ → HasCompactSupport φ → ∫ x, tst φ x ∂m ≤ D) (hb : m univ ≤ b) :
    ∃ h, Prof h D b ∧ ∀ g : Eu d → ℝ, ∫ x, g x ∂m = ∫ x, g x * h x ^ 2 := by
  obtain ⟨h, h1, h2, h3, -, -, h6⟩ := dual hd hA0 hA hD
  refine ⟨h, ⟨h1, h2, h3, ?_⟩, fun g => ?_⟩
  · rwa [h6, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hb
  · rw [h6, integral_withDensity_eq_integral_toReal_smul (h1.pow_const 2).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]

/-- **Limits of visit statistics.** -/
theorem visit_limit [NeZero d] (hd : 3 ≤ d) {ι : Type*} (L : Ultrafilter ι)
    {r : ι → ℝ} {x : ι → Site d} {ω : ι → Steps d} {N : ι → ℕ} (hr : Tendsto r L atTop) {A a : ℝ} {b : ℝ≥0∞} (hA0 : 0 ≤ A)
    (hA : ∀ y : Eu d, ∀ R : ℝ, 1 ≤ R → ∀ᶠ i in L, occT (r i) (x i) (ω i) (N i) (indicator (Metric.ball y R) 1) ≤ A * R ^ 2)
    (ht : ∀ φ : Eu d → ℝ, Smooth φ → HasCompactSupport φ → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in L, occT (r i) (x i) (ω i) (N i) (tst φ) / (2 * d) ≤ a + ε)
    (hb : ∀ c > b, ∀ᶠ i in L, ENNReal.ofReal (N i / r i ^ d) ≤ c) :
    ∃ h, Prof h (2 * d * a) b ∧
      (∀ g : Eu d → ℝ, Continuous g → HasCompactSupport g →
        Tendsto (fun i => occT (r i) (x i) (ω i) (N i) g) L (𝓝 (∫ y, g y * h y ^ 2))) ∧
      ∀ (w : Site d → ℝ) (K : Finset (Site d)), IsPat w K →
        (∀ H lam : ℝ, 0 < H → 0 < lam → ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ i in L,
          disc w K (δ * r i) (gridB d δ H) (x i) (ω i) (N i) ≤ lam * r i ^ d) →
        ∀ φ : Eu d → ℝ, Continuous φ → HasCompactSupport φ →
          Tendsto (fun i => trT w (r i) (x i) (ω i) (N i) φ) L
            (𝓝 (∫ y, φ y * (1 - Real.exp (-(capW w K * h y ^ 2))))) := by
  have hr0 := hr.eventually_gt_atTop 0
  obtain ⟨m, h1, h2, h3⟩ := ultra_measure L (fun i => occT (r i) (x i) (ω i) (N i)) (A := A)
    (Eventually.of_forall fun i g g' _ _ _ _ => by simp only [occT, Finset.sum_add_distrib, add_div])
    (Eventually.of_forall fun i a g _ _ => by simp only [occT, ← Finset.mul_sum, mul_div_assoc])
    (by filter_upwards [hr0] with i hi g _ _ hg; exact occT_nonneg hi _ _ _ hg)
    (fun y R hR => by
      filter_upwards [hr0, hA y R hR] with i hi h g _ _ _ hg
      exact (occT_mono hi _ _ _ hg).trans h)
  have hdp : (0 : ℝ) < 2 * d := by have := d_pos (d := d); positivity
  obtain ⟨h, hp, hi⟩ := dual_prof (D := 2 * d * a) (b := b) hd hA0 h2 (fun φ hφ hc => by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      refine le_of_tendsto (h1 _ (tst_cont hφ) (tst_supp hc)) ?_
      filter_upwards [ht φ hφ hc (ε / (2 * d)) (by positivity)] with i hi
      rw [div_le_iff₀ hdp] at hi
      refine hi.trans (le_of_eq ?_)
      field_simp) (le_of_forall_gt_imp_ge_of_dense fun c hc => h3 c (by
      filter_upwards [hr0, hb c hc] with i hi hN g _ _ _ hg
      refine (ENNReal.ofReal_le_ofReal ?_).trans hN
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact (Finset.sum_le_sum fun _ _ => hg _).trans (by simp)))
  simp only [hi] at h1
  refine ⟨h, hp, h1, fun w K hw hdisc φ hφ hc => ?_⟩
  exact hw.ident hr (hp.meas.pow_const 2) (fun y => by positivity) (fun R => ((hp.hom.grow hd).int R)) h1 hdisc hφ hc

end PartialCubeProfiles
