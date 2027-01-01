import Conjectures.PartialCubeProfiles.Cut
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Energy bound from the tests, smooth case

If a smooth bounded density of quadratic growth passes all the tests `-Δφ - |∇φ|²` at level `D`, then
the gradient energy of its square root is at most `D`. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PartialCubeProfiles

variable {d : ℕ}

/-- Fatou's lemma for real functions. -/
lemma fatou_real {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {u : ι → α → ℝ} {v : α → ℝ} {c : ℝ}
    (h0 : ∀ n x, 0 ≤ u n x) (hi : ∀ n, Integrable (u n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) l (𝓝 (v x))) {C : ι → ℝ} (hC : Tendsto C l (𝓝 c))
    (hb : ∀ᶠ n in l, ∫ x, u n x ∂μ ≤ C n) : Integrable v μ ∧ ∫ x, v x ∂μ ≤ c := by
  have hv0 : ∀ᵐ x ∂μ, 0 ≤ v x := by
    filter_upwards [hlim] with x hx using ge_of_tendsto' hx fun n => h0 n x
  have hm : AEStronglyMeasurable v μ := aestronglyMeasurable_of_tendsto_ae l (fun n => (hi n).1) hlim
  have h1 : ∫⁻ x, ENNReal.ofReal (v x) ∂μ ≤ ENNReal.ofReal c := by
    have h2 : ∫⁻ x, ENNReal.ofReal (v x) ∂μ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (u n x)) l ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hlim] with x hx
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
    rw [h2]
    refine (lintegral_liminf_le' fun n => (hi n).1.aemeasurable.ennreal_ofReal).trans ?_
    have h3 : Tendsto (fun n => ENNReal.ofReal (C n)) l (𝓝 (ENNReal.ofReal c)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hC
    rw [← h3.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [hb] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (h0 n))]
    exact ENNReal.ofReal_le_ofReal hn
  have hint : Integrable v μ := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hv0]; exact h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hc : 0 ≤ c := ge_of_tendsto hC (hb.mono fun n hn => (integral_nonneg (h0 n)).trans hn)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hv0] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 h1

lemma sq_supp {ψ : Eu d → ℝ} (h : HasCompactSupport ψ) : HasCompactSupport fun x => ψ x ^ 2 :=
  h.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)

/-- Integration by parts against a smooth function. -/
lemma ibp {φ f : Eu d → ℝ} (h : Smooth φ) (hc : HasCompactSupport φ) (hf : Smooth f) (i : Fin d) :
    ∫ x, f x * pd i φ x = -∫ x, pd i f x * φ x := by
  have c1 := (pd_smooth h i).continuous
  have c2 := (pd_smooth hf i).continuous
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := ev i) ?_ ?_ ?_ (fun x _ => hf.diff x)
    fun x _ => h.diff x
  · exact (c2.mul h.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hf.continuous.mul c1).integrable_of_hasCompactSupport (pd_supp hc i).mul_left
  · exact (hf.continuous.mul h.continuous).integrable_of_hasCompactSupport hc.mul_left

lemma int_cs {φ f : Eu d → ℝ} (h : Continuous φ) (hc : HasCompactSupport φ) (hf : Continuous f) :
    Integrable fun x => φ x * f x := (h.mul hf).integrable_of_hasCompactSupport hc.mul_right

lemma int_tst {φ f : Eu d → ℝ} (h : Smooth φ) (hc : HasCompactSupport φ) (hf : Smooth f) :
    ∫ x, tst φ x * f x = ∫ x, (∑ i, pd i φ x * pd i f x - gsq φ x * f x) := by
  have a1 : ∀ i, Integrable fun x => pd i (pd i φ) x * f x := fun i =>
    int_cs (pd_smooth (pd_smooth h i) i).continuous (pd_supp (pd_supp hc i) i) hf.continuous
  have a2 : ∀ i, Integrable fun x => pd i φ x * pd i f x := fun i =>
    int_cs (pd_smooth h i).continuous (pd_supp hc i) (pd_smooth hf i).continuous
  have a3 : Integrable fun x => gsq φ x * f x := int_cs (gsq_cont h) (gsq_supp hc) hf.continuous
  have e1 : ∀ x, tst φ x * f x = -∑ i, pd i (pd i φ) x * f x - gsq φ x * f x := fun x => by
    rw [tst, lap, sub_mul, neg_mul, Finset.sum_mul]
  simp only [e1]
  have a4 : Integrable fun x => -∑ i, pd i (pd i φ) x * f x := (integrable_finsetSum _ fun i _ => a1 i).neg
  rw [integral_sub a4 a3,
    integral_sub (integrable_finsetSum _ fun i _ => a2 i) a3, integral_neg,
    integral_finsetSum _ fun i _ => a1 i, integral_finsetSum _ fun i _ => a2 i, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := ibp (pd_smooth h i) (pd_supp hc i) hf i
  simp only [mul_comm (pd i (pd i φ) _) _, this, neg_neg]
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

/-- The scalar inequality behind the choice of the test function. -/
lemma scalar_ineq {ψ a b f w G η K : ℝ} (hψ1 : ψ ^ 2 ≤ 1) (hf : 0 ≤ f) (hfw : f ≤ w)
    (hw : 0 < w) (hη : 0 < η) (hG : G ^ 2 * w ≤ K * f) :
    (1 - 2 * η) * (ψ ^ 2 * (a ^ 2 / (4 * w))) - ((8 / η + 4) * K) * (b ^ 2 * f) ≤
      (ψ ^ 2 * (a / (2 * w)) + 2 * ψ * G * b) * a - (ψ ^ 2 * (a / (2 * w)) + 2 * ψ * G * b) ^ 2 * f := by
  set X := ψ * a / (2 * w) with hX
  set Y := 2 * G * b with hY
  have e1 : ψ ^ 2 * (a / (2 * w)) + 2 * ψ * G * b = ψ * (X + Y) := by rw [hX, hY]; ring
  have e2 : ψ ^ 2 * (a ^ 2 / (4 * w)) = w * X ^ 2 := by rw [hX]; field_simp; ring
  have e3 : ψ * (X + Y) * a = 2 * w * X ^ 2 + 2 * w * (X * Y) := by
    have : ψ * a = 2 * w * X := by rw [hX]; field_simp
    linear_combination (X + Y) * this
  rw [e1, e2, e3]
  have h1 : (ψ * (X + Y)) ^ 2 * f ≤ (X + Y) ^ 2 * f := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hψ1) hf
  have h2 : Y ^ 2 * w ≤ 4 * K * (b ^ 2 * f) := by
    rw [hY]; nlinarith [mul_le_mul_of_nonneg_left hG (_root_.sq_nonneg b)]
  have h3 : (X + Y) ^ 2 ≤ (1 + η) * X ^ 2 + (1 + 1 / η) * Y ^ 2 := by
    have : 0 ≤ (η * X - Y) ^ 2 / η := by positivity
    have e : (1 + η) * X ^ 2 + (1 + 1 / η) * Y ^ 2 - (X + Y) ^ 2 = (η * X - Y) ^ 2 / η := by field_simp; ring
    linarith
  have h4 : (X + Y) ^ 2 * f ≤ ((1 + η) * X ^ 2 + (1 + 1 / η) * Y ^ 2) * w :=
    mul_le_mul h3 hfw hf (by positivity)
  have h5 : -(2 * (X * Y)) ≤ η * X ^ 2 + 1 / η * Y ^ 2 := by
    have : 0 ≤ (η * X + Y) ^ 2 / η := by positivity
    have e : η * X ^ 2 + 1 / η * Y ^ 2 + 2 * (X * Y) = (η * X + Y) ^ 2 / η := by field_simp; ring
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 hw.le
  have h7 : (1 + 2 / η) * (Y ^ 2 * w) ≤ (1 + 2 / η) * (4 * K * (b ^ 2 * f)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h8 : (8 / η + 4) * K * (b ^ 2 * f) = (1 + 2 / η) * (4 * K * (b ^ 2 * f)) := by ring
  have h9 : (1 + 2 / η) * (Y ^ 2 * w) = Y ^ 2 * w + 2 * (1 / η * Y ^ 2 * w) := by ring
  rw [h8]; nlinarith

theorem energy_of_tests {f : Eu d → ℝ} (hf : Smooth f) {A : ℝ} (hg : Grow volume f A) {B : ℝ}
    (hB : ∀ x, f x ≤ B) {D : ℝ}
    (hD : ∀ φ : Eu d → ℝ, Smooth φ → HasCompactSupport φ → ∫ x, tst φ x * f x ≤ D) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => gsq f x / (4 * (f x + ε))) ∧ ∫ x, gsq f x / (4 * (f x + ε)) ≤ D := by
  have hB0 : 0 ≤ B := (hg.nonneg 0).trans (hB 0)
  have hw : ∀ x, 0 < f x + ε := fun x => by linarith [hg.nonneg x]
  set G : Eu d → ℝ := fun x => 1 / 2 * (Real.log (f x + ε) - Real.log ε) with hGdef
  have hG : Smooth G := contDiff_const.mul (((hf.add contDiff_const).log fun x => (hw x).ne').sub contDiff_const)
  have hGd : ∀ i x, pd i G x = pd i f x / (2 * (f x + ε)) := fun i x => by
    have h1 : HasDerivAt (fun t : ℝ => 1 / 2 * (Real.log (t + ε) - Real.log ε)) (1 / 2 * (1 / (f x + ε))) (f x) :=
      ((((hasDerivAt_id (f x)).add_const ε).log (hw x).ne').sub_const _).const_mul _
    rw [hGdef, pd_comp (hf.diff x) h1]; field_simp
  have hG2 : ∀ x, G x ^ 2 * (f x + ε) ≤ B * (B + ε) / (4 * ε ^ 2) * f x := fun x => by
    have h0 := hg.nonneg x
    have h1 : 0 ≤ G x := by
      have := Real.log_le_log hε (le_add_of_nonneg_left h0 : ε ≤ f x + ε)
      simp only [G]; linarith
    have h2 : G x ≤ f x / (2 * ε) := by
      have h3 : Real.log (f x + ε) - Real.log ε = Real.log ((f x + ε) / ε) := (Real.log_div (hw x).ne' hε.ne').symm
      have h4 := Real.log_le_sub_one_of_pos (div_pos (hw x) hε)
      have h5 : (f x + ε) / ε - 1 = f x / ε := by field_simp; ring
      have h6 : f x / (2 * ε) = 1 / 2 * (f x / ε) := by field_simp
      simp only [G]; rw [h3, h6]; linarith
    calc G x ^ 2 * (f x + ε) ≤ (f x / (2 * ε)) ^ 2 * (B + ε) := by
          gcongr; exact hB x
      _ = f x * (f x * (B + ε) / (4 * ε ^ 2)) := by field_simp; ring
      _ ≤ f x * (B * (B + ε) / (4 * ε ^ 2)) := by gcongr; exact hB x
      _ = _ := by ring
  set K := B * (B + ε) / (4 * ε ^ 2)
  set u : Eu d → ℝ := fun x => gsq f x / (4 * (f x + ε)) with hu
  have hu0 : ∀ x, 0 ≤ u x := fun x => div_nonneg (gsq_nonneg _ _) (by linarith [hw x])
  have huc : Continuous u := (gsq_cont hf).div (by have := hf.continuous; fun_prop) fun x => by linarith [hw x]
  have main : ∀ η : ℝ, 0 < η → ∀ T : ℕ, 0 < T →
      (1 - 2 * η) * ∫ x, lc T x ^ 2 * u x ≤ D + (8 / η + 4) * K * (9 * chiM d * A / T) := by
    intro η hη T hT
    set ψ : Eu d → ℝ := lc T
    have hψ : Smooth ψ := lc_smooth T
    have hψc : HasCompactSupport ψ := lc_supp T
    set φ : Eu d → ℝ := fun x => ψ x ^ 2 * G x with hφ
    have hφs : Smooth φ := (hψ.pow 2).mul hG
    have hψ2 : HasCompactSupport fun x => ψ x ^ 2 := sq_supp hψc
    have hφc : HasCompactSupport φ := hψ2.mul_right
    have hφd : ∀ i x, pd i φ x = ψ x ^ 2 * (pd i f x / (2 * (f x + ε))) + 2 * ψ x * G x * pd i ψ x := by
      intro i x
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * ψ x) (ψ x) := by simpa using hasDerivAt_pow 2 (ψ x)
      rw [hφ, pd_mul (φ := fun y => ψ y ^ 2) ((hψ.diff x).pow 2) (hG.diff x), hGd, pd_comp (hψ.diff x) h1]; ring
    have h1 := hD φ hφs hφc
    rw [int_tst hφs hφc hf] at h1
    have h2 : ∀ x, (1 - 2 * η) * (ψ x ^ 2 * u x) - (8 / η + 4) * K * (gsq ψ x * f x) ≤
        ∑ i, pd i φ x * pd i f x - gsq φ x * f x := fun x => by
      have h3 : ∀ i, _ := fun i => scalar_ineq (ψ := ψ x) (a := pd i f x) (b := pd i ψ x) (f := f x)
        (w := f x + ε) (G := G x) (η := η) (K := K) (pow_le_one₀ (lc_nonneg T x) (lc_le_one T x))
        (hg.nonneg x) (by linarith) (hw x) hη (hG2 x)
      have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
      simp only [← hφd] at h4
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div] at h4
      exact h4
    have i1 : Integrable fun x => ψ x ^ 2 * u x := int_cs (hψ.pow 2).continuous hψ2 huc
    have i2 : Integrable fun x => gsq ψ x * f x := int_cs (gsq_cont hψ) (gsq_supp hψc) hf.continuous
    have i3 : Integrable fun x => ∑ i, pd i φ x * pd i f x - gsq φ x * f x :=
      (integrable_finsetSum _ fun i _ => int_cs (pd_smooth hφs i).continuous (pd_supp hφc i)
        (pd_smooth hf i).continuous).sub (int_cs (gsq_cont hφs) (gsq_supp hφc) hf.continuous)
    have h5 := integral_mono ((i1.const_mul (1 - 2 * η)).sub (i2.const_mul ((8 / η + 4) * K))) i3 h2
    have e5 : ∫ x, ((1 - 2 * η) * (ψ x ^ 2 * u x) - (8 / η + 4) * K * (gsq ψ x * f x)) =
        (1 - 2 * η) * (∫ x, ψ x ^ 2 * u x) - (8 / η + 4) * K * ∫ x, gsq ψ x * f x := by
      rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
    have h6 : (8 / η + 4) * K * ∫ x, gsq ψ x * f x ≤ (8 / η + 4) * K * (9 * chiM d * A / T) :=
      mul_le_mul_of_nonneg_left (hg.lc_cost hT) (by positivity)
    have h7 := e5 ▸ h5
    linarith
  have hlim : ∀ x, Tendsto (fun T : ℕ => lc T x ^ 2 * u x) atTop (𝓝 (u x)) := fun x => by
    simpa using ((lc_tendsto x).pow 2).mul_const (u x)
  have hint : ∀ T : ℕ, Integrable fun x => lc T x ^ 2 * u x := fun T =>
    int_cs ((lc_smooth T).pow 2).continuous (sq_supp (lc_supp T)) huc
  have hη : ∀ η : ℝ, 0 < η → η < 1 / 2 → Integrable u ∧ ∫ x, u x ≤ D / (1 - 2 * η) := fun η h1 h2 => by
    have h3 : 0 < 1 - 2 * η := by linarith
    have hT : Tendsto (fun T : ℕ => (D + (8 / η + 4) * K * (9 * chiM d * A / T)) / (1 - 2 * η)) atTop
        (𝓝 ((D + (8 / η + 4) * K * 0) / (1 - 2 * η))) :=
      (((tendsto_const_div_atTop_nhds_zero_nat _).const_mul _).const_add _).div_const _
    rw [mul_zero, add_zero] at hT
    refine fatou_real (fun T x => mul_nonneg (by positivity) (hu0 x)) hint (ae_of_all _ hlim) hT ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [le_div_iff₀ h3, mul_comm]; exact main η h1 T hT
  refine ⟨(hη (1 / 4) (by norm_num) (by norm_num)).1, ?_⟩
  have h1 : Tendsto (fun η : ℝ => D / (1 - 2 * η)) (𝓝[>] 0) (𝓝 (D / (1 - 2 * 0))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact tendsto_const_nhds.div ((tendsto_id.const_mul 2).const_sub 1) (by norm_num)
  rw [mul_zero, sub_zero, div_one] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η h2 using (hη η h2.1 h2.2).2

end PartialCubeProfiles
