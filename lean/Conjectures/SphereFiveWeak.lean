import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# Weak limits of bounded functions
-/

open MeasureTheory Set Topology Filter

namespace SphereFive

variable {α : Type*} [MeasurableSpace α]

/-- Convergence of all integrals against integrable functions. -/
def Weak {ι : Type*} (μ : Measure α) (l : Filter ι) (φ : ι → α → ℝ) (f : α → ℝ) : Prop :=
  ∀ η, Integrable η μ → Tendsto (fun i => ∫ x, φ i x*η x ∂μ) l (𝓝 (∫ x, f x*η x ∂μ))

theorem bdd_mul_int {μ : Measure α} {φ η : α → ℝ} (hm : Measurable φ) (h : ∀ x, |φ x| ≤ 1)
    (hη : Integrable η μ) : Integrable (fun x => φ x*η x) μ :=
  hη.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall h)

theorem bdd_int_le {μ : Measure α} {φ η : α → ℝ} (h : ∀ x, |φ x| ≤ 1)
    (hη : Integrable η μ) : |∫ x, φ x*η x ∂μ| ≤ ∫ x, |η x| ∂μ := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hη.abs (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h x)

theorem weak_limit_finite (ν : Measure α) [IsFiniteMeasure ν] [IsSeparable ν] {φ : ℕ → α → ℝ}
    (hm : ∀ n, Measurable (φ n)) (h0 : ∀ n x, 0 ≤ φ n x) (h1 : ∀ n x, φ n x ≤ 1) :
    ∃ (ψ : ℕ → ℕ) (f : α → ℝ), StrictMono ψ ∧ Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      Weak ν atTop (fun n => φ (ψ n)) f := by
  have hb (n : ℕ) (x : α) : |φ n x| ≤ 1 := abs_le.mpr ⟨by linarith [h0 n x], h1 n x⟩
  have hL (n : ℕ) : MemLp (φ n) 2 ν :=
    MemLp.of_bound (hm n).aestronglyMeasurable 1 (Eventually.of_forall (hb n))
  let X : ℕ → Lp ℝ 2 ν := fun n => (hL n).toLp
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, ‖X n‖ ≤ C := by
    refine ⟨((ν univ)^((2:ENNReal).toReal)⁻¹*ENNReal.ofReal 1).toReal, fun n => ?_⟩
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_mono (by finiteness) ?_
    exact eLpNorm_le_of_ae_bound (hm n).aestronglyMeasurable (Eventually.of_forall (hb n))
  have hp : Fact ((2:ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hS : TopologicalSpace.SeparableSpace (Lp ℝ 2 ν) :=
    @TopologicalSpace.SecondCountableTopology.to_separableSpace _ _ Lp.SecondCountableTopology
  obtain ⟨a, -, ψ, hψ, ha⟩ := WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 ν) 0 C
    (x := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (Lp ℝ 2 ν) (X n)))
    (fun n => by simpa using hC n)
  let F : Lp ℝ 2 ν := (InnerProductSpace.toDual ℝ (Lp ℝ 2 ν)).symm (WeakDual.toStrongDual a)
  have hF (η : α → ℝ) (hη : MemLp η 2 ν) :
      Tendsto (fun n => ∫ x, φ (ψ n) x*η x ∂ν) atTop (𝓝 (∫ x, F x*η x ∂ν)) := by
    have h2 := (WeakDual.eval_continuous (hη.toLp)).tendsto a |>.comp ha
    have h3 : a hη.toLp = ∫ x, F x*η x ∂ν := by
      have : a hη.toLp = inner ℝ F hη.toLp := by
        rw [InnerProductSpace.toDual_symm_apply]; rfl
      rw [this, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hη.coeFn_toLp] with x hx
      rw [hx]; simp [mul_comm]
    rw [← h3]
    refine h2.congr fun n => ?_
    change inner ℝ (X (ψ n)) hη.toLp = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hη.coeFn_toLp, (hL (ψ n)).coeFn_toLp] with x hx hy
    rw [hx, hy]; simp [mul_comm]
  have hset (S : Set α) (hS : MeasurableSet S) :
      Tendsto (fun n => ∫ x in S, φ (ψ n) x ∂ν) atTop (𝓝 (∫ x in S, F x ∂ν)) := by
    have h2 := hF (S.indicator 1) (memLp_indicator_const 2 hS.nullMeasurableSet 1
      (Or.inr (measure_ne_top _ _)))
    have e (g : α → ℝ) : ∫ x, g x*S.indicator 1 x ∂ν = ∫ x in S, g x ∂ν := by
      rw [← integral_indicator hS]; congr 1; ext x; by_cases h : x ∈ S <;> simp [h]
    simpa only [e] using h2
  have Fi : Integrable F ν := (Lp.memLp F).integrable (by norm_num)
  have pi (n : ℕ) : Integrable (φ n) ν := (hL n).integrable (by norm_num)
  have F0 : (fun _ => (0:ℝ)) ≤ᵐ[ν] F := ae_nonneg_of_forall_setIntegral_nonneg Fi fun S hS _ =>
    ge_of_tendsto' (hset S hS) fun n => setIntegral_nonneg hS fun x _ => h0 _ x
  have F1 : F ≤ᵐ[ν] fun _ => 1 := ae_le_of_forall_setIntegral_le Fi (integrable_const 1)
    fun S hS _ => le_of_tendsto' (hset S hS) fun n =>
      setIntegral_mono (pi _).integrableOn (integrable_const 1).integrableOn fun x => h1 _ x
  let G := (Lp.aestronglyMeasurable F).mk F
  have hG : Measurable G := (Lp.aestronglyMeasurable F).stronglyMeasurable_mk.measurable
  let f : α → ℝ := fun x => max 0 (min 1 (G x))
  have hfF : f =ᵐ[ν] F := by
    filter_upwards [F0, F1, (Lp.aestronglyMeasurable F).ae_eq_mk] with x a b c
    have c' : G x = F x := c.symm
    change max 0 (min 1 (G x)) = F x
    rw [c', min_eq_right b, max_eq_right a]
  have f0 (x : α) : 0 ≤ f x := le_max_left _ _
  have f1 (x : α) : f x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have fb (x : α) : |f x| ≤ 1 := abs_le.mpr ⟨by linarith [f0 x], f1 x⟩
  have fm : Measurable f := measurable_const.max (measurable_const.min hG)
  refine ⟨ψ, f, hψ, fm, f0, f1, fun η hη => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs, hs2⟩ := (memLp_one_iff_integrable.mpr hη).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ε := ENNReal.ofReal (ε/4)) (by simpa using hε)
  have hsi : Integrable s ν := memLp_one_iff_integrable.mp hs2
  have hd : ∫ x, |η x-s x| ∂ν < ε/4 := by
    have h2 : eLpNorm (η-⇑s) 1 ν = ENNReal.ofReal (∫ x, |η x-s x| ∂ν) := by
      rw [eLpNorm_one_eq_lintegral_enorm (hη.sub hsi).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm (hη.sub hsi)]
      rfl
    rw [h2] at hs
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hs
  have h2 := hF s (s.memLp_of_isFiniteMeasure 2 ν)
  have e : ∫ x, F x*s x ∂ν = ∫ x, f x*s x ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hfF] with x hx
    rw [hx]
  rw [e] at h2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h2 (ε/4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  have split (g : α → ℝ) (gm : Measurable g) (gb : ∀ x, |g x| ≤ 1) :
      ∫ x, g x*η x ∂ν = ∫ x, g x*s x ∂ν+∫ x, g x*(η x-s x) ∂ν := by
    have h := integral_add (bdd_mul_int gm gb hsi) (bdd_mul_int gm gb (hη.sub hsi))
    simp only [Pi.sub_apply] at h
    rw [← h]
    congr 1; ext x; ring
  rw [split _ (hm _) (hb _), split _ fm fb]
  have a := (bdd_int_le (hb (ψ n)) (hη.sub hsi)).trans_lt hd
  have b := (bdd_int_le fb (hη.sub hsi)).trans_lt hd
  simp only [Pi.sub_apply] at a b
  rw [abs_lt] at a b h3 ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, h3.1, h3.2]

theorem weak_limit (μ : Measure α) [SigmaFinite μ] [MeasurableSpace.CountablyGenerated α]
    {φ : ℕ → α → ℝ}
    (hm : ∀ n, Measurable (φ n)) (h0 : ∀ n x, 0 ≤ φ n x) (h1 : ∀ n x, φ n x ≤ 1) :
    ∃ (ψ : ℕ → ℕ) (f : α → ℝ), StrictMono ψ ∧ Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      Weak μ atTop (fun n => φ (ψ n)) f := by
  obtain ⟨ψ, f, a, b, c, d, h⟩ := weak_limit_finite μ.toFinite hm h0 h1
  refine ⟨ψ, f, a, b, c, d, fun η hη => ?_⟩
  have hac : μ ≪ μ.toFinite := absolutelyContinuous_toFinite μ
  have h2 := h (fun x => (μ.rnDeriv μ.toFinite x).toReal*η x)
    ((integrable_rnDeriv_smul_iff hac).mpr hη)
  have e (g : α → ℝ) : ∫ x, g x*((μ.rnDeriv μ.toFinite x).toReal*η x) ∂μ.toFinite =
      ∫ x, g x*η x ∂μ := by
    rw [← integral_toReal_rnDeriv_mul hac]
    congr 1; ext x; ring
  simpa only [e] using h2

theorem weak_limits {κ : Type*} [Finite κ] (μ : Measure α) [SigmaFinite μ]
    [MeasurableSpace.CountablyGenerated α] {φ : ℕ → κ → α → ℝ}
    (hm : ∀ n i, Measurable (φ n i)) (h0 : ∀ n i x, 0 ≤ φ n i x) (h1 : ∀ n i x, φ n i x ≤ 1) :
    ∃ (ψ : ℕ → ℕ) (f : κ → α → ℝ), StrictMono ψ ∧ ∀ i, Measurable (f i) ∧ (∀ x, 0 ≤ f i x) ∧
      (∀ x, f i x ≤ 1) ∧ Weak μ atTop (fun n => φ (ψ n) i) (f i) := by
  classical
  have := Fintype.ofFinite κ
  have key (s : Finset κ) : ∃ (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ i ∈ s, ∃ f : α → ℝ, Measurable f ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧ Weak μ atTop (fun n => φ (ψ n) i) f := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | insert j s hj ih =>
      obtain ⟨ψ, hψ, h⟩ := ih
      obtain ⟨θ, f, a, b, c, d, e⟩ := weak_limit μ (φ := fun n => φ (ψ n) j) (fun n => hm _ _)
        (fun n => h0 _ _) (fun n => h1 _ _)
      refine ⟨ψ ∘ θ, hψ.comp a, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨f, b, c, d, e⟩
      · obtain ⟨g, b', c', d', e'⟩ := h i hi
        exact ⟨g, b', c', d', fun η hη => (e' η hη).comp a.tendsto_atTop⟩
  obtain ⟨ψ, hψ, h⟩ := key Finset.univ
  choose f hf using fun i => h i (Finset.mem_univ i)
  exact ⟨ψ, f, hψ, hf⟩

end SphereFive
