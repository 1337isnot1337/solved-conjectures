import Conjectures.RuzsaUniformDensityFourier
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Group.AddCircle

/-! From character averages to probabilities of continuity sets on the torus. -/

noncomputable section
namespace Conjectures.Ruzsa
open Finset Filter MeasureTheory UnitAddTorus
open scoped BigOperators Topology ENNReal

variable {Ω : Type*} [Fintype Ω]

def empirical {A X : Type*} [Fintype A] [Nonempty A] [MeasurableSpace X] (x : A → X) :
    ProbabilityMeasure X :=
  ⟨(Fintype.card A : ℝ≥0∞)⁻¹ • ∑ a, Measure.dirac (x a), ⟨by
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp [ENNReal.inv_mul_cancel, Fintype.card_ne_zero]⟩⟩

theorem empirical_integral {A X : Type*} [Fintype A] [Nonempty A] [MeasurableSpace X]
    [MeasurableSingletonClass X] (x : A → X) (f : X → ℂ) :
    (∫ z, f z ∂(empirical x : Measure X)) = 𝔼 a, f (x a) := by
  unfold empirical
  simp only [ProbabilityMeasure.coe_mk, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul]
  rw [integral_finsetSum_measure (μ := fun a => Measure.dirac (x a)) (f := f) (fun _ _ => integrable_dirac (by simp)), Fintype.expect_eq_sum_div_card]
  simp [integral_dirac, div_eq_inv_mul]

private theorem test_bound (μ : ProbabilityMeasure (UnitAddTorus Ω))
    (f g : C(UnitAddTorus Ω, ℂ)) :
    dist (∫ z, f z ∂(μ : Measure _)) (∫ z, g z ∂(μ : Measure _)) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := (μ : Measure _)) (f := fun z => f z - g z)
      (Eventually.of_forall (fun z => (f-g).norm_coe_le_norm z)))

/-- The trigonometric polynomials are uniformly dense on a finite torus. -/
theorem torusWeyl (μ : ℕ → ProbabilityMeasure (UnitAddTorus Ω))
    (h : ∀ w : Ω → ℤ, Tendsto (fun n => ∫ z, mFourier w z ∂(μ n : Measure _))
      atTop (𝓝 (∫ z, mFourier w z))) :
    Tendsto μ atTop (𝓝 (⟨volume, inferInstance⟩ : ProbabilityMeasure (UnitAddTorus Ω))) := by
  let F (ν : ProbabilityMeasure (UnitAddTorus Ω)) (f : C(UnitAddTorus Ω, ℂ)) :=
    ∫ z, f z ∂(ν : Measure _)
  let ν : ProbabilityMeasure (UnitAddTorus Ω) := ⟨volume, inferInstance⟩
  have hadd (ρ : ProbabilityMeasure (UnitAddTorus Ω)) (f g : C(UnitAddTorus Ω, ℂ)) :
      F ρ (f+g) = F ρ f + F ρ g := by
    exact integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hsmul (ρ : ProbabilityMeasure (UnitAddTorus Ω)) (a : ℂ) (f : C(UnitAddTorus Ω, ℂ)) :
      F ρ (a • f) = a * F ρ f := integral_const_mul _ _
  have hd (g : C(UnitAddTorus Ω, ℂ)) (hg : g ∈ Submodule.span ℂ (Set.range mFourier)) :
      Tendsto (fun n => F (μ n) g) atTop (𝓝 (F ν g)) := by
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨w,rfl⟩ := hg; exact h w
    | zero => simp [F]
    | add f g _ _ hf hg => simp only [hadd]; exact hf.add hg
    | smul a g _ hg => simp only [hsmul]; exact hg.const_mul a
  have all (f : C(UnitAddTorus Ω, ℂ)) :
      Tendsto (fun n => F (μ n) f) atTop (𝓝 (F ν f)) := by
    have hc : f ∈ closure (↑(Submodule.span ℂ (Set.range (mFourier (d := Ω)))) : Set C(UnitAddTorus Ω, ℂ)) := by
      rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]; exact Submodule.mem_top
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hc (ε/3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp (hd g hg) (ε/3) (by positivity)] with n hn
    have h₁ : dist (F (μ n) f) (F (μ n) g) ≤ dist f g := test_bound _ _ _
    have h₂ : dist (F ν g) (F ν f) ≤ dist f g := by rw [dist_comm f g]; exact test_bound _ _ _
    exact (dist_triangle4 _ (F (μ n) g) (F ν g) _).trans_lt (by linarith)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g : C(UnitAddTorus Ω, ℂ) := ⟨fun z => f z, by fun_prop⟩
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (all g)
  simpa [Function.comp_def, F, g, ν, integral_complex_ofReal] using ht

theorem cubeLaw {s : ℕ} (hs : 0 < s) (center : ∀ n, Cyclic n → UnitAddCircle) :
    Tendsto (fun n => empirical (verticals (s := s) (center n))) atTop
      (𝓝 (⟨volume, inferInstance⟩ : ProbabilityMeasure (UnitAddTorus (PairVertex s)))) := by
  apply torusWeyl
  intro w
  simp only [empirical_integral]
  exact cubeWeyl hs center w

end Conjectures.Ruzsa
