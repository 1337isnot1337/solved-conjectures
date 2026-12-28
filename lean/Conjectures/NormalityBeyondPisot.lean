import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Conditional digit tails in the normality argument

The last step of `results/normality-beyond-pisot/BRANCHES.md`, §3. The first
coordinate packages the scale, digit-tail distribution and intercept. The second
coordinate is the digit tail. The auxiliary counting measures on the first
coordinate need not be dominated by its actual law or have uniformly bounded mass.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BoundedContinuousFunction ENNReal NNReal

namespace NormalityBeyondPisot

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Passing to the limit requires only convergence of total masses. The
truncations are submeasures of the limit and need not be nested. -/
lemma ac_of_full_mass {μ ν : Measure A} [IsFiniteMeasure μ] (p : ℕ → Measure A)
    (hle : ∀ m, p m ≤ μ) (hac : ∀ m, p m ≪ ν)
    (hmass : Tendsto (fun m => p m univ) atTop (𝓝 (μ univ))) : μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro s hs hzero
  have h : μ univ ≤ μ sᶜ := by
    refine le_of_tendsto' hmass fun m => ?_
    have hm := measure_add_measure_compl (μ := p m) hs
    rw [hac m hzero, zero_add] at hm
    exact hm.symm.le.trans (Measure.le_iff'.mp (hle m) _)
  have h' := measure_compl hs.compl (measure_ne_top μ _)
  rwa [compl_compl, tsub_eq_zero_of_le h] at h'

/-- Domination against all bounded continuous nonnegative tests implies
domination of the finite Borel measures on a metrizable space. -/
lemma le_of_continuous_tests [TopologicalSpace A] [TopologicalSpace.PseudoMetrizableSpace A]
    [BorelSpace A] {μ ν : Measure A} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : A →ᵇ ℝ≥0, (∫⁻ x, f x ∂μ) ≤ ∫⁻ x, f x ∂ν) : μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ s)]
  refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK => ?_
  have hlim := HasOuterApproxClosed.tendsto_lintegral_apprSeq hK ν
  exact (le_of_tendsto_of_tendsto'
    (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK μ) hlim
    (fun n => h (hK.apprSeq n))).trans (measure_mono hKs)

section

variable [StandardBorelSpace B] [Nonempty B]

/-- Equation (2) from the marginal bounds after (6). Each truncation is
dominated by a possibly different measure of listed intercepts times the same
digit-tail kernel. The conclusion uses the law of the *sampled* intercept. -/
theorem branch_absolute_continuity {P : Measure (A × B)} [IsFiniteMeasure P]
    (κ : Kernel A B) (p : ℕ → Measure (A × B)) (R : ℕ → Measure A)
    [∀ m, IsFiniteMeasure (R m)]
    (hle : ∀ m, p m ≤ P) (hdom : ∀ m, p m ≤ R m ⊗ₘ κ)
    (hmass : Tendsto (fun m => p m univ) atTop (𝓝 (P univ))) :
    P ≪ P.fst ⊗ₘ κ := by
  refine ac_of_full_mass p hle (fun m => ?_) hmass
  let : IsFiniteMeasure (p m) := isFiniteMeasure_of_le P (hle m)
  have hdis := (p m).disintegrate (p m).condKernel
  have h : (p m).fst ⊗ₘ (p m).condKernel ≪ R m ⊗ₘ κ := by
    rw [hdis]
    exact (hdom m).absolutelyContinuous
  have hown := Measure.absolutelyContinuous_compProd_of_compProd h
  rw [hdis] at hown
  exact hown.trans ((Measure.fst_mono (hle m)).absolutelyContinuous.compProd_left κ)

/-- The continuous-test version used after passing (6) to the limit. The
right hand side lists candidate intercepts with multiplicity and integrates
out the tail. There is no requirement that this list determine the intercept. -/
theorem branch_of_continuous_tests [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace.PseudoMetrizableSpace (A × B)] [BorelSpace (A × B)]
    {P : Measure (A × B)} [IsFiniteMeasure P]
    (κ : Kernel A B) [IsFiniteKernel κ] (p : ℕ → Measure (A × B)) (R : ℕ → Measure A)
    [∀ m, IsFiniteMeasure (R m)]
    (hle : ∀ m, p m ≤ P)
    (htest : ∀ m, ∀ f : (A × B) →ᵇ ℝ≥0,
      (∫⁻ z, f z ∂p m) ≤ ∫⁻ a, ∫⁻ y, f (a, y) ∂κ a ∂R m)
    (hmass : Tendsto (fun m => p m univ) atTop (𝓝 (P univ))) :
    P ≪ P.fst ⊗ₘ κ := by
  refine branch_absolute_continuity κ p R hle (fun m => ?_) hmass
  let : IsFiniteMeasure (p m) := isFiniteMeasure_of_le P (hle m)
  refine le_of_continuous_tests fun f => ?_
  have hf : Measurable (fun x => (f x : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  rw [Measure.lintegral_compProd hf]
  exact htest m f

/-- Conditioning on the intercept preserves absolute continuity relative to
the named digit-tail law for almost every first coordinate. -/
theorem conditional_tail {P : Measure (A × B)} [IsFiniteMeasure P]
    {κ : Kernel A B} [IsFiniteKernel κ] (hac : P ≪ P.fst ⊗ₘ κ) :
    ∀ᵐ a ∂P.fst, P.condKernel a ≪ κ a := by
  apply Measure.AbsolutelyContinuous.kernel_of_compProd (ν := P.fst)
  rwa [P.disintegrate P.condKernel]

end

/-- A measurable observation injective in the tail coordinate almost everywhere
has no point masses if the named digit-tail laws have none. -/
theorem tail_map_null_singletons {P : Measure (A × B)} [IsFiniteMeasure P]
    {κ : Kernel A B} (hac : P ≪ P.fst ⊗ₘ κ)
    (hκ : ∀ᵐ a ∂P.fst, NullSingletonClass (κ a))
    (F : A × B → ℝ) (hF : Measurable F)
    (hinj : ∀ᵐ a ∂P.fst, Function.Injective fun y => F (a, y)) :
    NullSingletonClass (P.map F) := by
  constructor
  intro x
  rw [Measure.map_apply hF (measurableSet_singleton x)]
  apply hac
  rw [measure_eq_zero_iff_ae_notMem]
  refine Measure.ae_compProd_of_ae_ae (hF (measurableSet_singleton x)).compl ?_
  filter_upwards [hκ, hinj] with a ha hi
  let : NullSingletonClass (κ a) := ha
  have hs : {y | F (a, y) = x}.Subsingleton := by
    intro y hy z hz
    exact hi (Eq.trans hy (Eq.symm hz))
  exact measure_eq_zero_iff_ae_notMem.mp (hs.measure_zero (κ a))

/-- The two coordinates used in the projection argument are atomless. The
slope can depend on the first coordinate, with either sign. -/
theorem branch_atomless {P : Measure (A × ℝ)} [IsFiniteMeasure P]
    {κ : Kernel A ℝ} (hac : P ≪ P.fst ⊗ₘ κ)
    (hκ : ∀ᵐ a ∂P.fst, NullSingletonClass (κ a))
    {Z slope : A → ℝ} (hZ : Measurable Z) (hs : Measurable slope)
    (hne : ∀ᵐ a ∂P.fst, slope a ≠ 0) :
    NullSingletonClass (P.map Prod.snd) ∧
      NullSingletonClass (P.map fun p => Z p.1 + slope p.1 * p.2) := by
  constructor
  · exact tail_map_null_singletons hac hκ Prod.snd measurable_snd
      (Eventually.of_forall fun _ _ _ h => h)
  · refine tail_map_null_singletons hac hκ _
      ((hZ.comp measurable_fst).add ((hs.comp measurable_fst).mul measurable_snd)) ?_
    filter_upwards [hne] with a ha
    intro y z h
    exact mul_left_cancel₀ ha (add_left_cancel h)

end NormalityBeyondPisot
