import Conjectures.RainbowSevenCycleDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Spectral coordinates, weak limit kernel, and path-integral formula (`CLEANING.md` §1)

Formalizes the spectral limit construction of `CLEANING.md` §1 without Szemerédi's regularity lemma:
1. The compact metrizable space `SpecSpace = {z : ℕ → ℝ // ∀ N, ∑ j ∈ range N, (z j)^2 ≤ 1}`
   and Borel measure / Stone–Weierstrass tools on `SpecSpace × SpecSpace`.
2. Finite-graph spectral coordinates `z(v) = (λ_j φ_j(v))_{j ≥ 0}` from `Matrix.IsHermitian.spectral_theorem`,
   eigenvalue decay `|λ_j| ≤ 1 / √(j + 1)`, exact walk-count spectral formula,
   bilinear edge-average truncation bound, and empirical vertex/walk measures.
3. Weak compactness (`CompactSpace (ProbabilityMeasure _)`) via an ultrafilter extending `atTop`,
   construction of the symmetric measurable `L²(μ × μ)` kernel `0 ≤ W ≤ 1`,
   consecutive marginal domination `ν_{i,i+1} ≤ ε⁻¹ W d(μ × μ)`, uniform convergence of `L_r`,
   and the pointwise path-integral identity `iterW μ W (r - 1) x y = L_r(x, y)` outside a single
   `μ`-null set `N₀`.
-/

namespace RainbowSevenCycle

open Finset Filter MeasureTheory Topology TopologicalSpace
open scoped Classical ENNReal NNReal BigOperators BoundedContinuousFunction

/-! ## 1. Compact metrizable spectral space `SpecSpace` and measure tools -/

/-- The compact metrizable space `S = {z : ℕ → ℝ | ∑_j z_j² ≤ 1}` with the topology of
coordinatewise convergence (expressed via bounded partial sums so closedness is immediate). -/
abbrev SpecSpace : Type :=
  {z : ℕ → ℝ // ∀ N : ℕ, ∑ j ∈ Finset.range N, (z j) ^ 2 ≤ 1}

lemma specSpace_sq_le_one (z : SpecSpace) (j : ℕ) : (z.1 j) ^ 2 ≤ 1 := by
  have hmem : j ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_self j)
  have hle : (z.1 j) ^ 2 ≤ ∑ i ∈ Finset.range (j + 1), (z.1 i) ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (z.1 i)) hmem
  exact hle.trans (z.2 (j + 1))

lemma specSpace_abs_le_one (z : SpecSpace) (j : ℕ) : |z.1 j| ≤ 1 := by
  have h := specSpace_sq_le_one z j
  nlinarith [abs_nonneg (z.1 j), sq_abs (z.1 j)]

lemma specSpace_summable_sq (z : SpecSpace) : Summable (fun j => (z.1 j) ^ 2) :=
  summable_of_sum_range_le (fun j => sq_nonneg (z.1 j)) z.2

lemma specSpace_tsum_sq_le_one (z : SpecSpace) : ∑' j, (z.1 j) ^ 2 ≤ 1 :=
  le_of_tendsto (specSpace_summable_sq z).hasSum.tendsto_sum_nat (Eventually.of_forall z.2)

lemma specSpace_sum_abs_mul_le_one (x y : SpecSpace) (s : Finset ℕ) :
    ∑ j ∈ s, |x.1 j * y.1 j| ≤ 1 := by
  have h2 : ∀ j, |x.1 j * y.1 j| ≤ ((x.1 j) ^ 2 + (y.1 j) ^ 2) / 2 := by
    intro j
    rw [abs_mul]
    nlinarith [sq_nonneg (|x.1 j| - |y.1 j|), sq_abs (x.1 j), sq_abs (y.1 j)]
  have hN : ∃ N, s ⊆ Finset.range N := ⟨s.sup id + 1, fun j hj =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  obtain ⟨N, hNs⟩ := hN
  calc
    ∑ j ∈ s, |x.1 j * y.1 j|
        ≤ ∑ j ∈ Finset.range N, |x.1 j * y.1 j| :=
          Finset.sum_le_sum_of_subset_of_nonneg hNs (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ j ∈ Finset.range N, ((x.1 j) ^ 2 + (y.1 j) ^ 2) / 2 :=
          Finset.sum_le_sum (fun j _ => h2 j)
    _ = ((∑ j ∈ Finset.range N, (x.1 j) ^ 2) + (∑ j ∈ Finset.range N, (y.1 j) ^ 2)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ (1 + 1) / 2 := by linarith [x.2 N, y.2 N]
    _ = 1 := by norm_num

lemma specSpace_summable_abs_mul (x y : SpecSpace) : Summable (fun j => |x.1 j * y.1 j|) :=
  summable_of_sum_range_le (fun _ => abs_nonneg _)
    (fun N => specSpace_sum_abs_mul_le_one x y (Finset.range N))

lemma specSpace_tsum_abs_mul_le_one (x y : SpecSpace) : ∑' j, |x.1 j * y.1 j| ≤ 1 :=
  le_of_tendsto (specSpace_summable_abs_mul x y).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N => specSpace_sum_abs_mul_le_one x y (Finset.range N))

lemma isClosed_specSet :
    IsClosed {z : ℕ → ℝ | ∀ N : ℕ, ∑ j ∈ Finset.range N, (z j) ^ 2 ≤ 1} := by
  have heq : {z : ℕ → ℝ | ∀ N : ℕ, ∑ j ∈ Finset.range N, (z j) ^ 2 ≤ 1} =
      ⋂ N : ℕ, {z : ℕ → ℝ | ∑ j ∈ Finset.range N, (z j) ^ 2 ≤ 1} := by
    ext z; simp
  rw [heq]
  refine isClosed_iInter fun N => ?_
  have hcont : Continuous (fun z : ℕ → ℝ => ∑ j ∈ Finset.range N, (z j) ^ 2) :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2
  exact isClosed_le hcont continuous_const

lemma isCompact_specSet :
    IsCompact {z : ℕ → ℝ | ∀ N : ℕ, ∑ j ∈ Finset.range N, (z j) ^ 2 ≤ 1} := by
  have hsub : {z : ℕ → ℝ | ∀ N : ℕ, ∑ j ∈ Finset.range N, (z j) ^ 2 ≤ 1} ⊆
      Set.univ.pi (fun _ : ℕ => Set.Icc (-1 : ℝ) 1) := by
    intro z hz j _
    exact abs_le.mp (specSpace_abs_le_one ⟨z, hz⟩ j)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_specSet hsub

instance instCompactSpaceSpecSpace : CompactSpace SpecSpace :=
  isCompact_iff_compactSpace.mp isCompact_specSet

instance instIsCompletelyMetrizableSpaceSpecSpace : IsCompletelyMetrizableSpace SpecSpace :=
  isClosed_specSet.isCompletelyMetrizableSpace

/-- Coordinate evaluation `z ↦ z.1 j` as a continuous map `C(SpecSpace, ℝ)`. -/
def specCoordMap (j : ℕ) : C(SpecSpace, ℝ) :=
  ⟨fun z => z.1 j, (continuous_apply j).comp continuous_subtype_val⟩

/-- On a compact second-countable completely pseudometrizable Borel space `X`, if two finite
measures satisfy `∫ f dμ₁ ≤ ∫ f dμ₂` for every nonnegative continuous `f : C(X, ℝ)`,
then `μ₁ ≤ μ₂`. -/
lemma measure_le_of_forall_continuous_integral_le {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]
    [IsCompletelyPseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ₁ μ₂ : Measure X} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂μ₁ ≤ ∫ x, f x ∂μ₂) :
    μ₁ ≤ μ₂ := by
  have hclosed : ∀ F : Set X, IsClosed F → μ₁ F ≤ μ₂ F := by
    intro F hF
    have ht1 : Tendsto (fun n => ∫⁻ x, (hF.apprSeq n x : ℝ≥0∞) ∂μ₁) atTop (𝓝 (μ₁ F)) :=
      HasOuterApproxClosed.tendsto_lintegral_apprSeq hF μ₁
    have ht2 : Tendsto (fun n => ∫⁻ x, (hF.apprSeq n x : ℝ≥0∞) ∂μ₂) atTop (𝓝 (μ₂ F)) :=
      HasOuterApproxClosed.tendsto_lintegral_apprSeq hF μ₂
    refine le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall fun n => ?_)
    let f : C(X, ℝ) := ⟨fun x => (hF.apprSeq n x : ℝ),
      NNReal.continuous_coe.comp (hF.apprSeq n).continuous⟩
    have hf_nn : ∀ x, 0 ≤ f x := fun x => NNReal.coe_nonneg _
    have hint1 : Integrable f μ₁ :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable f μ₂ :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : ∫⁻ x, (hF.apprSeq n x : ℝ≥0∞) ∂μ₁ = ENNReal.ofReal (∫ x, f x ∂μ₁) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint1 (Eventually.of_forall hf_nn)]
      congr 1; ext x; exact ENNReal.ofReal_coe_nnreal.symm
    have h2 : ∫⁻ x, (hF.apprSeq n x : ℝ≥0∞) ∂μ₂ = ENNReal.ofReal (∫ x, f x ∂μ₂) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall hf_nn)]
      congr 1; ext x; exact ENNReal.ofReal_coe_nnreal.symm
    dsimp only
    rw [h1, h2]
    exact ENNReal.ofReal_le_ofReal (h f hf_nn)
  rw [Measure.le_iff]
  intro s hs
  have hreg : μ₁.InnerRegularWRT (fun K => IsCompact K ∧ IsClosed K) MeasurableSet :=
    innerRegular_isCompact_isClosed_measurableSet_of_finite μ₁
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  obtain ⟨K, hKs, ⟨_, hKclosed⟩, hrK⟩ := hreg hs r hr
  exact hrK.le.trans ((hclosed K hKclosed).trans (measure_mono hKs))

/-- On a compact second-countable completely pseudometrizable Borel space `X`, if `h` is
`μ`-integrable and `0 ≤ ∫ f * h dμ` for every nonnegative `f : C(X, ℝ)`, then `0 ≤ᵐ[μ] h`. -/
lemma ae_nonneg_of_forall_continuous_mul_integral_nonneg {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]
    [IsCompletelyPseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {h : X → ℝ} (hh : Integrable h μ)
    (hnonneg : ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ ∫ x, f x * h x ∂μ) :
    0 ≤ᵐ[μ] h := by
  have hclosed : ∀ F : Set X, IsClosed F → 0 ≤ ∫ x in F, h x ∂μ := by
    intro F hF
    let fn : ℕ → X → ℝ := fun n x => (hF.apprSeq n x : ℝ) * h x
    have hfn_nonneg : ∀ n, 0 ≤ ∫ x, fn n x ∂μ := fun n =>
      hnonneg ⟨fun x => (hF.apprSeq n x : ℝ),
        NNReal.continuous_coe.comp (hF.apprSeq n).continuous⟩ (fun x => NNReal.coe_nonneg _)
    have hlim : Tendsto (fun n => ∫ x, fn n x ∂μ) atTop
        (𝓝 (∫ x, F.indicator h x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖h x‖) ?_ hh.norm ?_ ?_
      · intro n
        exact ((NNReal.continuous_coe.comp (hF.apprSeq n).continuous).aestronglyMeasurable).mul
          hh.aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _), Real.norm_eq_abs]
        have hle : (hF.apprSeq n x : ℝ) ≤ 1 := by
          exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n x
        nlinarith [abs_nonneg (h x)]
      · refine Eventually.of_forall fun x => ?_
        have hx := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF)) x
        have hxR : Tendsto (fun n => (hF.apprSeq n x : ℝ)) atTop
            (𝓝 ((F.indicator (fun _ => (1 : ℝ≥0)) x : ℝ≥0) : ℝ)) :=
          (NNReal.continuous_coe.tendsto _).comp hx
        have hmul := hxR.mul (tendsto_const_nhds (x := h x))
        convert hmul using 1
        by_cases hxF : x ∈ F <;> simp [hxF]
    rw [← integral_indicator hF.measurableSet]
    exact ge_of_tendsto' hlim hfn_nonneg
  refine ae_nonneg_of_forall_setIntegral_nonneg hh fun s hs _ => ?_
  have hreg : μ.InnerRegularWRT (fun K => IsCompact K ∧ IsClosed K) MeasurableSet :=
    innerRegular_isCompact_isClosed_measurableSet_of_finite μ
  have hex : ∀ n : ℕ, ∃ K : Set X, K ⊆ s ∧ IsClosed K ∧ μ (s \ K) ≤ (1 : ℝ≥0∞) / (n + 1) := by
    intro n
    by_cases hs0 : μ s = 0
    · exact ⟨∅, Set.empty_subset _, isClosed_empty, by simp [hs0]⟩
    · have hlt : μ s < ∞ := measure_lt_top μ s
      have hpos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / (n + 1) := by
        rw [one_div]; exact ENNReal.inv_pos.mpr (by simp)
      by_cases hbig : μ s ≤ (1 : ℝ≥0∞) / (n + 1)
      · exact ⟨∅, Set.empty_subset _, isClosed_empty, by simpa using hbig⟩
      · have hr : μ s - (1 : ℝ≥0∞) / (n + 1) < μ s :=
          ENNReal.sub_lt_self hlt.ne hs0 hpos.ne'
        obtain ⟨K, hKs, ⟨_, hKcl⟩, hKgt⟩ := hreg hs _ hr
        refine ⟨K, hKs, hKcl, ?_⟩
        rw [measure_sdiff hKs hKcl.measurableSet.nullMeasurableSet ((measure_mono hKs).trans_lt hlt).ne]
        exact tsub_le_iff_left.mpr (by
          have := add_le_add_left hKgt.le ((1 : ℝ≥0∞) / (n + 1))
          rwa [tsub_add_cancel_of_le (not_le.mp hbig).le] at this)
  choose K hKsub hKcl hKdiff using hex
  let U : ℕ → Set X := fun n => ⋃ i ≤ n, K i
  have hUsub : ∀ n, U n ⊆ s := fun n => Set.iUnion₂_subset fun i _ => hKsub i
  have hUcl : ∀ n, IsClosed (U n) := fun n =>
    (Set.finite_le_nat n).isClosed_biUnion fun i _ => hKcl i
  have hUdiff : ∀ n, μ (s \ U n) ≤ (1 : ℝ≥0∞) / (n + 1) := by
    intro n
    have hKn : K n ⊆ U n := fun x hx => Set.mem_iUnion₂.mpr ⟨n, le_rfl, hx⟩
    exact (measure_mono (Set.sdiff_subset_sdiff_right hKn)).trans (hKdiff n)
  let Uinf : Set X := ⋃ n, U n
  have hnull : μ (s \ Uinf) = 0 := by
    refine le_antisymm ?_ bot_le
    have hle : ∀ n : ℕ, μ (s \ Uinf) ≤ (1 : ℝ≥0∞) / (n + 1) := fun n =>
      (measure_mono (Set.sdiff_subset_sdiff_right (Set.subset_iUnion U n))).trans (hUdiff n)
    have ht0 : Tendsto (fun n : ℕ => ((1 : ℝ≥0∞) / (n + 1))) atTop (𝓝 0) := by
      have hR : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hE := (ENNReal.continuous_ofReal.tendsto 0).comp hR
      simpa only [ENNReal.ofReal_zero] using hE.congr fun n => by
        dsimp only [Function.comp_apply]
        rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), ENNReal.ofReal_one]
        congr 1
        rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
    exact ge_of_tendsto ht0 (Eventually.of_forall hle)
  have hlim : Tendsto (fun n => ∫ x, (U n).indicator h x ∂μ) atTop
      (𝓝 (∫ x, s.indicator h x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖h x‖) ?_ hh.norm ?_ ?_
    · intro n; exact hh.aestronglyMeasurable.indicator (hUcl n).measurableSet
    · intro n
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ U n <;> simp [hx]
    · have hae : ∀ᵐ x ∂μ, x ∉ s \ Uinf := by
        rw [ae_iff]
        have hset : {x : X | ¬ x ∉ s \ Uinf} = s \ Uinf := by ext x; simp
        rw [hset]; exact hnull
      filter_upwards [hae] with x hx
      by_cases hxs : x ∈ s
      · have hxU : x ∈ Uinf := by by_contra hnu; exact hx ⟨hxs, hnu⟩
        rcases Set.mem_iUnion.mp hxU with ⟨N, hNU⟩
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hxn : x ∈ U n := by
          rcases Set.mem_iUnion₂.mp hNU with ⟨i, hiN, hxi⟩
          exact Set.mem_iUnion₂.mpr ⟨i, hiN.trans hn, hxi⟩
        simp [hxs, hxn]
      · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
        have hxn : x ∉ U n := fun h => hxs (hUsub n h)
        simp [hxs, hxn]
  rw [← integral_indicator hs]
  refine ge_of_tendsto' hlim fun n => ?_
  rw [integral_indicator (hUcl n).measurableSet]
  exact hclosed (U n) (hUcl n)

/-- Stone–Weierstrass product approximation on `SpecSpace × SpecSpace`:
every continuous function on `SpecSpace × SpecSpace` is uniformly approximated by finite sums
of products `a_i(x) * b_i(y)`. -/
lemma exists_prod_sum_near_continuous (f : C(SpecSpace × SpecSpace, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (a b : Fin m → C(SpecSpace, ℝ)),
      ∀ p : SpecSpace × SpecSpace, |f p - ∑ i : Fin m, a i p.1 * b i p.2| < δ := by
  let Sprod : Subalgebra ℝ C(SpecSpace × SpecSpace, ℝ) :=
    { carrier := {g | ∃ (m : ℕ) (a b : Fin m → C(SpecSpace, ℝ)),
        ∀ p, g p = ∑ i : Fin m, a i p.1 * b i p.2}
      mul_mem' := by
        rintro g₁ g₂ ⟨m₁, a₁, b₁, h₁⟩ ⟨m₂, a₂, b₂, h₂⟩
        let e : Fin (m₁ * m₂) ≃ Fin m₁ × Fin m₂ := finProdFinEquiv.symm
        refine ⟨m₁ * m₂, fun k => a₁ (e k).1 * a₂ (e k).2,
          fun k => b₁ (e k).1 * b₂ (e k).2, fun p => ?_⟩
        change g₁ p * g₂ p = _
        rw [h₁ p, h₂ p, Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun k _ => ?_
        change a₁ (e k).1 p.1 * b₁ (e k).1 p.2 * (a₂ (e k).2 p.1 * b₂ (e k).2 p.2) =
          (a₁ (e k).1 p.1 * a₂ (e k).2 p.1) * (b₁ (e k).1 p.2 * b₂ (e k).2 p.2)
        ring
      add_mem' := by
        rintro g₁ g₂ ⟨m₁, a₁, b₁, h₁⟩ ⟨m₂, a₂, b₂, h₂⟩
        refine ⟨m₁ + m₂, Fin.append a₁ a₂, Fin.append b₁ b₂, fun p => ?_⟩
        change g₁ p + g₂ p = _
        rw [h₁ p, h₂ p, Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right]
      algebraMap_mem' := fun r => by
        refine ⟨1, fun _ => ContinuousMap.const SpecSpace r,
          fun _ => ContinuousMap.const SpecSpace 1, fun p => ?_⟩
        simp }
  have hsep : Sprod.SeparatesPoints := by
    intro p₁ p₂ hne
    by_cases h1 : p₁.1 ≠ p₂.1
    · have hex : ∃ j : ℕ, p₁.1.1 j ≠ p₂.1.1 j := by
        by_contra hall
        push Not at hall
        exact h1 (Subtype.ext (funext hall))
      obtain ⟨j, hj⟩ := hex
      let g : C(SpecSpace × SpecSpace, ℝ) := (specCoordMap j).comp ContinuousMap.fst
      have hg : g ∈ Sprod :=
        ⟨1, fun _ => specCoordMap j, fun _ => ContinuousMap.const SpecSpace 1,
          fun p => by simp [g, specCoordMap]⟩
      exact ⟨g, ⟨g, hg, rfl⟩, by simpa [g, specCoordMap] using hj⟩
    · push Not at h1
      have h2 : p₁.2 ≠ p₂.2 := fun h2 => hne (Prod.ext h1 h2)
      have hex : ∃ j : ℕ, p₁.2.1 j ≠ p₂.2.1 j := by
        by_contra hall
        push Not at hall
        exact h2 (Subtype.ext (funext hall))
      obtain ⟨j, hj⟩ := hex
      let g : C(SpecSpace × SpecSpace, ℝ) := (specCoordMap j).comp ContinuousMap.snd
      have hg : g ∈ Sprod :=
        ⟨1, fun _ => ContinuousMap.const SpecSpace 1, fun _ => specCoordMap j,
          fun p => by simp [g, specCoordMap]⟩
      exact ⟨g, ⟨g, hg, rfl⟩, by simpa [g, specCoordMap] using hj⟩
  obtain ⟨⟨g, hg⟩, hdist⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints Sprod hsep f δ hδ
  rcases hg with ⟨m, a, b, hgab⟩
  refine ⟨m, a, b, fun p => ?_⟩
  rw [← hgab p]
  have hle : |f p - g p| ≤ ‖g - f‖ := by
    rw [abs_sub_comm, ← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm (g - f) p
  exact hle.trans_lt hdist

/-! ## 2. Finite graph spectral coordinates (`Matrix.IsHermitian.spectral_theorem`) -/

section FiniteSpectral

/-- The `0`-`1` adjacency matrix of `G` over `ℝ`. -/
noncomputable def adjMat {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v => if G.Adj u v then 1 else 0

/-- The normalized adjacency matrix `A / n` of `G`. -/
noncomputable def normAdj {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  ((1 : ℝ) / (n : ℝ)) • adjMat G

lemma normAdj_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) : (normAdj G).IsHermitian := by
  ext u v
  simp [normAdj, adjMat, SimpleGraph.adj_comm]

lemma walkCount_eq_adjMat_pow {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) (u v : Fin n) :
    (walkCount G r u v : ℝ) = (adjMat G ^ r) u v := by
  induction r generalizing u with
  | zero =>
      simp only [pow_zero, Matrix.one_apply]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte]
        have hcard : walkCount G 0 u u = 1 := by
          unfold walkCount
          refine Finset.card_eq_one.mpr ⟨fun _ => u, ?_⟩
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h0, _⟩
            ext i; fin_cases i; exact congrArg Fin.val h0
          · rintro rfl
            exact ⟨fun i => Fin.elim0 i, rfl, rfl⟩
        rw [hcard, Nat.cast_one]
      · simp only [huv, ↓reduceIte]
        have hcard : walkCount G 0 u v = 0 := by
          unfold walkCount
          refine Finset.card_eq_zero.mpr ?_
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨_, h0, hlast⟩
          exact huv (h0.symm.trans hlast)
        rw [hcard, Nat.cast_zero]
  | succ r ih =>
      rw [pow_succ', Matrix.mul_apply]
      simp_rw [← ih, adjMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
      have hcard : walkCount G (r + 1) u v =
          ∑ x : Fin n, if G.Adj u x then walkCount G r x v else 0 := by
        let S := Finset.univ.filter (fun w : Fin (r + 2) → Fin n =>
          IsWalkOfLen G (r + 1) w ∧ w 0 = u ∧ w (Fin.last (r + 1)) = v)
        have hpart : S.card = ∑ x : Fin n, (S.filter (fun w => w 1 = x)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext w; simp
          · intro x _ y _ hxy
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro w h1 h2
            rw [Finset.mem_filter] at h1 h2
            exact hxy (h1.2.symm.trans h2.2)
        have hS_eq : walkCount G (r + 1) u v = S.card := by
          unfold walkCount; congr 1; ext w; simp [S]
        rw [hS_eq, hpart]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hadj : G.Adj u x
        · simp only [hadj, ↓reduceIte]
          unfold walkCount
          refine Finset.card_bij (fun w _ => fun i : Fin (r + 1) => w i.succ) ?_ ?_ ?_
          · intro w hw
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact ⟨fun i => hw.1.1 i.succ, hw.2, hw.1.2.2⟩
          · intro w₁ hw₁ w₂ hw₂ heq
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
            funext i
            refine Fin.cases ?_ (fun i' => ?_) i
            · exact hw₁.1.2.1.trans hw₂.1.2.1.symm
            · exact congrFun heq i'
          · intro w' hw'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
            refine ⟨Fin.cons u w', ?_, by ext i; simp⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨?_, rfl, hw'.2.2⟩, by simp [hw'.2.1]⟩
            intro i
            refine Fin.cases ?_ (fun i' => ?_) i
            · simpa [hw'.2.1] using hadj
            · simpa using hw'.1 i'
        · simp only [hadj, ↓reduceIte]
          have hemp : S.filter (fun w => w 1 = x) = ∅ := by
            ext w
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            rintro ⟨⟨hw, h0, _⟩, h1⟩
            have hstep := hw 0
            rw [Fin.castSucc_zero, h0] at hstep
            have hsucc0 : (0 : Fin (r + 1)).succ = 1 := rfl
            rw [hsucc0, h1] at hstep
            exact hadj hstep
          simp [hemp]
      rw [hcard, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp

lemma walkCount_two_self_le {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    walkCount G 2 v v ≤ n := by
  have heq : (walkCount G 2 v v : ℝ) = ∑ x : Fin n, if G.Adj v x then (1 : ℝ) else 0 := by
    rw [walkCount_eq_adjMat_pow, sq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [adjMat, Matrix.of_apply]
    by_cases h : G.Adj v x
    · simp [h, h.symm]
    · simp [h]
  have hle : (walkCount G 2 v v : ℝ) ≤ (n : ℝ) := by
    rw [heq]
    calc
      ∑ x : Fin n, (if G.Adj v x then (1 : ℝ) else 0)
          ≤ ∑ _x : Fin n, (1 : ℝ) := Finset.sum_le_sum fun x _ => by split_ifs <;> norm_num
      _ = (n : ℝ) := by simp
  exact_mod_cast hle

/-- Permutation of `Fin n` sorting eigenvalues of `normAdj G` by decreasing absolute value. -/
noncomputable def specPerm {n : ℕ} (G : SimpleGraph (Fin n)) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i : Fin n => OrderDual.toDual |(normAdj_isHermitian G).eigenvalues i|)

/-- Eigenvalues `λ_j` of `A/n` ordered by decreasing absolute value, padded with `0` for `j ≥ n`. -/
noncomputable def specLam {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) : ℝ :=
  if h : j < n then (normAdj_isHermitian G).eigenvalues (specPerm G ⟨j, h⟩) else 0

/-- Eigenvectors `φ_j` of `A/n` normalized for the uniform probability measure `(1/n) ∑_v`,
padded with `0` for `j ≥ n`. -/
noncomputable def specPhi {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) (v : Fin n) : ℝ :=
  if h : j < n then
    Real.sqrt (n : ℝ) * (normAdj_isHermitian G).eigenvectorBasis (specPerm G ⟨j, h⟩) v
  else 0

lemma specLam_abs_antitone {n : ℕ} (G : SimpleGraph (Fin n)) :
    Antitone (fun j => |specLam G j|) := by
  intro i j hij
  by_cases hj : j < n
  · have hi : i < n := lt_of_le_of_lt hij hj
    simp only [specLam, hi, hj, ↓reduceDIte]
    have hmono := Tuple.monotone_sort
      (fun k : Fin n => OrderDual.toDual |(normAdj_isHermitian G).eigenvalues k|)
    exact hmono (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
  · simp only [specLam, hj, ↓reduceDIte, abs_zero, abs_nonneg]

lemma specPhi_orthonormal {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    ((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, specPhi G i v * specPhi G j v =
      if i = j then 1 else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  simp only [specPhi, hi, hj, ↓reduceDIte]
  have hfac : ∑ v : Fin n,
      (Real.sqrt (n : ℝ) * (normAdj_isHermitian G).eigenvectorBasis (specPerm G ⟨i, hi⟩) v) *
      (Real.sqrt (n : ℝ) * (normAdj_isHermitian G).eigenvectorBasis (specPerm G ⟨j, hj⟩) v) =
      (n : ℝ) * ∑ v : Fin n,
        (normAdj_isHermitian G).eigenvectorBasis (specPerm G ⟨i, hi⟩) v *
        (normAdj_isHermitian G).eigenvectorBasis (specPerm G ⟨j, hj⟩) v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    calc
      (Real.sqrt (n : ℝ) * (normAdj_isHermitian G).eigenvectorBasis (specPerm G ⟨i, hi⟩) v) *
        (Real.sqrt (n : ℝ) * (normAdj_isHermitian G).eigenvectorBasis (specPerm G ⟨j, hj⟩) v)
          = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
              ((normAdj_isHermitian G).eigenvectorBasis (specPerm G ⟨i, hi⟩) v *
               (normAdj_isHermitian G).eigenvectorBasis (specPerm G ⟨j, hj⟩) v) := by ring
      _ = _ := by rw [hsq]
  rw [hfac, ← mul_assoc, one_div_mul_cancel hn_pos.ne', one_mul]
  have horth := (normAdj_isHermitian G).eigenvectorBasis.orthonormal
  have hinner :
      ∑ v : Fin n, (normAdj_isHermitian G).eigenvectorBasis (specPerm G ⟨i, hi⟩) v *
        (normAdj_isHermitian G).eigenvectorBasis (specPerm G ⟨j, hj⟩) v =
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _
        ((normAdj_isHermitian G).eigenvectorBasis (specPerm G ⟨i, hi⟩))
        ((normAdj_isHermitian G).eigenvectorBasis (specPerm G ⟨j, hj⟩)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [hinner, orthonormal_iff_ite.mp horth]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : specPerm G ⟨i, hi⟩ ≠ specPerm G ⟨j, hj⟩ := by
      intro h
      exact hij (congrArg Fin.val ((specPerm G).injective h))
    simp [hij, hne]

lemma normAdj_pow_apply {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (k : ℕ) (u v : Fin n) :
    (normAdj G ^ k) u v =
      ((1 : ℝ) / (n : ℝ)) * ∑ j ∈ Finset.range n,
        (specLam G j) ^ k * specPhi G j u * specPhi G j v := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM := normAdj_isHermitian G
  have hpow : normAdj G ^ k =
      Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
        (Matrix.diagonal (fun i => (hM.eigenvalues i) ^ k)) := by
    have h1 : normAdj G =
        Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary (Matrix.diagonal hM.eigenvalues) := by
      simpa [Function.comp_def] using hM.spectral_theorem
    conv_lhs => rw [h1]
    rw [← map_pow, Matrix.diagonal_pow]
    rfl
  rw [hpow, Unitary.conjStarAlgAut_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, star_trivial,
    Matrix.IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [← Equiv.sum_comp (specPerm G)]
  have hrange :
      ∑ i : Fin n,
        (hM.eigenvectorBasis (specPerm G i) u * (hM.eigenvalues (specPerm G i)) ^ k) *
          hM.eigenvectorBasis (specPerm G i) v =
      ∑ j ∈ Finset.range n, if h : j < n then
        (hM.eigenvectorBasis (specPerm G ⟨j, h⟩) u *
          (hM.eigenvalues (specPerm G ⟨j, h⟩)) ^ k) *
        hM.eigenvectorBasis (specPerm G ⟨j, h⟩) v else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
  rw [hrange, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j < n := Finset.mem_range.mp hj
  simp only [hjn, ↓reduceDIte, specLam, specPhi]
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  calc
    hM.eigenvectorBasis (specPerm G ⟨j, hjn⟩) u * (hM.eigenvalues (specPerm G ⟨j, hjn⟩)) ^ k *
      hM.eigenvectorBasis (specPerm G ⟨j, hjn⟩) v
        = ((1 : ℝ) / (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
          ((hM.eigenvalues (specPerm G ⟨j, hjn⟩)) ^ k *
            hM.eigenvectorBasis (specPerm G ⟨j, hjn⟩) u *
            hM.eigenvectorBasis (specPerm G ⟨j, hjn⟩) v) := by
          rw [hsq, one_div_mul_cancel hn_pos.ne', one_mul]; ring
    _ = (1 : ℝ) / (n : ℝ) *
        ((hM.eigenvalues (specPerm G ⟨j, hjn⟩)) ^ k *
          (Real.sqrt (n : ℝ) * hM.eigenvectorBasis (specPerm G ⟨j, hjn⟩) u) *
          (Real.sqrt (n : ℝ) * hM.eigenvectorBasis (specPerm G ⟨j, hjn⟩) v)) := by ring

lemma normAdj_pow_eq_smul {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    normAdj G ^ k = (((1 : ℝ) / (n : ℝ)) ^ k) • (adjMat G ^ k) := by
  simp [normAdj, smul_pow]

/-- Spectral coordinate vector `z(v) = (λ_j φ_j(v))_{j ≥ 0}` lying in `SpecSpace`. -/
noncomputable def specCoord {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : SpecSpace :=
  ⟨fun j => specLam G j * specPhi G j v, fun N => by
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 v)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdiag : ∑ j ∈ Finset.range n, (specLam G j * specPhi G j v) ^ 2 ≤ 1 := by
      have h2 := normAdj_pow_apply hn G 2 v v
      rw [normAdj_pow_eq_smul, Matrix.smul_apply, smul_eq_mul, ← walkCount_eq_adjMat_pow] at h2
      have hmul : ∑ j ∈ Finset.range n, (specLam G j * specPhi G j v) ^ 2 =
          (walkCount G 2 v v : ℝ) / (n : ℝ) := by
        have hsum_eq : ∑ j ∈ Finset.range n, (specLam G j * specPhi G j v) ^ 2 =
            ∑ j ∈ Finset.range n, (specLam G j) ^ 2 * specPhi G j v * specPhi G j v :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_eq]
        have h2' := congrArg (fun t => (n : ℝ) * t) h2
        conv_rhs at h2' => rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul]
        rw [← h2']
        field_simp
      rw [hmul, div_le_one hn_pos]
      exact_mod_cast walkCount_two_self_le G v
    calc
      ∑ j ∈ Finset.range N, (specLam G j * specPhi G j v) ^ 2
          = ∑ j ∈ (Finset.range N ∩ Finset.range n), (specLam G j * specPhi G j v) ^ 2 := by
            symm
            refine Finset.sum_subset Finset.inter_subset_left fun j hj hjnot => ?_
            have hge : ¬ j < n := fun hlt => hjnot (Finset.mem_inter.mpr ⟨hj, Finset.mem_range.mpr hlt⟩)
            simp [specLam, hge]
      _ ≤ ∑ j ∈ Finset.range n, (specLam G j * specPhi G j v) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun _ _ _ => sq_nonneg _)
      _ ≤ 1 := hdiag⟩

lemma specLam_sum_sq_le_one {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    ∑ j ∈ Finset.range n, (specLam G j) ^ 2 ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : ∑ j ∈ Finset.range n, (specLam G j) ^ 2 =
      ((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, ∑ j ∈ Finset.range n, ((specCoord G v).1 j) ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have horth := specPhi_orthonormal hn G hjn hjn
    simp only [ite_true] at horth
    calc
      (specLam G j) ^ 2 = (specLam G j) ^ 2 * 1 := (mul_one _).symm
      _ = (specLam G j) ^ 2 * (((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, specPhi G j v * specPhi G j v) := by
          rw [horth]
      _ = ((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, ((specCoord G v).1 j) ^ 2 := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun v _ => ?_
          simp only [specCoord]; ring
  rw [h1]
  calc
    ((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, ∑ j ∈ Finset.range n, ((specCoord G v).1 j) ^ 2
        ≤ ((1 : ℝ) / (n : ℝ)) * ∑ _v : Fin n, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun v _ => (specCoord G v).2 n
    _ = 1 := by simp [hn_pos.ne']

lemma specLam_sum_range_sq_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (N : ℕ) :
    ∑ j ∈ Finset.range N, (specLam G j) ^ 2 ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ∀ j, specLam G j = 0 := fun j => by simp [specLam]
    simp [this]
  · calc
      ∑ j ∈ Finset.range N, (specLam G j) ^ 2
          = ∑ j ∈ (Finset.range N ∩ Finset.range n), (specLam G j) ^ 2 := by
            symm
            refine Finset.sum_subset Finset.inter_subset_left fun j hj hjnot => ?_
            have hge : ¬ j < n := fun hlt => hjnot (Finset.mem_inter.mpr ⟨hj, Finset.mem_range.mpr hlt⟩)
            simp [specLam, hge]
      _ ≤ ∑ j ∈ Finset.range n, (specLam G j) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun _ _ _ => sq_nonneg _)
      _ ≤ 1 := specLam_sum_sq_le_one hn G

lemma specLam_abs_le_inv_sqrt {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) :
    |specLam G j| ≤ 1 / Real.sqrt ((j : ℝ) + 1) := by
  have hanti := specLam_abs_antitone G
  have hsum : ((j : ℝ) + 1) * (specLam G j) ^ 2 ≤ 1 := by
    calc
      ((j : ℝ) + 1) * (specLam G j) ^ 2
          = ∑ _i ∈ Finset.range (j + 1), (specLam G j) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ i ∈ Finset.range (j + 1), (specLam G i) ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have h := hanti hij
            nlinarith [sq_abs (specLam G i), sq_abs (specLam G j), abs_nonneg (specLam G j)]
      _ ≤ 1 := specLam_sum_range_sq_le_one G (j + 1)
  have hpos : (0 : ℝ) < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hpos]
  have hsq : (|specLam G j| * Real.sqrt ((j : ℝ) + 1)) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1), one_pow]
    linarith
  nlinarith [mul_nonneg (abs_nonneg (specLam G j)) hpos.le]

lemma specLam_abs_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) : |specLam G j| ≤ 1 := by
  have h := specLam_abs_le_inv_sqrt G j
  have hge : (1 : ℝ) ≤ Real.sqrt ((j : ℝ) + 1) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) j])
  exact h.trans (div_le_one_of_le₀ hge (by positivity))

/-- Exact spectral walk-count identity (`CLEANING.md` §1): for `r ≥ 2`,
`walkCount G r u v / n^(r-1) = ∑_{j < n} λ_j^(r-2) z_j(u) z_j(v)`. -/
lemma walkCount_div_eq_spec_sum {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    {r : ℕ} (hr : 2 ≤ r) (u v : Fin n) :
    (walkCount G r u v : ℝ) / (n : ℝ) ^ (r - 1) =
      ∑ j ∈ Finset.range n, (specLam G j) ^ (r - 2) * (specCoord G u).1 j * (specCoord G v).1 j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_eq : r - 2 + 2 = r := by omega
  have h1 := normAdj_pow_apply hn G r u v
  rw [normAdj_pow_eq_smul, Matrix.smul_apply, smul_eq_mul, ← walkCount_eq_adjMat_pow] at h1
  have h1' := congrArg (fun t => (n : ℝ) * t) h1
  conv_rhs at h1' => rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul]
  have hlhs : (n : ℝ) * ((1 / (n : ℝ)) ^ r * (walkCount G r u v : ℝ)) =
      (walkCount G r u v : ℝ) / (n : ℝ) ^ (r - 1) := by
    have hpow : (n : ℝ) ^ r = (n : ℝ) * (n : ℝ) ^ (r - 1) := by
      cases r with
      | zero => omega
      | succ m => simp [pow_succ']
    rw [one_div, inv_pow, hpow]
    field_simp
  rw [← hlhs, h1']
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [specCoord]
  have hlam : (specLam G j) ^ r = (specLam G j) ^ (r - 2) * (specLam G j) * (specLam G j) := by
    conv_lhs => rw [← hr_eq, pow_add, sq]
    ring
  rw [hlam]
  ring

/-- Ordered edge average `(1 / n²) ∑_{G.Adj u v} f(z(u), z(v))`. -/
noncomputable def edgeAvg {n : ℕ} (G : SimpleGraph (Fin n))
    (f : SpecSpace × SpecSpace → ℝ) : ℝ :=
  ((1 : ℝ) / (n : ℝ) ^ 2) *
    ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then f (specCoord G u, specCoord G v) else 0

lemma edgeAvg_sub {n : ℕ} (G : SimpleGraph (Fin n)) (f g : SpecSpace × SpecSpace → ℝ) :
    edgeAvg G (fun p => f p - g p) = edgeAvg G f - edgeAvg G g := by
  unfold edgeAvg
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

lemma edgeAvg_sum {n : ℕ} {ι : Type*} (s : Finset ι) (G : SimpleGraph (Fin n))
    (f : ι → SpecSpace × SpecSpace → ℝ) :
    edgeAvg G (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, edgeAvg G (f i) := by
  unfold edgeAvg
  rw [← Finset.mul_sum]
  congr 1
  calc
    ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then ∑ i ∈ s, f i (specCoord G u, specCoord G v) else 0)
        = ∑ u : Fin n, ∑ v : Fin n, ∑ i ∈ s,
            if G.Adj u v then f i (specCoord G u, specCoord G v) else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> simp
    _ = ∑ i ∈ s, ∑ u : Fin n, ∑ v : Fin n,
          if G.Adj u v then f i (specCoord G u, specCoord G v) else 0 := by
          simp_rw [Finset.sum_comm (s := Finset.univ) (t := s)]

lemma edgeAvg_swap {n : ℕ} (G : SimpleGraph (Fin n)) (f : SpecSpace × SpecSpace → ℝ) :
    edgeAvg G (fun p => f (p.2, p.1)) = edgeAvg G f := by
  unfold edgeAvg
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp [SimpleGraph.adj_comm]

lemma edgeAvg_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) {f : SpecSpace × SpecSpace → ℝ}
    (hf : ∀ p, 0 ≤ f p) : 0 ≤ edgeAvg G f := by
  unfold edgeAvg
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_)
  split_ifs
  · exact hf _
  · exact le_rfl

lemma edgeAvg_abs_le {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (f : SpecSpace × SpecSpace → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ p, |f p| ≤ M) :
    |edgeAvg G f| ≤ M := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold edgeAvg
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2)]
  calc
    1 / (n : ℝ) ^ 2 * |∑ u : Fin n, ∑ v : Fin n,
        if G.Adj u v then f (specCoord G u, specCoord G v) else 0|
        ≤ 1 / (n : ℝ) ^ 2 * ∑ u : Fin n, ∑ v : Fin n, M := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
          split_ifs
          · exact hf _
          · simpa using hM
    _ = M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

/-- Parseval identity for `specPhi`: for any `a : Fin n → ℝ`,
`∑_{j < n} ((1/n) ∑_v a(v) φ_j(v))² = (1/n) ∑_v a(v)²`. -/
lemma specPhi_parseval {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (a : Fin n → ℝ) :
    ∑ j ∈ Finset.range n, (((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, a v * specPhi G j v) ^ 2 =
      ((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, (a v) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM := normAdj_isHermitian G
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
  have hnorm : ∑ i : Fin n, (@inner ℝ _ _ (hM.eigenvectorBasis i) x) ^ 2 = ‖x‖ ^ 2 := by
    have hparseval := hM.eigenvectorBasis.sum_sq_norm_inner_right x
    simpa [Real.norm_eq_abs, sq_abs] using hparseval
  have hx_norm : ‖x‖ ^ 2 = ∑ v : Fin n, (a v) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x]
  rw [hx_norm] at hnorm
  rw [← Equiv.sum_comp (specPerm G)] at hnorm
  have hinner_eq : ∀ j (hj : j < n),
      (((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, a v * specPhi G j v) ^ 2 =
      ((1 : ℝ) / (n : ℝ)) * (@inner ℝ _ _ (hM.eigenvectorBasis (specPerm G ⟨j, hj⟩)) x) ^ 2 := by
    intro j hj
    simp only [specPhi, hj, ↓reduceDIte]
    have hdot : @inner ℝ _ _ (hM.eigenvectorBasis (specPerm G ⟨j, hj⟩)) x =
        ∑ v : Fin n, a v * hM.eigenvectorBasis (specPerm G ⟨j, hj⟩) v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, x]
    rw [hdot]
    have hfac : ∑ v : Fin n, a v * (Real.sqrt (n : ℝ) * hM.eigenvectorBasis (specPerm G ⟨j, hj⟩) v) =
        Real.sqrt (n : ℝ) * ∑ v : Fin n, a v * hM.eigenvectorBasis (specPerm G ⟨j, hj⟩) v := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    rw [hfac, ← mul_assoc, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
    field_simp
  calc
    ∑ j ∈ Finset.range n, (((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, a v * specPhi G j v) ^ 2
        = ∑ j ∈ Finset.range n,
            if h : j < n then ((1 : ℝ) / (n : ℝ)) *
              (@inner ℝ _ _ (hM.eigenvectorBasis (specPerm G ⟨j, h⟩)) x) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j < n := Finset.mem_range.mp hj
          simp only [hjn, ↓reduceDIte]
          exact hinner_eq j hjn
    _ = ∑ k : Fin n, ((1 : ℝ) / (n : ℝ)) *
          (@inner ℝ _ _ (hM.eigenvectorBasis (specPerm G k)) x) ^ 2 := by
          rw [← Fin.sum_univ_eq_sum_range]
          simp
    _ = ((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, (a v) ^ 2 := by
          rw [← Finset.mul_sum, hnorm]

lemma specPhi_coeff_abs_le {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (a : SpecSpace → ℝ) {M : ℝ} (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M) (j : ℕ) :
    |((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, a (specCoord G v) * specPhi G j v| ≤ M := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hjn : j < n
  · have hsq : (((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, a (specCoord G v) * specPhi G j v) ^ 2 ≤ M ^ 2 := by
      calc
        (((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, a (specCoord G v) * specPhi G j v) ^ 2
            ≤ ∑ i ∈ Finset.range n,
                (((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, a (specCoord G v) * specPhi G i v) ^ 2 :=
              Finset.single_le_sum (f := fun i =>
                (((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, a (specCoord G v) * specPhi G i v) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hjn)
        _ = ((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, (a (specCoord G v)) ^ 2 :=
              specPhi_parseval hn G (fun v => a (specCoord G v))
        _ ≤ ((1 : ℝ) / (n : ℝ)) * ∑ _v : Fin n, M ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (by positivity)
              have := ha (specCoord G v)
              nlinarith [sq_abs (a (specCoord G v)), abs_nonneg (a (specCoord G v))]
        _ = M ^ 2 := by simp [hn_pos.ne']
    nlinarith [sq_abs (((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, a (specCoord G v) * specPhi G j v),
      abs_nonneg (((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, a (specCoord G v) * specPhi G j v)]
  · simp [specPhi, hjn, hM]

/-- Spectral expansion of `edgeAvg` for a product `a(x) b(y)` and truncation error `≤ Ma Mb / √(J+1)`. -/
lemma edgeAvg_prod_trunc_bound {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (a b : SpecSpace → ℝ) {Ma Mb : ℝ} (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb)
    (ha : ∀ x, |a x| ≤ Ma) (hb : ∀ x, |b x| ≤ Mb) (J : ℕ) :
    |edgeAvg G (fun p => a p.1 * b p.2) -
      ∑ j ∈ Finset.range J, specLam G j *
        (((1 : ℝ) / (n : ℝ)) * ∑ u : Fin n, a (specCoord G u) * specPhi G j u) *
        (((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, b (specCoord G v) * specPhi G j v)| ≤
      Ma * Mb / Real.sqrt ((J : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let α : ℕ → ℝ := fun j => ((1 : ℝ) / (n : ℝ)) * ∑ u : Fin n, a (specCoord G u) * specPhi G j u
  let β : ℕ → ℝ := fun j => ((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, b (specCoord G v) * specPhi G j v
  have hfull : edgeAvg G (fun p => a p.1 * b p.2) =
      ∑ j ∈ Finset.range n, specLam G j * α j * β j := by
    unfold edgeAvg
    have hstep : ∀ u v : Fin n,
        (if G.Adj u v then a (specCoord G u) * b (specCoord G v) else 0) =
        (n : ℝ) * normAdj G u v * a (specCoord G u) * b (specCoord G v) := by
      intro u v
      simp only [normAdj, adjMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hadj : G.Adj u v
      · simp only [hadj, ↓reduceIte]; field_simp
      · simp only [hadj, ↓reduceIte]; ring
    simp_rw [hstep]
    have h1 : ∀ u v : Fin n,
        normAdj G u v = ((1 : ℝ) / (n : ℝ)) * ∑ j ∈ Finset.range n,
          specLam G j * specPhi G j u * specPhi G j v := fun u v => by
      simpa [pow_one] using normAdj_pow_apply hn G 1 u v
    simp_rw [h1]
    calc
      1 / (n : ℝ) ^ 2 * ∑ u : Fin n, ∑ v : Fin n,
          (n : ℝ) * (1 / (n : ℝ) * ∑ j ∈ Finset.range n,
            specLam G j * specPhi G j u * specPhi G j v) *
            a (specCoord G u) * b (specCoord G v)
          = 1 / (n : ℝ) ^ 2 * ∑ u : Fin n, ∑ v : Fin n,
              ∑ j ∈ Finset.range n, specLam G j *
                (a (specCoord G u) * specPhi G j u) * (b (specCoord G v) * specPhi G j v) := by
            congr 1; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j ∈ Finset.range n, specLam G j * α j * β j := by
            simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := Finset.range n)]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [α, β]
            rw [show (∑ u : Fin n, ∑ v : Fin n,
                specLam G j * (a (specCoord G u) * specPhi G j u) *
                  (b (specCoord G v) * specPhi G j v)) =
              specLam G j * (∑ u : Fin n, a (specCoord G u) * specPhi G j u) *
                (∑ v : Fin n, b (specCoord G v) * specPhi G j v) by
              simp_rw [← Finset.mul_sum]
              rw [← Finset.sum_mul, ← Finset.mul_sum]]
            field_simp
  have hJ_eq : ∑ j ∈ Finset.range J, specLam G j * α j * β j =
      ∑ j ∈ (Finset.range J ∩ Finset.range n), specLam G j * α j * β j := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun j hj hjnot => ?_
    have hge : ¬ j < n := fun hlt => hjnot (Finset.mem_inter.mpr ⟨hj, Finset.mem_range.mpr hlt⟩)
    simp [specLam, hge]
  have hdiff : edgeAvg G (fun p => a p.1 * b p.2) -
      ∑ j ∈ Finset.range J, specLam G j * α j * β j =
      ∑ j ∈ (Finset.range n \ Finset.range J), specLam G j * α j * β j := by
    rw [hfull, hJ_eq]
    have hsplit : ∑ j ∈ Finset.range n, specLam G j * α j * β j =
        (∑ j ∈ (Finset.range J ∩ Finset.range n), specLam G j * α j * β j) +
        (∑ j ∈ (Finset.range n \ Finset.range J), specLam G j * α j * β j) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)]
      congr 1; ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    linarith
  rw [hdiff]
  have hα_sq : ∑ j ∈ Finset.range n, (α j) ^ 2 ≤ Ma ^ 2 := by
    dsimp only [α]; rw [specPhi_parseval hn G (fun u => a (specCoord G u))]
    calc
      1 / (n : ℝ) * ∑ u : Fin n, (a (specCoord G u)) ^ 2
          ≤ 1 / (n : ℝ) * ∑ _u : Fin n, Ma ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by positivity)
            have := ha (specCoord G u)
            nlinarith [sq_abs (a (specCoord G u)), abs_nonneg (a (specCoord G u))]
      _ = Ma ^ 2 := by simp [hn_pos.ne']
  have hβ_sq : ∑ j ∈ Finset.range n, (β j) ^ 2 ≤ Mb ^ 2 := by
    dsimp only [β]; rw [specPhi_parseval hn G (fun v => b (specCoord G v))]
    calc
      1 / (n : ℝ) * ∑ v : Fin n, (b (specCoord G v)) ^ 2
          ≤ 1 / (n : ℝ) * ∑ _v : Fin n, Mb ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (by positivity)
            have := hb (specCoord G v)
            nlinarith [sq_abs (b (specCoord G v)), abs_nonneg (b (specCoord G v))]
      _ = Mb ^ 2 := by simp [hn_pos.ne']
  have hcs : ∑ j ∈ Finset.range n, |α j| * |β j| ≤ Ma * Mb := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun j => |α j|) (fun j => |β j|)
    simp_rw [sq_abs] at hsq
    have hle : (∑ j ∈ Finset.range n, |α j| * |β j|) ^ 2 ≤ (Ma * Mb) ^ 2 := by
      calc
        (∑ j ∈ Finset.range n, |α j| * |β j|) ^ 2
            ≤ (∑ j ∈ Finset.range n, (α j) ^ 2) * (∑ j ∈ Finset.range n, (β j) ^ 2) := hsq
        _ ≤ Ma ^ 2 * Mb ^ 2 := mul_le_mul hα_sq hβ_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (sq_nonneg Ma)
        _ = (Ma * Mb) ^ 2 := by ring
    nlinarith [Finset.sum_nonneg (s := Finset.range n) (f := fun j => |α j| * |β j|)
      (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)), mul_nonneg hMa hMb]
  calc
    |∑ j ∈ (Finset.range n \ Finset.range J), specLam G j * α j * β j|
        ≤ ∑ j ∈ (Finset.range n \ Finset.range J), |specLam G j * α j * β j| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ (Finset.range n \ Finset.range J),
          (1 / Real.sqrt ((J : ℝ) + 1)) * (|α j| * |β j|) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          have hJle : J ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hj).2)
          exact (specLam_abs_antitone G hJle).trans (specLam_abs_le_inv_sqrt G J)
    _ = (1 / Real.sqrt ((J : ℝ) + 1)) * ∑ j ∈ (Finset.range n \ Finset.range J), |α j| * |β j| :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / Real.sqrt ((J : ℝ) + 1)) * ∑ j ∈ Finset.range n, |α j| * |β j| := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ (1 / Real.sqrt ((J : ℝ) + 1)) * (Ma * Mb) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = Ma * Mb / Real.sqrt ((J : ℝ) + 1) := by ring

/-- Empirical vertex probability measure `(1/n) ∑_v δ_{z(v)}` on `SpecSpace`. -/
noncomputable def vertexMeasure {n : ℕ} (G : SimpleGraph (Fin n)) : Measure SpecSpace :=
  ((1 : ℝ≥0∞) / (n : ℝ≥0∞)) • ∑ v : Fin n, Measure.dirac (specCoord G v)

lemma isProbabilityMeasure_vertexMeasure {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    IsProbabilityMeasure (vertexMeasure G) := by
  constructor
  simp only [vertexMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [one_div, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)]

noncomputable def vertexProb {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    ProbabilityMeasure SpecSpace :=
  ⟨vertexMeasure G, isProbabilityMeasure_vertexMeasure hn G⟩

lemma integral_vertexProb {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (f : SpecSpace → ℝ) :
    ∫ x, f x ∂(vertexProb hn G : Measure SpecSpace) =
      ((1 : ℝ) / (n : ℝ)) * ∑ v : Fin n, f (specCoord G v) := by
  change ∫ x, f x ∂(((1 : ℝ≥0∞) / (n : ℝ≥0∞)) • ∑ v : Fin n, Measure.dirac (specCoord G v)) = _
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, smul_eq_mul]
    congr 1
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  · intro v _; exact integrable_dirac (by simp)

lemma edgeAvg_le_integral_vertexProb_prod {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    {f : SpecSpace × SpecSpace → ℝ} (hf : ∀ p, 0 ≤ f p) (hfm : Continuous f) :
    edgeAvg G f ≤
      ∫ p, f p ∂((vertexProb hn G : Measure SpecSpace).prod
        (vertexProb hn G : Measure SpecSpace)) := by
  have hint : Integrable f ((vertexProb hn G : Measure SpecSpace).prod
      (vertexProb hn G : Measure SpecSpace)) :=
    hfm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hint]
  simp_rw [integral_vertexProb]
  rw [← Finset.mul_sum, ← mul_assoc]
  have h1 : ((1 : ℝ) / (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) = (1 : ℝ) / (n : ℝ) ^ 2 := by ring
  rw [h1]
  unfold edgeAvg
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_)
    (by positivity)
  split_ifs
  · exact le_rfl
  · exact hf _

/-- Empirical walk probability measure `(1/|W|) ∑_{w ∈ W} δ_{(z(w 0),...,z(w r))}` on `Fin (r+1) → S`. -/
noncomputable def walkMeasure {n r : ℕ} (G : SimpleGraph (Fin n))
    (W : Finset (Fin (r + 1) → Fin n)) : Measure (Fin (r + 1) → SpecSpace) :=
  ((1 : ℝ≥0∞) / (W.card : ℝ≥0∞)) • ∑ w ∈ W, Measure.dirac (fun i => specCoord G (w i))

lemma isProbabilityMeasure_walkMeasure {n r : ℕ} (G : SimpleGraph (Fin n))
    {W : Finset (Fin (r + 1) → Fin n)} (hW : W.Nonempty) :
    IsProbabilityMeasure (walkMeasure G W) := by
  constructor
  have hpos : W.card ≠ 0 := hW.card_pos.ne'
  simp only [walkMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [one_div, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _)]

noncomputable def walkProb {n r : ℕ} (G : SimpleGraph (Fin n))
    {W : Finset (Fin (r + 1) → Fin n)} (hW : W.Nonempty) :
    ProbabilityMeasure (Fin (r + 1) → SpecSpace) :=
  ⟨walkMeasure G W, isProbabilityMeasure_walkMeasure G hW⟩

lemma integral_walkProb {n r : ℕ} (G : SimpleGraph (Fin n))
    {W : Finset (Fin (r + 1) → Fin n)} (hW : W.Nonempty)
    (f : (Fin (r + 1) → SpecSpace) → ℝ) :
    ∫ ω, f ω ∂(walkProb G hW : Measure (Fin (r + 1) → SpecSpace)) =
      ((1 : ℝ) / (W.card : ℝ)) * ∑ w ∈ W, f (fun i => specCoord G (w i)) := by
  change ∫ ω, f ω ∂(((1 : ℝ≥0∞) / (W.card : ℝ≥0∞)) •
    ∑ w ∈ W, Measure.dirac (fun i => specCoord G (w i))) = _
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, smul_eq_mul]
    congr 1
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  · intro w _; exact integrable_dirac (by simp)

/-- Pre-limit consecutive marginal bound: for pairwise edge-disjoint `r`-walks `W` with
`|W| ≥ ε n²`, the `i`-th step average of any nonnegative `f` is at most `ε⁻¹ * edgeAvg G f`. -/
lemma walkProb_consec_le_edgeAvg {n r : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    {W : Finset (Fin (r + 1) → Fin n)} (hW : W.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (hcard : ε * (n : ℝ) ^ 2 ≤ (W.card : ℝ))
    (hwalks : ∀ w ∈ W, IsWalkOfLen G r w)
    (hdisj : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → Disjoint (walkEdgeFinset w₁) (walkEdgeFinset w₂))
    (f : SpecSpace × SpecSpace → ℝ) (hf : ∀ p, 0 ≤ f p) (i : Fin r) :
    ∫ ω, f (ω i.castSucc, ω i.succ) ∂(walkProb G hW : Measure (Fin (r + 1) → SpecSpace)) ≤
      ε⁻¹ * edgeAvg G f := by
  rw [integral_walkProb]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinj : Set.InjOn (fun w : Fin (r + 1) → Fin n => (w i.castSucc, w i.succ)) (W : Set _) := by
    intro w₁ h1 w₂ h2 heq
    by_contra hne
    have hd := hdisj w₁ h1 w₂ h2 hne
    have hm1 : s(w₁ i.castSucc, w₁ i.succ) ∈ walkEdgeFinset w₁ := by
      unfold walkEdgeFinset; convert Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hm2 : s(w₁ i.castSucc, w₁ i.succ) ∈ walkEdgeFinset w₂ := by
      have h1' : w₁ i.castSucc = w₂ i.castSucc := congrArg Prod.fst heq
      have h2' : w₁ i.succ = w₂ i.succ := congrArg Prod.snd heq
      rw [h1', h2']
      unfold walkEdgeFinset; convert Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact Finset.disjoint_left.mp hd hm1 hm2
  let Eord : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => G.Adj p.1 p.2)
  have hsub : W.image (fun w => (w i.castSucc, w i.succ)) ⊆ Eord := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwalks w hw i⟩
  have hsum_le : ∑ w ∈ W, f (specCoord G (w i.castSucc), specCoord G (w i.succ)) ≤
      ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then f (specCoord G u, specCoord G v) else 0 := by
    calc
      ∑ w ∈ W, f (specCoord G (w i.castSucc), specCoord G (w i.succ))
          = ∑ p ∈ W.image (fun w => (w i.castSucc, w i.succ)),
              f (specCoord G p.1, specCoord G p.2) :=
            (Finset.sum_image (f := fun p : Fin n × Fin n =>
              f (specCoord G p.1, specCoord G p.2)) hinj).symm
      _ ≤ ∑ p ∈ Eord, f (specCoord G p.1, specCoord G p.2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf _)
      _ = ∑ p : Fin n × Fin n, if G.Adj p.1 p.2 then f (specCoord G p.1, specCoord G p.2) else 0 :=
            Finset.sum_filter _ _
      _ = ∑ u : Fin n, ∑ v : Fin n,
            if G.Adj u v then f (specCoord G u, specCoord G v) else 0 :=
            Fintype.sum_prod_type _
  have hcoeff : (1 : ℝ) / (W.card : ℝ) ≤ ε⁻¹ * ((1 : ℝ) / (n : ℝ) ^ 2) := by
    have h1 : ε * (n : ℝ) ^ 2 > 0 := by positivity
    rw [one_div, one_div, ← mul_inv]
    exact inv_anti₀ h1 hcard
  unfold edgeAvg
  calc
    1 / (W.card : ℝ) * ∑ w ∈ W, f (specCoord G (w i.castSucc), specCoord G (w i.succ))
        ≤ (ε⁻¹ * (1 / (n : ℝ) ^ 2)) *
          ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then f (specCoord G u, specCoord G v) else 0 :=
          mul_le_mul hcoeff hsum_le (Finset.sum_nonneg fun _ _ => hf _) (by positivity)
    _ = ε⁻¹ * (1 / (n : ℝ) ^ 2 *
          ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then f (specCoord G u, specCoord G v) else 0) :=
          mul_assoc _ _ _

end FiniteSpectral

/-! ## 3. Iterated kernel `iterW`, `L²` orthogonal series, and weak spectral limit -/

/-- The `(m + 1)`-step iterated kernel `W^{(m+1)}(x, y)`:
`iterW μ W 0 x y = W(x, y)` and `iterW μ W (m + 1) x y = ∫ t, iterW μ W m x t * W(t, y) dμ`. -/
noncomputable def iterW (μ : Measure SpecSpace) (W : SpecSpace × SpecSpace → ℝ) :
    ℕ → SpecSpace → SpecSpace → ℝ
  | 0, x, y => W (x, y)
  | m + 1, x, y => ∫ t, iterW μ W m x t * W (t, y) ∂μ

lemma iterW_nonneg {μ : Measure SpecSpace} {W : SpecSpace × SpecSpace → ℝ}
    (hW0 : ∀ p, 0 ≤ W p) (m : ℕ) (x y : SpecSpace) :
    0 ≤ iterW μ W m x y := by
  induction m generalizing y with
  | zero => exact hW0 (x, y)
  | succ m ih => exact integral_nonneg fun t => mul_nonneg (ih t) (hW0 (t, y))

lemma iterW_le_one {μ : Measure SpecSpace} [IsProbabilityMeasure μ]
    {W : SpecSpace × SpecSpace → ℝ} (hW0 : ∀ p, 0 ≤ W p) (hW1 : ∀ p, W p ≤ 1)
    (m : ℕ) (x y : SpecSpace) :
    iterW μ W m x y ≤ 1 := by
  induction m generalizing y with
  | zero => exact hW1 (x, y)
  | succ m ih =>
      calc
        iterW μ W (m + 1) x y = ∫ t, iterW μ W m x t * W (t, y) ∂μ := rfl
        _ ≤ ∫ _t, (1 : ℝ) ∂μ := by
            by_cases hint : Integrable (fun t => iterW μ W m x t * W (t, y)) μ
            · exact integral_mono hint (integrable_const 1) fun t => by
                nlinarith [ih t, hW0 (t, y), hW1 (t, y), iterW_nonneg (μ := μ) hW0 m x t]
            · rw [integral_undef hint]; simp
        _ = 1 := by simp

lemma iterW_measurable {μ : Measure SpecSpace} [IsProbabilityMeasure μ]
    {W : SpecSpace × SpecSpace → ℝ} (hWm : Measurable W) (m : ℕ) :
    Measurable (fun p : SpecSpace × SpecSpace => iterW μ W m p.1 p.2) := by
  induction m with
  | zero => exact hWm
  | succ m ih =>
      have hprod : StronglyMeasurable
          (fun q : (SpecSpace × SpecSpace) × SpecSpace =>
            iterW μ W m q.1.1 q.2 * W (q.2, q.1.2)) :=
        (ih.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable.mul
          (hWm.comp (measurable_snd.prodMk measurable_fst.snd)).stronglyMeasurable
      exact hprod.integral_prod_right'.measurable

/-- Output of the spectral limit construction in `CLEANING.md` §1 (up to the path-integral formula). -/
structure SpectralLimitData (r : ℕ) (ε : ℝ) where
  μ : ProbabilityMeasure SpecSpace
  ν : ProbabilityMeasure (Fin (r + 1) → SpecSpace)
  W : SpecSpace × SpecSpace → ℝ
  W_meas : Measurable W
  W_nonneg : ∀ p, 0 ≤ W p
  W_le_one : ∀ p, W p ≤ 1
  W_symm : ∀ x y, W (x, y) = W (y, x)
  consec_le : ∀ i : Fin r,
    (ν : Measure (Fin (r + 1) → SpecSpace)).map (fun ω => (ω i.castSucc, ω i.succ)) ≤
      ENNReal.ofReal ε⁻¹ •
        ((μ : Measure SpecSpace).prod (μ : Measure SpecSpace)).withDensity
          (fun p => ENNReal.ofReal (W p))
  iterW_ae_zero : ∀ᵐ ω ∂(ν : Measure (Fin (r + 1) → SpecSpace)),
    iterW (μ : Measure SpecSpace) W (r - 1) (ω 0) (ω (Fin.last r)) = 0

/-- Helper: Cauchy convergence of orthogonal series in a real inner product space. -/
lemma cauchySeq_orthogonal_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℕ → E) (horth : ∀ i j, i ≠ j → @inner ℝ E _ (u i) (u j) = 0)
    (hsumm : Summable (fun j => ‖u j‖ ^ 2)) :
    CauchySeq (fun N => ∑ j ∈ Finset.range N, u j) := by
  have hpyth : ∀ s : Finset ℕ, ‖∑ j ∈ s, u j‖ ^ 2 = ∑ j ∈ s, ‖u j‖ ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hperp : @inner ℝ E _ (u a) (∑ j ∈ s, u j) = 0 := by
          rw [inner_sum]
          exact Finset.sum_eq_zero fun j hj => horth a j (fun h => ha (h ▸ hj))
        rw [norm_add_sq_real, hperp, mul_zero, add_zero, ih]
  rw [Metric.cauchySeq_iff]
  intro δ hδ
  have hcauchy : CauchySeq (fun N => ∑ j ∈ Finset.range N, ‖u j‖ ^ 2) :=
    hsumm.hasSum.tendsto_sum_nat.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N₀, hN₀⟩ := hcauchy (δ ^ 2) (sq_pos_of_pos hδ)
  refine ⟨N₀, fun m hm n hn => ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
  rw [dist_eq_norm]
  have hsub : (∑ j ∈ Finset.range m, u j) - (∑ j ∈ Finset.range n, u j) =
      -(∑ j ∈ (Finset.range n \ Finset.range m), u j) := by
    have hsplit : ∑ j ∈ Finset.range n, u j =
        (∑ j ∈ Finset.range m, u j) + (∑ j ∈ (Finset.range n \ Finset.range m), u j) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; exact (Finset.union_sdiff_of_subset (Finset.range_mono hmn)).symm
    rw [hsplit]; abel
  rw [hsub, norm_neg]
  have hsq : ‖∑ j ∈ (Finset.range n \ Finset.range m), u j‖ ^ 2 < δ ^ 2 := by
    rw [hpyth]
    have hdiff : ∑ j ∈ (Finset.range n \ Finset.range m), ‖u j‖ ^ 2 =
        (∑ j ∈ Finset.range n, ‖u j‖ ^ 2) - (∑ j ∈ Finset.range m, ‖u j‖ ^ 2) := by
      have hsplit : ∑ j ∈ Finset.range n, ‖u j‖ ^ 2 =
          (∑ j ∈ Finset.range m, ‖u j‖ ^ 2) +
          (∑ j ∈ (Finset.range n \ Finset.range m), ‖u j‖ ^ 2) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1; exact (Finset.union_sdiff_of_subset (Finset.range_mono hmn)).symm
      linarith
    rw [hdiff]
    have hbd := hN₀ n hn m hm
    rw [Real.dist_eq] at hbd
    exact (le_abs_self _).trans_lt hbd
  nlinarith [norm_nonneg (∑ j ∈ (Finset.range n \ Finset.range m), u j)]

/-- Helper: Bessel's inequality for a finite family of orthogonal vectors of squared norm `0` or `1`. -/
lemma bessel_finset_of_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℕ → E) (horth : ∀ i j, i ≠ j → @inner ℝ E _ (u i) (u j) = 0)
    (hnorm : ∀ j, ‖u j‖ ^ 2 = 0 ∨ ‖u j‖ ^ 2 = 1) (x : E) (s : Finset ℕ) :
    ∑ j ∈ s, (@inner ℝ E _ x (u j)) ^ 2 ≤ ‖x‖ ^ 2 := by
  let p : E := ∑ j ∈ s, (@inner ℝ E _ x (u j)) • u j
  have hp_norm : ‖p‖ ^ 2 = ∑ j ∈ s, (@inner ℝ E _ x (u j)) ^ 2 := by
    have hinner_p : @inner ℝ E _ p p = ∑ j ∈ s, (@inner ℝ E _ x (u j)) ^ 2 * ‖u j‖ ^ 2 := by
      dsimp only [p]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_sum]
      have hzero : ∀ j ∈ s, j ≠ i →
          @inner ℝ E _ ((@inner ℝ E _ x (u i)) • u i) ((@inner ℝ E _ x (u j)) • u j) = 0 := by
        intro j _ hji
        rw [real_inner_smul_left, real_inner_smul_right, horth i j hji.symm, mul_zero, mul_zero]
      rw [Finset.sum_eq_single i hzero (fun h => absurd hi h)]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    rw [← real_inner_self_eq_norm_sq, hinner_p]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hnorm j with h0 | h1
    · have hu0 : u j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      simp [hu0]
    · rw [h1, mul_one]
  have hxp : @inner ℝ E _ x p = ∑ j ∈ s, (@inner ℝ E _ x (u j)) ^ 2 := by
    dsimp only [p]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right]; ring
  have hnn : 0 ≤ ‖x - p‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, hxp, hp_norm] at hnn
  linarith

/-- Limiting eigenfunction `ψ_j(x) = x_j / ℓ_j` (or `0` if `ℓ_j = 0`). -/
noncomputable def limitPsi (ℓ : ℕ → ℝ) (j : ℕ) (x : SpecSpace) : ℝ :=
  if ℓ j = 0 then 0 else x.1 j / ℓ j

lemma continuous_limitPsi (ℓ : ℕ → ℝ) (j : ℕ) : Continuous (limitPsi ℓ j) := by
  by_cases h0 : ℓ j = 0
  · have : limitPsi ℓ j = fun _ => 0 := funext fun x => by simp [limitPsi, h0]
    rw [this]; exact continuous_const
  · have : limitPsi ℓ j = fun x => x.1 j / ℓ j := funext fun x => by
      simp [limitPsi, h0]
    rw [this]; exact ((continuous_apply j).comp continuous_subtype_val).div_const _

lemma memLp_limitPsi (μ : Measure SpecSpace) [IsProbabilityMeasure μ] (ℓ : ℕ → ℝ) (j : ℕ) :
    MemLp (limitPsi ℓ j) 2 μ :=
  MemLp.of_bound (continuous_limitPsi ℓ j).aestronglyMeasurable
    (if ℓ j = 0 then 0 else 1 / |ℓ j|) (Eventually.of_forall fun x => by
      by_cases h0 : ℓ j = 0
      · simp [limitPsi, h0]
      · simp only [limitPsi, h0, ↓reduceIte, Real.norm_eq_abs, abs_div]
        exact div_le_div_of_nonneg_right (specSpace_abs_le_one x j) (abs_nonneg _))

/-- `L²(μ)` class of `limitPsi ℓ j`. -/
noncomputable def limitPsiL2 (μ : Measure SpecSpace) [IsProbabilityMeasure μ]
    (ℓ : ℕ → ℝ) (j : ℕ) : Lp ℝ 2 μ :=
  (memLp_limitPsi μ ℓ j).toLp (limitPsi ℓ j)

lemma limitPsiL2_inner (μ : Measure SpecSpace) [IsProbabilityMeasure μ] (ℓ : ℕ → ℝ)
    (hmom : ∀ i j : ℕ, ∫ x, x.1 i * x.1 j ∂μ = if i = j then (ℓ i) ^ 2 else 0) (i j : ℕ) :
    @inner ℝ (Lp ℝ 2 μ) _ (limitPsiL2 μ ℓ i) (limitPsiL2 μ ℓ j) =
      if i = j then (if ℓ i = 0 then 0 else 1) else 0 := by
  rw [L2.inner_def]
  have hcongr : (fun x => @inner ℝ ℝ _ ((limitPsiL2 μ ℓ i : SpecSpace → ℝ) x)
      ((limitPsiL2 μ ℓ j : SpecSpace → ℝ) x)) =ᵐ[μ] (fun x => limitPsi ℓ i x * limitPsi ℓ j x) := by
    filter_upwards [(memLp_limitPsi μ ℓ i).coeFn_toLp, (memLp_limitPsi μ ℓ j).coeFn_toLp] with
      x hi hj
    simp only [limitPsiL2, hi, hj, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hcongr]
  by_cases hi0 : ℓ i = 0
  · have hzero : ∀ x, limitPsi ℓ i x * limitPsi ℓ j x = 0 := fun x => by simp [limitPsi, hi0]
    simp [hzero, hi0]
  · by_cases hj0 : ℓ j = 0
    · have hzero : ∀ x, limitPsi ℓ i x * limitPsi ℓ j x = 0 := fun x => by simp [limitPsi, hj0]
      by_cases hij : i = j
      · subst hij; exact absurd hj0 hi0
      · simp [hzero, hij]
    · have heq : (fun x : SpecSpace => limitPsi ℓ i x * limitPsi ℓ j x) =
          fun x => (1 / (ℓ i * ℓ j)) * (x.1 i * x.1 j) := by
        ext x; simp only [limitPsi, hi0, hj0, ↓reduceIte]; ring
      rw [heq, integral_const_mul, hmom i j]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, hi0]; field_simp
      · simp [hij]

/-- Product term `(x, y) ↦ ℓ_j ψ_j(x) ψ_j(y)`. -/
noncomputable def limitKernelTerm (ℓ : ℕ → ℝ) (j : ℕ) (p : SpecSpace × SpecSpace) : ℝ :=
  ℓ j * limitPsi ℓ j p.1 * limitPsi ℓ j p.2

lemma continuous_limitKernelTerm (ℓ : ℕ → ℝ) (j : ℕ) : Continuous (limitKernelTerm ℓ j) :=
  (continuous_const.mul ((continuous_limitPsi ℓ j).comp continuous_fst)).mul
    ((continuous_limitPsi ℓ j).comp continuous_snd)

lemma memLp_limitKernelTerm (μ : Measure SpecSpace) [IsProbabilityMeasure μ]
    (ℓ : ℕ → ℝ) (j : ℕ) : MemLp (limitKernelTerm ℓ j) 2 (μ.prod μ) :=
  MemLp.of_bound (continuous_limitKernelTerm ℓ j).aestronglyMeasurable
    (if ℓ j = 0 then 0 else 1 / |ℓ j|) (Eventually.of_forall fun p => by
      by_cases h0 : ℓ j = 0
      · simp [limitKernelTerm, limitPsi, h0]
      · simp only [limitKernelTerm, limitPsi, h0, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_div]
        have hpos : 0 < |ℓ j| := abs_pos.mpr h0
        have h1 := specSpace_abs_le_one p.1 j
        have h2 := specSpace_abs_le_one p.2 j
        have heq : |ℓ j| * (|p.1.1 j| / |ℓ j|) * (|p.2.1 j| / |ℓ j|) =
            |p.1.1 j| * |p.2.1 j| / |ℓ j| := by field_simp
        rw [heq]
        exact div_le_div_of_nonneg_right
          (by nlinarith [abs_nonneg (p.1.1 j), abs_nonneg (p.2.1 j)]) hpos.le)

/-- `L²(μ × μ)` class of `limitKernelTerm ℓ j`. -/
noncomputable def limitKernelTermL2 (μ : Measure SpecSpace) [IsProbabilityMeasure μ]
    (ℓ : ℕ → ℝ) (j : ℕ) : Lp ℝ 2 (μ.prod μ) :=
  (memLp_limitKernelTerm μ ℓ j).toLp (limitKernelTerm ℓ j)

lemma limitKernelTermL2_inner (μ : Measure SpecSpace) [IsProbabilityMeasure μ] (ℓ : ℕ → ℝ)
    (hmom : ∀ i j : ℕ, ∫ x, x.1 i * x.1 j ∂μ = if i = j then (ℓ i) ^ 2 else 0) (i j : ℕ) :
    @inner ℝ (Lp ℝ 2 (μ.prod μ)) _ (limitKernelTermL2 μ ℓ i) (limitKernelTermL2 μ ℓ j) =
      if i = j then (ℓ i) ^ 2 else 0 := by
  rw [L2.inner_def]
  have hcongr : ∀ᵐ p ∂(μ.prod μ),
      @inner ℝ ℝ _ ((limitKernelTermL2 μ ℓ i : SpecSpace × SpecSpace → ℝ) p)
        ((limitKernelTermL2 μ ℓ j : SpecSpace × SpecSpace → ℝ) p) =
      (ℓ i * ℓ j) * ((limitPsi ℓ i p.1 * limitPsi ℓ j p.1) *
        (limitPsi ℓ i p.2 * limitPsi ℓ j p.2)) := by
    filter_upwards [(memLp_limitKernelTerm μ ℓ i).coeFn_toLp,
      (memLp_limitKernelTerm μ ℓ j).coeFn_toLp] with p hi hj
    simp only [limitKernelTermL2, hi, hj, RCLike.inner_apply, conj_trivial]
    unfold limitKernelTerm; ring
  rw [integral_congr_ae hcongr, integral_const_mul,
    integral_prod_mul (f := fun x => limitPsi ℓ i x * limitPsi ℓ j x)
      (g := fun y => limitPsi ℓ i y * limitPsi ℓ j y)]
  have h1 : ∫ x, limitPsi ℓ i x * limitPsi ℓ j x ∂μ =
      @inner ℝ (Lp ℝ 2 μ) _ (limitPsiL2 μ ℓ i) (limitPsiL2 μ ℓ j) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_limitPsi μ ℓ i).coeFn_toLp, (memLp_limitPsi μ ℓ j).coeFn_toLp] with
      x hi hj
    simp only [limitPsiL2, hi, hj, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h1, limitPsiL2_inner μ ℓ hmom i j]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : ℓ i = 0
    · simp [hi0]
    · simp [hi0, sq]
  · simp [hij]

/-- Construct the `L²(μ × μ)` kernel `W_L2 = ∑_j ℓ_j (ψ_j ⊗ ψ_j)` with `∫ |W_L2| ≤ 1`. -/
lemma exists_limitKernel_L2 (μ : Measure SpecSpace) [IsProbabilityMeasure μ] (ℓ : ℕ → ℝ)
    (hℓ_sq : ∀ N, ∑ j ∈ Finset.range N, (ℓ j) ^ 2 ≤ 1)
    (hmom : ∀ i j : ℕ, ∫ x, x.1 i * x.1 j ∂μ = if i = j then (ℓ i) ^ 2 else 0) :
    ∃ W_L2 : Lp ℝ 2 (μ.prod μ),
      Tendsto (fun N => ∑ j ∈ Finset.range N, limitKernelTermL2 μ ℓ j) atTop (𝓝 W_L2) ∧
      ∫ p, |(W_L2 : SpecSpace × SpecSpace → ℝ) p| ∂(μ.prod μ) ≤ 1 := by
  have hℓ_summ : Summable (fun j => (ℓ j) ^ 2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) hℓ_sq
  have hterm_inner := limitKernelTermL2_inner μ ℓ hmom
  have hW_cauchy : CauchySeq (fun N => ∑ j ∈ Finset.range N, limitKernelTermL2 μ ℓ j) := by
    refine cauchySeq_orthogonal_sum (limitKernelTermL2 μ ℓ) (fun i j hij => by
      simp [hterm_inner, hij]) ?_
    refine hℓ_summ.congr fun j => ?_
    rw [← real_inner_self_eq_norm_sq, hterm_inner]
    simp only [↓reduceIte]
  obtain ⟨W_L2, hW_L2_lim⟩ := cauchySeq_tendsto_of_complete hW_cauchy
  have hW_norm : ‖W_L2‖ ≤ 1 := by
    have hnorm_lim : Tendsto (fun N => ‖∑ j ∈ Finset.range N, limitKernelTermL2 μ ℓ j‖ ^ 2)
        atTop (𝓝 (‖W_L2‖ ^ 2)) := hW_L2_lim.norm.pow 2
    have hpyth : ∀ N, ‖∑ j ∈ Finset.range N, limitKernelTermL2 μ ℓ j‖ ^ 2 ≤ 1 := by
      intro N
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have heq : ∑ i ∈ Finset.range N,
          @inner ℝ (Lp ℝ 2 (μ.prod μ)) _ (limitKernelTermL2 μ ℓ i)
            (∑ j ∈ Finset.range N, limitKernelTermL2 μ ℓ j) =
          ∑ i ∈ Finset.range N, (ℓ i) ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [inner_sum, Finset.sum_eq_single i
          (fun j _ hji => by simp [hterm_inner, hji.symm]) (fun h => absurd hi h)]
        rw [hterm_inner]; simp only [↓reduceIte]
      rw [heq]; exact hℓ_sq N
    have hsq : ‖W_L2‖ ^ 2 ≤ 1 := le_of_tendsto hnorm_lim (Eventually.of_forall hpyth)
    nlinarith [norm_nonneg W_L2]
  have hW_L1 : ∫ p, |(W_L2 : SpecSpace × SpecSpace → ℝ) p| ∂(μ.prod μ) ≤ 1 := by
    have hone_mem : MemLp (fun _ : SpecSpace × SpecSpace => (1 : ℝ)) 2 (μ.prod μ) :=
      memLp_const (1 : ℝ)
    let oneLp : Lp ℝ 2 (μ.prod μ) := hone_mem.toLp (fun _ => (1 : ℝ))
    have habs_mem : MemLp (fun p => |(W_L2 : SpecSpace × SpecSpace → ℝ) p|) 2 (μ.prod μ) :=
      (Lp.memLp W_L2).abs
    let W_abs : Lp ℝ 2 (μ.prod μ) := habs_mem.toLp (fun p => |(W_L2 : SpecSpace × SpecSpace → ℝ) p|)
    have hinner_eq : ∫ p, |(W_L2 : SpecSpace × SpecSpace → ℝ) p| ∂(μ.prod μ) =
        @inner ℝ (Lp ℝ 2 (μ.prod μ)) _ oneLp W_abs := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hone_mem.coeFn_toLp, habs_mem.coeFn_toLp] with p h1 h2
      simp only [oneLp, W_abs, h1, h2, RCLike.inner_apply, conj_trivial, mul_one]
    have hnorm_abs : ‖W_abs‖ = ‖W_L2‖ := by
      have hsq : ‖W_abs‖ ^ 2 = ‖W_L2‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [habs_mem.coeFn_toLp] with p hp
        simp only [W_abs, hp, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
      nlinarith [norm_nonneg W_abs, norm_nonneg W_L2]
    have hnorm_one : ‖oneLp‖ = 1 := by
      have hsq : ‖oneLp‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hcongr : ∀ᵐ p ∂(μ.prod μ),
            @inner ℝ ℝ _ ((oneLp : SpecSpace × SpecSpace → ℝ) p)
              ((oneLp : SpecSpace × SpecSpace → ℝ) p) = 1 := by
          filter_upwards [hone_mem.coeFn_toLp] with p hp
          simp only [oneLp, hp, RCLike.inner_apply, conj_trivial, mul_one]
        rw [integral_congr_ae hcongr]; simp
      nlinarith [norm_nonneg oneLp]
    calc
      ∫ p, |(W_L2 : SpecSpace × SpecSpace → ℝ) p| ∂(μ.prod μ)
          = @inner ℝ (Lp ℝ 2 (μ.prod μ)) _ oneLp W_abs := hinner_eq
      _ ≤ ‖oneLp‖ * ‖W_abs‖ := real_inner_le_norm _ _
      _ = ‖W_L2‖ := by rw [hnorm_one, one_mul, hnorm_abs]
      _ ≤ 1 := hW_norm
  exact ⟨W_L2, hW_L2_lim, hW_L1⟩

lemma ae_zero_coord_of_moment (μ : Measure SpecSpace) [IsProbabilityMeasure μ] (ℓ : ℕ → ℝ)
    (hmom : ∀ i j : ℕ, ∫ x, x.1 i * x.1 j ∂μ = if i = j then (ℓ i) ^ 2 else 0) :
    ∀ᵐ x ∂μ, ∀ j, ℓ j = 0 → x.1 j = 0 := by
  rw [ae_all_iff]
  intro j
  by_cases hj0 : ℓ j = 0
  · have hint : ∫ x, (x.1 j) ^ 2 ∂μ = 0 := by
      have := hmom j j
      simp only [↓reduceIte, hj0, zero_pow (by norm_num : 2 ≠ 0)] at this
      simpa [sq] using this
    have hcont : Continuous (fun x : SpecSpace => (x.1 j) ^ 2) :=
      ((continuous_apply j).comp continuous_subtype_val).pow 2
    have hAE := (integral_eq_zero_iff_of_nonneg (fun x : SpecSpace => sq_nonneg (x.1 j))
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint
    filter_upwards [hAE] with x hx _
    exact sq_eq_zero_iff.mp hx
  · exact Eventually.of_forall fun _ h => absurd h hj0

/-- Pointwise a.e. evaluation of a finite sum in `L²`. -/
lemma lp_coeFn_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    (⇑(∑ i ∈ s, f i) : α → ℝ) =ᵐ[μ] fun x => ∑ i ∈ s, (⇑(f i) : α → ℝ) x := by
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      simpa using hx
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hs
      rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]

/-- Row `W(x, ·)` equals `∑ x_j ψ_j` in `L²(μ)` for `μ`-a.e. `x`. -/
lemma rowW_ae_eq_specRow (μ : Measure SpecSpace) [IsProbabilityMeasure μ] (ℓ : ℕ → ℝ)
    (hmom : ∀ i j : ℕ, ∫ x, x.1 i * x.1 j ∂μ = if i = j then (ℓ i) ^ 2 else 0)
    (W : SpecSpace × SpecSpace → ℝ) (hWm : Measurable W) (hW0 : ∀ p, 0 ≤ W p) (hW1 : ∀ p, W p ≤ 1)
    (hW_L2 : Tendsto (fun N => ∑ j ∈ Finset.range N, limitKernelTermL2 μ ℓ j) atTop
      (𝓝 ((MemLp.of_bound (μ := μ.prod μ) hWm.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hW0 p)]; exact hW1 p)).toLp W)))
    (specRow : SpecSpace → Lp ℝ 2 μ)
    (hspecRow_lim : ∀ x, Tendsto (fun N => ∑ j ∈ Finset.range N, (x.1 j) • limitPsiL2 μ ℓ j)
      atTop (𝓝 (specRow x))) :
    ∀ᵐ x ∂μ, (MemLp.of_bound (μ := μ) (f := fun y => W (x, y))
      (hWm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hW0 (x, y))]; exact hW1 (x, y))).toLp
      (fun y => W (x, y)) = specRow x := by
  have hae_all_zero := ae_zero_coord_of_moment μ ℓ hmom
  have hrow_mem : ∀ x, MemLp (fun y => W (x, y)) 2 μ := fun x =>
    MemLp.of_bound (μ := μ) (f := fun y => W (x, y))
      (hWm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hW0 (x, y))]; exact hW1 (x, y))
  let Rsum : ℕ → SpecSpace → SpecSpace → ℝ := fun N x y =>
    ∑ j ∈ Finset.range N, x.1 j * limitPsi ℓ j y
  have hR_norm_eq : ∀ N x,
      ‖(hrow_mem x).toLp (fun y => W (x, y)) -
        ∑ j ∈ Finset.range N, (x.1 j) • limitPsiL2 μ ℓ j‖ ^ 2 =
      ∫ y, (W (x, y) - Rsum N x y) ^ 2 ∂μ := by
    intro N x
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hsum_fn := lp_coeFn_sum (Finset.range N) (fun j => (x.1 j) • limitPsiL2 μ ℓ j)
    have hterm_ae : ∀ j ∈ Finset.range N, ∀ᵐ y ∂μ,
        (((x.1 j) • limitPsiL2 μ ℓ j : Lp ℝ 2 μ) : SpecSpace → ℝ) y = x.1 j * limitPsi ℓ j y := by
      intro j _
      filter_upwards [Lp.coeFn_smul (x.1 j) (limitPsiL2 μ ℓ j),
        (memLp_limitPsi μ ℓ j).coeFn_toLp] with y h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul]
      dsimp only [limitPsiL2]
      rw [h2]
    have hall := (ae_ball_iff (Finset.countable_toSet _)).mpr hterm_ae
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hrow_mem x).toLp (fun y => W (x, y)))
      (∑ j ∈ Finset.range N, (x.1 j) • limitPsiL2 μ ℓ j),
      (hrow_mem x).coeFn_toLp, hsum_fn, hall] with y hsub hWae hSae hTae
    have hS : (((∑ j ∈ Finset.range N, (x.1 j) • limitPsiL2 μ ℓ j : Lp ℝ 2 μ) :
        SpecSpace → ℝ) y) = Rsum N x y := by
      rw [hSae]
      exact Finset.sum_congr rfl fun j hj => hTae j hj
    rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hWae, hS, sq]
  have hR_int : Tendsto (fun N => ∫ x, ∫ y, (W (x, y) - Rsum N x y) ^ 2 ∂μ ∂μ) atTop (𝓝 0) := by
    have hW_mem : MemLp W 2 (μ.prod μ) :=
      MemLp.of_bound (μ := μ.prod μ) hWm.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hW0 p)]; exact hW1 p)
    let W_lp := hW_mem.toLp W
    have hnorm_lim : Tendsto (fun N => ‖W_lp - ∑ j ∈ Finset.range N, limitKernelTermL2 μ ℓ j‖ ^ 2)
        atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := W_lp)).sub hW_L2
      rw [sub_self] at hsub
      simpa using hsub.norm.pow 2
    refine hnorm_lim.congr fun N => ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hfst : ∀ᵐ p ∂(μ.prod μ), ∀ j', ℓ j' = 0 → p.1.1 j' = 0 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae_all_zero
    have hae_fin : ∀ j ∈ Finset.range N, ∀ᵐ p ∂(μ.prod μ),
        ((limitKernelTermL2 μ ℓ j : SpecSpace × SpecSpace → ℝ) p) = p.1.1 j * limitPsi ℓ j p.2 := by
      intro j _
      filter_upwards [(memLp_limitKernelTerm μ ℓ j).coeFn_toLp, hfst] with p hp hzero
      simp only [limitKernelTermL2, hp]
      unfold limitKernelTerm
      by_cases hj0 : ℓ j = 0
      · simp [limitPsi, hj0, hzero j hj0]
      · simp only [limitPsi, hj0, ↓reduceIte]; field_simp
    have hsum_fn := lp_coeFn_sum (Finset.range N) (fun j => limitKernelTermL2 μ ℓ j)
    have hae_all := (ae_ball_iff (Finset.countable_toSet _)).mpr hae_fin
    have hcongr_prod : ∀ᵐ p ∂(μ.prod μ),
        @inner ℝ ℝ _
          (((W_lp - ∑ j ∈ Finset.range N, limitKernelTermL2 μ ℓ j : Lp ℝ 2 (μ.prod μ)) :
            SpecSpace × SpecSpace → ℝ) p)
          (((W_lp - ∑ j ∈ Finset.range N, limitKernelTermL2 μ ℓ j : Lp ℝ 2 (μ.prod μ)) :
            SpecSpace × SpecSpace → ℝ) p) =
        (W p - Rsum N p.1 p.2) ^ 2 := by
      filter_upwards [Lp.coeFn_sub W_lp (∑ j ∈ Finset.range N, limitKernelTermL2 μ ℓ j),
        hW_mem.coeFn_toLp, hsum_fn, hae_all] with p hsub hWae hSae hall
      have hS : (((∑ j ∈ Finset.range N, limitKernelTermL2 μ ℓ j : Lp ℝ 2 (μ.prod μ)) :
          SpecSpace × SpecSpace → ℝ) p) = Rsum N p.1 p.2 := by
        rw [hSae]; exact Finset.sum_congr rfl fun j hj => hall j hj
      rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply]
      dsimp only [W_lp]
      rw [hWae, hS, sq]
    rw [integral_congr_ae hcongr_prod]
    have hRcont : Continuous (fun p : SpecSpace × SpecSpace => Rsum N p.1 p.2) :=
      continuous_finsetSum _ fun j _ =>
        (((continuous_apply j).comp continuous_subtype_val).comp continuous_fst).mul
          ((continuous_limitPsi ℓ j).comp continuous_snd)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hRcont.continuousOn
    have hint_sq : Integrable (fun p : SpecSpace × SpecSpace => (W p - Rsum N p.1 p.2) ^ 2)
        (μ.prod μ) := by
      refine (MemLp.of_bound (f := fun p : SpecSpace × SpecSpace => (W p - Rsum N p.1 p.2) ^ 2)
        ((hWm.aestronglyMeasurable.sub hRcont.aestronglyMeasurable).pow 2)
        ((1 + M) ^ 2) (Eventually.of_forall fun p => ?_)).integrable le_rfl
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |W p - Rsum N p.1 p.2| ≤ 1 + M :=
        (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (hW0 p)]; exact hW1 p)
          (by simpa [Real.norm_eq_abs] using hM p (Set.mem_univ p)))
      nlinarith [sq_abs (W p - Rsum N p.1 p.2), abs_nonneg (W p - Rsum N p.1 p.2)]
    exact integral_prod _ hint_sq
  have hsubseq : ∀ k : ℕ, ∃ N : ℕ, k ≤ N ∧
      ∫ x, ∫ y, (W (x, y) - Rsum N x y) ^ 2 ∂μ ∂μ ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hR_int) ((1 / 2 : ℝ) ^ k) (by positivity)
    refine ⟨max k N, le_max_left k N, ?_⟩
    have hlt := hN (max k N) (le_max_right k N)
    rw [Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans hlt.le
  choose Nk hNk_ge hNk using hsubseq
  let f : ℕ → SpecSpace → ℝ := fun k x => ∫ y, (W (x, y) - Rsum (Nk k) x y) ^ 2 ∂μ
  have hf_nn : ∀ k x, 0 ≤ f k x := fun k x => integral_nonneg fun _ => sq_nonneg _
  have hf_meas : ∀ k, Measurable (f k) := fun k => by
    have hRcont : Continuous (fun p : SpecSpace × SpecSpace => Rsum (Nk k) p.1 p.2) :=
      continuous_finsetSum _ fun j _ =>
        (((continuous_apply j).comp continuous_subtype_val).comp continuous_fst).mul
          ((continuous_limitPsi ℓ j).comp continuous_snd)
    exact ((hWm.sub hRcont.measurable).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hf_int : ∀ k, Integrable (f k) μ := fun k => by
    have hRcont : Continuous (fun p : SpecSpace × SpecSpace => Rsum (Nk k) p.1 p.2) :=
      continuous_finsetSum _ fun j _ =>
        (((continuous_apply j).comp continuous_subtype_val).comp continuous_fst).mul
          ((continuous_limitPsi ℓ j).comp continuous_snd)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hRcont.continuousOn
    refine (MemLp.of_bound (hf_meas k).aestronglyMeasurable ((1 + M) ^ 2)
      (Eventually.of_forall fun x => ?_)).integrable le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn k x)]
    calc
      f k x ≤ ∫ _y, (1 + M) ^ 2 ∂μ := by
        refine integral_mono ?_ (integrable_const _) fun y => ?_
        · refine (MemLp.of_bound (f := fun y => (W (x, y) - Rsum (Nk k) x y) ^ 2)
            (((hWm.comp (measurable_const.prodMk measurable_id)).sub
              (hRcont.comp (continuous_const.prodMk continuous_id)).measurable).pow_const 2).aestronglyMeasurable
            ((1 + M) ^ 2) (Eventually.of_forall fun y => ?_)).integrable le_rfl
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : |W (x, y) - Rsum (Nk k) x y| ≤ 1 + M :=
            (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (hW0 _)]; exact hW1 _)
              (by simpa [Real.norm_eq_abs] using hM (x, y) (Set.mem_univ _)))
          nlinarith [sq_abs (W (x, y) - Rsum (Nk k) x y), abs_nonneg (W (x, y) - Rsum (Nk k) x y)]
        · have h1 : |W (x, y) - Rsum (Nk k) x y| ≤ 1 + M :=
            (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (hW0 _)]; exact hW1 _)
              (by simpa [Real.norm_eq_abs] using hM (x, y) (Set.mem_univ _)))
          nlinarith [sq_abs (W (x, y) - Rsum (Nk k) x y), abs_nonneg (W (x, y) - Rsum (Nk k) x y)]
      _ = (1 + M) ^ 2 := by simp
  have hlt_top : ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal (f k x) ∂μ < ∞ := by
    rw [lintegral_tsum (f := fun k x => ENNReal.ofReal (f k x))
      (fun k => (ENNReal.measurable_ofReal.comp (hf_meas k)).aemeasurable)]
    calc
      ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (f k x) ∂μ
          = ∑' k : ℕ, ENNReal.ofReal (∫ x, f k x ∂μ) := by
            congr 1; ext k
            exact (ofReal_integral_eq_lintegral_ofReal (hf_int k)
              (Eventually.of_forall (hf_nn k))).symm
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
            ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hNk k)
      _ = ENNReal.ofReal (∑' k : ℕ, (1 / 2 : ℝ) ^ k) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      _ < ∞ := ENNReal.ofReal_lt_top
  have htsum_meas : Measurable (fun x : SpecSpace => ∑' k : ℕ, ENNReal.ofReal (f k x)) := by
    have heq : (fun x : SpecSpace => ∑' k : ℕ, ENNReal.ofReal (f k x)) =
        fun x => ⨆ N : ℕ, ∑ k ∈ Finset.range N, ENNReal.ofReal (f k x) := by
      ext x; exact ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup fun N =>
      Finset.measurable_sum (Finset.range N) fun k _ => ENNReal.measurable_ofReal.comp (hf_meas k)
  have hae_fin : ∀ᵐ x ∂μ, (∑' k : ℕ, ENNReal.ofReal (f k x)) ≠ ∞ := by
    filter_upwards [ae_lt_top htsum_meas hlt_top.ne] with x hx
    exact hx.ne
  have hNk_top : Tendsto Nk atTop atTop := tendsto_atTop_mono hNk_ge tendsto_id
  filter_upwards [hae_fin] with x hx
  have hterm0 : Tendsto (fun k => ENNReal.ofReal (f k x)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx
  have hf0 : Tendsto (fun k => f k x) atTop (𝓝 0) := by
    have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hterm0
    simpa using h1.congr fun k => ENNReal.toReal_ofReal (hf_nn k x)
  have hnorm0 : Tendsto (fun k =>
      ‖(hrow_mem x).toLp (fun y => W (x, y)) - ∑ j ∈ Finset.range (Nk k), (x.1 j) • limitPsiL2 μ ℓ j‖)
      atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hf0
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k => ?_
    change Real.sqrt (∫ y, (W (x, y) - Rsum (Nk k) x y) ^ 2 ∂μ) = _
    rw [← hR_norm_eq (Nk k) x, Real.sqrt_sq (norm_nonneg _)]
  have hlim1 : Tendsto (fun k => ∑ j ∈ Finset.range (Nk k), (x.1 j) • limitPsiL2 μ ℓ j) atTop
      (𝓝 ((hrow_mem x).toLp (fun y => W (x, y)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [norm_sub_rev] using hnorm0
  exact tendsto_nhds_unique hlim1 ((hspecRow_lim x).comp hNk_top)

/-- Pointwise path-integral formula outside a single `μ`-null set `N₀`:
for ALL `m : ℕ` and ALL `x, y ∉ N₀`, `iterW μ W (m + 1) x y = ∑' j, (ℓ j)^m * x_j * y_j`. -/
lemma iterW_eq_L_r_ae_endpoints
    (μ : Measure SpecSpace) [IsProbabilityMeasure μ]
    (ℓ : ℕ → ℝ) (hℓ_abs : ∀ j, |ℓ j| ≤ 1)
    (hmom : ∀ i j : ℕ, ∫ x, x.1 i * x.1 j ∂μ = if i = j then (ℓ i) ^ 2 else 0)
    (W : SpecSpace × SpecSpace → ℝ)
    (hWm : Measurable W) (hW0 : ∀ p, 0 ≤ W p) (hW1 : ∀ p, W p ≤ 1)
    (hWsymm : ∀ x y, W (x, y) = W (y, x))
    (hW_L2 : Tendsto (fun N => ∑ j ∈ Finset.range N, limitKernelTermL2 μ ℓ j) atTop
      (𝓝 ((MemLp.of_bound (μ := μ.prod μ) hWm.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hW0 p)]; exact hW1 p)).toLp W))) :
    ∃ N₀ : Set SpecSpace, μ N₀ = 0 ∧ ∀ m : ℕ, ∀ x ∉ N₀, ∀ y ∉ N₀,
      iterW μ W (m + 1) x y = ∑' j : ℕ, (ℓ j) ^ m * x.1 j * y.1 j := by
  have hΨ_inner := limitPsiL2_inner μ ℓ hmom
  have hΨ_orth : ∀ i j, i ≠ j → @inner ℝ (Lp ℝ 2 μ) _ (limitPsiL2 μ ℓ i) (limitPsiL2 μ ℓ j) = 0 :=
    fun i j hij => by simp [hΨ_inner, hij]
  have hΨ_norm_sq : ∀ j, ‖limitPsiL2 μ ℓ j‖ ^ 2 = if ℓ j = 0 then 0 else 1 := fun j => by
    rw [← real_inner_self_eq_norm_sq, hΨ_inner]; simp only [↓reduceIte]
  have hspec_cauchy : ∀ (m : ℕ) (x : SpecSpace),
      CauchySeq (fun N => ∑ j ∈ Finset.range N, ((ℓ j) ^ m * x.1 j) • limitPsiL2 μ ℓ j) := by
    intro m x
    refine cauchySeq_orthogonal_sum (fun j => ((ℓ j) ^ m * x.1 j) • limitPsiL2 μ ℓ j) ?_ ?_
    · intro i j hij
      rw [real_inner_smul_left, real_inner_smul_right, hΨ_orth i j hij, mul_zero, mul_zero]
    · refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) (specSpace_summable_sq x)
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, hΨ_norm_sq j]
      have hl1 : ((ℓ j) ^ m) ^ 2 ≤ 1 := by
        have h1 : |(ℓ j) ^ m| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hℓ_abs j)
        nlinarith [sq_abs ((ℓ j) ^ m), abs_nonneg ((ℓ j) ^ m)]
      split_ifs
      · simp [sq_nonneg]
      · nlinarith [sq_nonneg (x.1 j)]
  let specIter : ℕ → SpecSpace → Lp ℝ 2 μ := fun m x =>
    Classical.choose (cauchySeq_tendsto_of_complete (hspec_cauchy m x))
  have hspecIter_lim : ∀ m x,
      Tendsto (fun N => ∑ j ∈ Finset.range N, ((ℓ j) ^ m * x.1 j) • limitPsiL2 μ ℓ j) atTop
        (𝓝 (specIter m x)) := fun m x =>
    Classical.choose_spec (cauchySeq_tendsto_of_complete (hspec_cauchy m x))
  have hiter_mem : ∀ (m : ℕ) (x : SpecSpace), MemLp (fun y => iterW μ W m x y) 2 μ := fun m x =>
    MemLp.of_bound (f := fun y => iterW μ W m x y)
      ((iterW_measurable hWm m).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      1 (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (iterW_nonneg hW0 m x y)]
        exact iterW_le_one hW0 hW1 m x y)
  let iterW_L2 : ℕ → SpecSpace → Lp ℝ 2 μ := fun m x => (hiter_mem m x).toLp (fun y => iterW μ W m x y)
  have hrow_ae : ∀ᵐ x ∂μ, iterW_L2 0 x = specIter 0 x := by
    have h0 := rowW_ae_eq_specRow μ ℓ hmom W hWm hW0 hW1 hW_L2 (specIter 0)
      (fun x => by simpa [pow_zero, one_mul] using hspecIter_lim 0 x)
    filter_upwards [h0] with x hx
    refine (Lp.ext ?_).trans hx
    have hWrow_mem : MemLp (fun y => W (x, y)) 2 μ :=
      MemLp.of_bound (μ := μ) (f := fun y => W (x, y))
        (hWm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hW0 (x, y))]; exact hW1 (x, y))
    filter_upwards [(hiter_mem 0 x).coeFn_toLp, hWrow_mem.coeFn_toLp] with y h1 h2
    dsimp only [iterW_L2]
    exact h1.trans h2.symm
  let N₀ : Set SpecSpace := {x | ¬ (iterW_L2 0 x = specIter 0 x ∧ ∀ j, ℓ j = 0 → x.1 j = 0)}
  have hN₀ : μ N₀ = 0 := by
    have hgood := hrow_ae.and (ae_zero_coord_of_moment μ ℓ hmom)
    rwa [ae_iff] at hgood
  have hinner_spec : ∀ (m : ℕ) (x y : SpecSpace), (∀ j, ℓ j = 0 → y.1 j = 0) →
      @inner ℝ (Lp ℝ 2 μ) _ (specIter m x) (specIter 0 y) =
      ∑' j : ℕ, (ℓ j) ^ m * x.1 j * y.1 j := by
    intro m x y hy0
    have hlim : Tendsto (fun N =>
        @inner ℝ (Lp ℝ 2 μ) _
          (∑ j ∈ Finset.range N, ((ℓ j) ^ m * x.1 j) • limitPsiL2 μ ℓ j)
          (∑ j ∈ Finset.range N, ((ℓ j) ^ 0 * y.1 j) • limitPsiL2 μ ℓ j))
        atTop (𝓝 (@inner ℝ (Lp ℝ 2 μ) _ (specIter m x) (specIter 0 y))) :=
      (continuous_inner.tendsto _).comp ((hspecIter_lim m x).prodMk_nhds (hspecIter_lim 0 y))
    have hfin : ∀ N,
        @inner ℝ (Lp ℝ 2 μ) _ (∑ j ∈ Finset.range N, ((ℓ j) ^ m * x.1 j) • limitPsiL2 μ ℓ j)
          (∑ j ∈ Finset.range N, ((ℓ j) ^ 0 * y.1 j) • limitPsiL2 μ ℓ j) =
        ∑ j ∈ Finset.range N, (ℓ j) ^ m * x.1 j * y.1 j := by
      intro N
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [real_inner_smul_left, inner_sum]
      have hzero : ∀ j ∈ Finset.range N, j ≠ i →
          @inner ℝ (Lp ℝ 2 μ) _ (limitPsiL2 μ ℓ i) (((ℓ j) ^ 0 * y.1 j) • limitPsiL2 μ ℓ j) = 0 := by
        intro j _ hji
        rw [real_inner_smul_right, hΨ_orth i j hji.symm, mul_zero]
      rw [Finset.sum_eq_single i hzero (fun h => absurd hi h)]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hΨ_norm_sq i, pow_zero, one_mul]
      by_cases hi0 : ℓ i = 0
      · simp [hi0, hy0 i hi0]
      · simp only [hi0, ↓reduceIte, mul_one]
    have hsumm : Summable (fun j => (ℓ j) ^ m * x.1 j * y.1 j) :=
      Summable.of_norm_bounded (g := fun j => |x.1 j * y.1 j|)
        (specSpace_summable_abs_mul x y) fun j => by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_pow]
        have h1 : |ℓ j| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) (hℓ_abs j)
        nlinarith [abs_nonneg (x.1 j * y.1 j)]
    exact tendsto_nhds_unique (hlim.congr hfin) hsumm.hasSum.tendsto_sum_nat
  have hind : ∀ m : ℕ, ∀ x ∉ N₀, iterW_L2 m x = specIter m x := by
    intro m
    induction m with
    | zero =>
        intro x hx; simp only [N₀, Set.mem_ofPred_eq, not_not] at hx; exact hx.1
    | succ m ih =>
        intro x hx
        have hpt : ∀ y ∉ N₀, iterW μ W (m + 1) x y = ∑' j : ℕ, (ℓ j) ^ m * x.1 j * y.1 j := by
          intro y hy
          simp only [N₀, Set.mem_ofPred_eq, not_not] at hy
          have hiter_eq : iterW μ W (m + 1) x y =
              @inner ℝ (Lp ℝ 2 μ) _ (iterW_L2 m x) (iterW_L2 0 y) := by
            rw [L2.inner_def]
            change ∫ t, iterW μ W m x t * W (t, y) ∂μ = _
            refine integral_congr_ae ?_
            filter_upwards [(hiter_mem m x).coeFn_toLp, (hiter_mem 0 y).coeFn_toLp] with t ht1 ht2
            dsimp only [iterW_L2]
            rw [RCLike.inner_apply, conj_trivial, ht1, ht2]
            dsimp only [iterW]
            rw [hWsymm t y, mul_comm]
          rw [hiter_eq, ih x hx, hy.1, hinner_spec m x y hy.2]
        have hlim_iter : Tendsto
            (fun N => ∑ j ∈ Finset.range N, ((ℓ j) ^ (m + 1) * x.1 j) • limitPsiL2 μ ℓ j)
            atTop (𝓝 (iterW_L2 (m + 1) x)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          let gN : ℕ → SpecSpace → ℝ := fun N y =>
            (∑ j ∈ Finset.range N, ((ℓ j) ^ (m + 1) * x.1 j) * limitPsi ℓ j y -
              iterW μ W (m + 1) x y) ^ 2
          have hsq_lim : Tendsto (fun N =>
              ‖(∑ j ∈ Finset.range N, ((ℓ j) ^ (m + 1) * x.1 j) • limitPsiL2 μ ℓ j) -
                iterW_L2 (m + 1) x‖ ^ 2) atTop (𝓝 0) := by
            have heq_int : ∀ N,
                ‖(∑ j ∈ Finset.range N, ((ℓ j) ^ (m + 1) * x.1 j) • limitPsiL2 μ ℓ j) -
                  iterW_L2 (m + 1) x‖ ^ 2 = ∫ y, gN N y ∂μ := by
              intro N
              rw [← real_inner_self_eq_norm_sq, L2.inner_def]
              have hsum_fn := lp_coeFn_sum (Finset.range N)
                (fun j => ((ℓ j) ^ (m + 1) * x.1 j) • limitPsiL2 μ ℓ j)
              have hterm_ae : ∀ j ∈ Finset.range N, ∀ᵐ y ∂μ,
                  ((((ℓ j) ^ (m + 1) * x.1 j) • limitPsiL2 μ ℓ j : Lp ℝ 2 μ) : SpecSpace → ℝ) y =
                  ((ℓ j) ^ (m + 1) * x.1 j) * limitPsi ℓ j y := by
                intro j _
                filter_upwards [Lp.coeFn_smul ((ℓ j) ^ (m + 1) * x.1 j) (limitPsiL2 μ ℓ j),
                  (memLp_limitPsi μ ℓ j).coeFn_toLp] with y h1 h2
                rw [h1, Pi.smul_apply, smul_eq_mul]
                dsimp only [limitPsiL2]
                rw [h2]
              have hall := (ae_ball_iff (Finset.countable_toSet _)).mpr hterm_ae
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_sub
                (∑ j ∈ Finset.range N, ((ℓ j) ^ (m + 1) * x.1 j) • limitPsiL2 μ ℓ j)
                (iterW_L2 (m + 1) x),
                (hiter_mem (m + 1) x).coeFn_toLp, hsum_fn, hall] with y hsub hIae hSae hTae
              have hS : (((∑ j ∈ Finset.range N, ((ℓ j) ^ (m + 1) * x.1 j) • limitPsiL2 μ ℓ j :
                  Lp ℝ 2 μ) : SpecSpace → ℝ) y) =
                  ∑ j ∈ Finset.range N, ((ℓ j) ^ (m + 1) * x.1 j) * limitPsi ℓ j y := by
                rw [hSae]; exact Finset.sum_congr rfl fun j hj => hTae j hj
              rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply]
              dsimp only [iterW_L2, gN]
              rw [hIae, hS, sq]
            simp_rw [heq_int]
            rw [show (0 : ℝ) = ∫ _y, (0 : ℝ) ∂μ by simp]
            refine tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ)) ?_
              (integrable_const 4) ?_ ?_
            · intro N
              have hSc : Continuous (fun y =>
                  ∑ j ∈ Finset.range N, ((ℓ j) ^ (m + 1) * x.1 j) * limitPsi ℓ j y) :=
                continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_limitPsi ℓ j)
              exact ((hSc.aestronglyMeasurable.sub
                ((iterW_measurable hWm (m + 1)).comp
                  (measurable_const.prodMk measurable_id)).aestronglyMeasurable).pow 2)
            · intro N
              have hae_not : ∀ᵐ y ∂μ, y ∉ N₀ := by rw [ae_iff]; simpa using hN₀
              filter_upwards [hae_not] with y hy
              have hy0 : ∀ j, ℓ j = 0 → y.1 j = 0 := by
                simp only [N₀, Set.mem_ofPred_eq, not_not] at hy; exact hy.2
              have hS_eq : ∑ j ∈ Finset.range N, ((ℓ j) ^ (m + 1) * x.1 j) * limitPsi ℓ j y =
                  ∑ j ∈ Finset.range N, (ℓ j) ^ m * x.1 j * y.1 j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                by_cases hj0 : ℓ j = 0
                · simp [limitPsi, hj0, hy0 j hj0]
                · simp only [limitPsi, hj0, ↓reduceIte, pow_succ]; field_simp
              have hS_bd : |∑ j ∈ Finset.range N, (ℓ j) ^ m * x.1 j * y.1 j| ≤ 1 := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans
                  (specSpace_sum_abs_mul_le_one x y _))
                rw [mul_assoc, abs_mul, abs_pow]
                have h1 : |ℓ j| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) (hℓ_abs j)
                nlinarith [abs_nonneg (x.1 j * y.1 j)]
              have hI_bd : |iterW μ W (m + 1) x y| ≤ 1 := by
                rw [abs_of_nonneg (iterW_nonneg hW0 (m + 1) x y)]
                exact iterW_le_one hW0 hW1 (m + 1) x y
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              dsimp only [gN]; rw [hS_eq]
              have hdiff_bd : |(∑ j ∈ Finset.range N, (ℓ j) ^ m * x.1 j * y.1 j) -
                  iterW μ W (m + 1) x y| ≤ 2 := (abs_sub _ _).trans (by linarith)
              nlinarith [sq_abs ((∑ j ∈ Finset.range N, (ℓ j) ^ m * x.1 j * y.1 j) -
                iterW μ W (m + 1) x y), abs_nonneg ((∑ j ∈ Finset.range N, (ℓ j) ^ m * x.1 j * y.1 j) -
                iterW μ W (m + 1) x y)]
            · have hae_not : ∀ᵐ y ∂μ, y ∉ N₀ := by rw [ae_iff]; simpa using hN₀
              filter_upwards [hae_not] with y hy
              have hy0 : ∀ j, ℓ j = 0 → y.1 j = 0 := by
                simp only [N₀, Set.mem_ofPred_eq, not_not] at hy; exact hy.2
              have hsumm : Summable (fun j => (ℓ j) ^ m * x.1 j * y.1 j) :=
                Summable.of_norm_bounded (g := fun j => |x.1 j * y.1 j|)
                  (specSpace_summable_abs_mul x y) fun j => by
                  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_pow]
                  have h1 : |ℓ j| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) (hℓ_abs j)
                  nlinarith [abs_nonneg (x.1 j * y.1 j)]
              have ht := hsumm.hasSum.tendsto_sum_nat
              rw [← hpt y hy] at ht
              have hsub := ht.sub (tendsto_const_nhds (x := iterW μ W (m + 1) x y))
              rw [sub_self] at hsub
              have hsq := hsub.pow 2
              rw [zero_pow (by norm_num : 2 ≠ 0)] at hsq
              refine hsq.congr fun N => ?_
              dsimp only [gN]; congr 2
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj0 : ℓ j = 0
              · simp [limitPsi, hj0, hy0 j hj0]
              · simp only [limitPsi, hj0, ↓reduceIte, pow_succ]; field_simp
          have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
          rw [Real.sqrt_zero] at hsqrt
          exact hsqrt.congr fun N => Real.sqrt_sq (norm_nonneg _)
        exact tendsto_nhds_unique hlim_iter (hspecIter_lim (m + 1) x)
  refine ⟨N₀, hN₀, fun m x hx y hy => ?_⟩
  have hy' := hy; simp only [N₀, Set.mem_ofPred_eq, not_not] at hy'
  have hiter_eq : iterW μ W (m + 1) x y =
      @inner ℝ (Lp ℝ 2 μ) _ (iterW_L2 m x) (iterW_L2 0 y) := by
    rw [L2.inner_def]
    change ∫ t, iterW μ W m x t * W (t, y) ∂μ = _
    refine integral_congr_ae ?_
    filter_upwards [(hiter_mem m x).coeFn_toLp, (hiter_mem 0 y).coeFn_toLp] with t ht1 ht2
    dsimp only [iterW_L2]
    rw [RCLike.inner_apply, conj_trivial, ht1, ht2]
    dsimp only [iterW]
    rw [hWsymm t y, mul_comm]
  rw [hiter_eq, hind m x hx, hy'.1, hinner_spec m x y hy'.2]

/-- Convergence of `edgeAvg (G k)` on a product test `a(x) * b(y)` along `𝒰`. -/
lemma tendsto_edgeAvg_prod {𝒰 : Ultrafilter ℕ}
    {n : ℕ → ℕ} (hn_pos : ∀ k, 0 < n k) (G : ∀ k, SimpleGraph (Fin (n k)))
    {ℓ : ℕ → ℝ} (hℓ_lim : ∀ j, Tendsto (fun k => specLam (G k) j) (𝒰 : Filter ℕ) (𝓝 (ℓ j)))
    (hℓ_anti : Antitone (fun j => |ℓ j|))
    (hℓ_inv_sqrt : ∀ j, |ℓ j| ≤ 1 / Real.sqrt ((j : ℝ) + 1))
    {μ : ProbabilityMeasure SpecSpace}
    (hμ_lim : Tendsto (fun k => vertexProb (hn_pos k) (G k)) (𝒰 : Filter ℕ) (𝓝 μ))
    (hmom : ∀ i j : ℕ, ∫ x, x.1 i * x.1 j ∂(μ : Measure SpecSpace) = if i = j then (ℓ i) ^ 2 else 0)
    {W_L2 : Lp ℝ 2 ((μ : Measure SpecSpace).prod (μ : Measure SpecSpace))}
    (hW_L2_lim : Tendsto (fun N => ∑ j ∈ Finset.range N, limitKernelTermL2 (μ : Measure SpecSpace) ℓ j)
      atTop (𝓝 W_L2))
    (a b : C(SpecSpace, ℝ)) :
    Tendsto (fun k => edgeAvg (G k) (fun p => a p.1 * b p.2)) (𝒰 : Filter ℕ)
      (𝓝 (∫ p, a p.1 * b p.2 * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂
        ((μ : Measure SpecSpace).prod (μ : Measure SpecSpace)))) := by
  let μM : Measure SpecSpace := (μ : Measure SpecSpace)
  let Ψ := limitPsiL2 μM ℓ
  have hΨ_inner := limitPsiL2_inner μM ℓ hmom
  let Ma : ℝ := ‖BoundedContinuousFunction.mkOfCompact a‖
  let Mb : ℝ := ‖BoundedContinuousFunction.mkOfCompact b‖
  have hMa : 0 ≤ Ma := norm_nonneg _
  have hMb : 0 ≤ Mb := norm_nonneg _
  have ha_bd : ∀ x, |a x| ≤ Ma := fun x => by
    simpa [Real.norm_eq_abs, Ma] using (BoundedContinuousFunction.mkOfCompact a).norm_coe_le_norm x
  have hb_bd : ∀ x, |b x| ≤ Mb := fun x => by
    simpa [Real.norm_eq_abs, Mb] using (BoundedContinuousFunction.mkOfCompact b).norm_coe_le_norm x
  have ha_mem : MemLp (fun x => a x) 2 μM :=
    MemLp.of_bound a.continuous.aestronglyMeasurable Ma
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using ha_bd x)
  have hb_mem : MemLp (fun x => b x) 2 μM :=
    MemLp.of_bound b.continuous.aestronglyMeasurable Mb
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb_bd x)
  let aL2 : Lp ℝ 2 μM := ha_mem.toLp a
  let bL2 : Lp ℝ 2 μM := hb_mem.toLp b
  have haL2_norm : ‖aL2‖ ≤ Ma := by
    have hsq : ‖aL2‖ ^ 2 ≤ Ma ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : ∀ᵐ x ∂μM, @inner ℝ ℝ _ ((aL2 : SpecSpace → ℝ) x) ((aL2 : SpecSpace → ℝ) x) =
          (a x) ^ 2 := by
        filter_upwards [ha_mem.coeFn_toLp] with x hx
        simp only [aL2, hx, RCLike.inner_apply, conj_trivial, sq]
      rw [integral_congr_ae hcongr]
      calc
        ∫ x, (a x) ^ 2 ∂μM ≤ ∫ _x, Ma ^ 2 ∂μM := by
          refine integral_mono
            ((a.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) fun x => ?_
          have := ha_bd x; nlinarith [sq_abs (a x), abs_nonneg (a x)]
        _ = Ma ^ 2 := by simp
    nlinarith [norm_nonneg aL2]
  have hbL2_norm : ‖bL2‖ ≤ Mb := by
    have hsq : ‖bL2‖ ^ 2 ≤ Mb ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : ∀ᵐ x ∂μM, @inner ℝ ℝ _ ((bL2 : SpecSpace → ℝ) x) ((bL2 : SpecSpace → ℝ) x) =
          (b x) ^ 2 := by
        filter_upwards [hb_mem.coeFn_toLp] with x hx
        simp only [bL2, hx, RCLike.inner_apply, conj_trivial, sq]
      rw [integral_congr_ae hcongr]
      calc
        ∫ x, (b x) ^ 2 ∂μM ≤ ∫ _x, Mb ^ 2 ∂μM := by
          refine integral_mono
            ((b.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) fun x => ?_
          have := hb_bd x; nlinarith [sq_abs (b x), abs_nonneg (b x)]
        _ = Mb ^ 2 := by simp
    nlinarith [norm_nonneg bL2]
  have hab_mem : MemLp (fun p : SpecSpace × SpecSpace => a p.1 * b p.2) 2 (μM.prod μM) :=
    MemLp.of_bound (f := fun p : SpecSpace × SpecSpace => a p.1 * b p.2)
      ((a.continuous.comp continuous_fst).mul
        (b.continuous.comp continuous_snd)).aestronglyMeasurable (Ma * Mb)
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (ha_bd p.1) (hb_bd p.2) (abs_nonneg _) hMa)
  let abL2 : Lp ℝ 2 (μM.prod μM) := hab_mem.toLp (fun p => a p.1 * b p.2)
  have hinner_ab_W :
      @inner ℝ (Lp ℝ 2 (μM.prod μM)) _ abL2 W_L2 =
      ∫ p, a p.1 * b p.2 * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hab_mem.coeFn_toLp] with p hp
    simp only [abL2, hp, RCLike.inner_apply, conj_trivial, mul_comm]
  have hinner_ab_term : ∀ j,
      @inner ℝ (Lp ℝ 2 (μM.prod μM)) _ abL2 (limitKernelTermL2 μM ℓ j) =
      ℓ j * (@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)) * (@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j)) := by
    intro j
    rw [L2.inner_def]
    have hcongr : ∀ᵐ p ∂(μM.prod μM),
        @inner ℝ ℝ _ ((abL2 : SpecSpace × SpecSpace → ℝ) p)
          ((limitKernelTermL2 μM ℓ j : SpecSpace × SpecSpace → ℝ) p) =
        ℓ j * ((a p.1 * limitPsi ℓ j p.1) * (b p.2 * limitPsi ℓ j p.2)) := by
      filter_upwards [hab_mem.coeFn_toLp, (memLp_limitKernelTerm μM ℓ j).coeFn_toLp] with p h1 h2
      simp only [abL2, limitKernelTermL2, h1, h2, RCLike.inner_apply, conj_trivial]
      unfold limitKernelTerm; ring
    rw [integral_congr_ae hcongr, integral_const_mul,
      integral_prod_mul (f := fun x => a x * limitPsi ℓ j x) (g := fun y => b y * limitPsi ℓ j y)]
    have ha_eq : ∫ x, a x * limitPsi ℓ j x ∂μM = @inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ha_mem.coeFn_toLp, (memLp_limitPsi μM ℓ j).coeFn_toLp] with x h1 h2
      simp only [aL2, Ψ, limitPsiL2, h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hb_eq : ∫ y, b y * limitPsi ℓ j y ∂μM = @inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hb_mem.coeFn_toLp, (memLp_limitPsi μM ℓ j).coeFn_toLp] with y h1 h2
      simp only [bL2, Ψ, limitPsiL2, h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [ha_eq, hb_eq, mul_assoc]
  have hlim_trunc : ∀ J : ℕ,
      |∫ p, a p.1 * b p.2 * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM) -
        ∑ j ∈ Finset.range J, ℓ j * (@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)) *
          (@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j))| ≤ Ma * Mb / Real.sqrt ((J : ℝ) + 1) := by
    intro J
    rw [← hinner_ab_W]
    have h1 : Tendsto (fun N => ∑ j ∈ Finset.range N,
        ℓ j * (@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)) * (@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j)))
        atTop (𝓝 (@inner ℝ (Lp ℝ 2 (μM.prod μM)) _ abL2 W_L2)) :=
      (tendsto_const_nhds.inner hW_L2_lim).congr fun N => by
        rw [inner_sum]; exact Finset.sum_congr rfl fun j _ => hinner_ab_term j
    refine le_of_tendsto ((h1.sub tendsto_const_nhds).abs) (eventually_atTop.mpr ⟨J, fun N hNJ => ?_⟩)
    have hdiff : (∑ j ∈ Finset.range N, ℓ j * (@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)) *
          (@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j))) -
        (∑ j ∈ Finset.range J, ℓ j * (@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)) *
          (@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j))) =
        ∑ j ∈ (Finset.range N \ Finset.range J), ℓ j * (@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)) *
          (@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j)) := by
      have hsplit := (Finset.sum_union Finset.disjoint_sdiff (f := fun j =>
        ℓ j * (@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)) * (@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j)))
        (s₁ := Finset.range J) (s₂ := Finset.range N \ Finset.range J)).symm
      rw [Finset.union_sdiff_of_subset (Finset.range_mono hNJ)] at hsplit; linarith
    rw [hdiff]
    have hnorm_choice : ∀ j, ‖Ψ j‖ ^ 2 = 0 ∨ ‖Ψ j‖ ^ 2 = 1 := fun j => by
      rw [← real_inner_self_eq_norm_sq, hΨ_inner]; simp only [↓reduceIte]
      by_cases h0 : ℓ j = 0 <;> simp [h0]
    have hbesA : ∑ j ∈ Finset.range N, (@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)) ^ 2 ≤ Ma ^ 2 :=
      (bessel_finset_of_orthonormal Ψ (fun i j hij => by dsimp only [Ψ]; rw [hΨ_inner]; simp only [hij, ↓reduceIte])
        hnorm_choice aL2 (Finset.range N)).trans (by nlinarith [norm_nonneg aL2])
    have hbesB : ∑ j ∈ Finset.range N, (@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j)) ^ 2 ≤ Mb ^ 2 :=
      (bessel_finset_of_orthonormal Ψ (fun i j hij => by dsimp only [Ψ]; rw [hΨ_inner]; simp only [hij, ↓reduceIte])
        hnorm_choice bL2 (Finset.range N)).trans (by nlinarith [norm_nonneg bL2])
    have hcs : ∑ j ∈ Finset.range N,
        |@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)| * |@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j)| ≤ Ma * Mb := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun j => |@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)|)
        (fun j => |@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j)|)
      simp_rw [sq_abs] at hsq
      have hle : (∑ j ∈ Finset.range N, |@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)| *
          |@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j)|) ^ 2 ≤ (Ma * Mb) ^ 2 :=
        hsq.trans ((mul_le_mul hbesA hbesB (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (sq_nonneg Ma)).trans (by ring_nf; exact le_rfl))
      nlinarith [Finset.sum_nonneg (s := Finset.range N)
        (f := fun j => |@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)| *
          |@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j)|)
        (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)), mul_nonneg hMa hMb]
    calc
      |∑ j ∈ (Finset.range N \ Finset.range J), ℓ j * (@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)) *
          (@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j))|
          ≤ ∑ j ∈ (Finset.range N \ Finset.range J),
              |ℓ j * (@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)) * (@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ (Finset.range N \ Finset.range J), (1 / Real.sqrt ((J : ℝ) + 1)) *
            (|@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)| * |@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j)|) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul, abs_mul, mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            have hJle : J ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hj).2)
            exact (hℓ_anti hJle).trans (hℓ_inv_sqrt J)
      _ = (1 / Real.sqrt ((J : ℝ) + 1)) * ∑ j ∈ (Finset.range N \ Finset.range J),
            |@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)| * |@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j)| :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / Real.sqrt ((J : ℝ) + 1)) * ∑ j ∈ Finset.range N,
            |@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)| * |@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j)| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) (by positivity)
      _ ≤ (1 / Real.sqrt ((J : ℝ) + 1)) * (Ma * Mb) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = Ma * Mb / Real.sqrt ((J : ℝ) + 1) := by ring
  have hmode_lim : ∀ j : ℕ,
      Tendsto (fun k => specLam (G k) j *
        (((1 : ℝ) / (n k : ℝ)) * ∑ u : Fin (n k), a (specCoord (G k) u) * specPhi (G k) j u) *
        (((1 : ℝ) / (n k : ℝ)) * ∑ v : Fin (n k), b (specCoord (G k) v) * specPhi (G k) j v))
        (𝒰 : Filter ℕ)
        (𝓝 (ℓ j * (@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)) * (@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j)))) := by
    intro j
    by_cases hj0 : ℓ j = 0
    · simp only [hj0, zero_mul]
      refine squeeze_zero_norm (a := fun k => |specLam (G k) j| * (Ma * Mb)) (fun k => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact mul_le_mul (specPhi_coeff_abs_le (hn_pos k) (G k) a hMa ha_bd j)
          (specPhi_coeff_abs_le (hn_pos k) (G k) b hMb hb_bd j) (abs_nonneg _) hMa
      · have h0 := ((hℓ_lim j).abs).mul (tendsto_const_nhds (x := Ma * Mb))
        simpa [hj0] using h0
    · let fa : SpecSpace →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact (a * specCoordMap j)
      let fb : SpecSpace →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact (b * specCoordMap j)
      have hta := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_lim fa
      have htb := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_lim fb
      have hprod := (((hℓ_lim j).inv₀ hj0).mul hta).mul htb
      have hev : ∀ᶠ k in (𝒰 : Filter ℕ),
          (specLam (G k) j)⁻¹ * (∫ x, fa x ∂(vertexProb (hn_pos k) (G k) : Measure SpecSpace)) *
            (∫ y, fb y ∂(vertexProb (hn_pos k) (G k) : Measure SpecSpace)) =
          specLam (G k) j *
            (((1 : ℝ) / (n k : ℝ)) * ∑ u : Fin (n k), a (specCoord (G k) u) * specPhi (G k) j u) *
            (((1 : ℝ) / (n k : ℝ)) * ∑ v : Fin (n k), b (specCoord (G k) v) * specPhi (G k) j v) := by
        filter_upwards [(hℓ_lim j).eventually_ne hj0] with k hne
        rw [integral_vertexProb, integral_vertexProb]
        have hfa : ∑ u : Fin (n k), fa (specCoord (G k) u) =
            specLam (G k) j * ∑ u : Fin (n k), a (specCoord (G k) u) * specPhi (G k) j u := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
          simp only [fa, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.mul_apply,
            specCoordMap, ContinuousMap.coe_mk, specCoord]; ring
        have hfb : ∑ v : Fin (n k), fb (specCoord (G k) v) =
            specLam (G k) j * ∑ v : Fin (n k), b (specCoord (G k) v) * specPhi (G k) j v := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          simp only [fb, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.mul_apply,
            specCoordMap, ContinuousMap.coe_mk, specCoord]; ring
        rw [hfa, hfb]; field_simp [hne]
      have hlim_eq : (ℓ j)⁻¹ * (∫ x, fa x ∂μM) * (∫ y, fb y ∂μM) =
          ℓ j * (@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)) * (@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j)) := by
        have ha_eq : @inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j) = (ℓ j)⁻¹ * ∫ x, fa x ∂μM := by
          rw [L2.inner_def, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [ha_mem.coeFn_toLp, (memLp_limitPsi μM ℓ j).coeFn_toLp] with x h1 h2
          simp only [aL2, Ψ, limitPsiL2, h1, h2, limitPsi, hj0, ↓reduceIte, RCLike.inner_apply,
            conj_trivial, fa, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.mul_apply,
            specCoordMap, ContinuousMap.coe_mk]
          field_simp [hj0]
        have hb_eq : @inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j) = (ℓ j)⁻¹ * ∫ y, fb y ∂μM := by
          rw [L2.inner_def, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [hb_mem.coeFn_toLp, (memLp_limitPsi μM ℓ j).coeFn_toLp] with y h1 h2
          simp only [bL2, Ψ, limitPsiL2, h1, h2, limitPsi, hj0, ↓reduceIte, RCLike.inner_apply,
            conj_trivial, fb, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.mul_apply,
            specCoordMap, ContinuousMap.coe_mk]
          field_simp [hj0]
        rw [ha_eq, hb_eq]; field_simp [hj0]
      rw [← hlim_eq]; exact hprod.congr' hev
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let J : ℕ := Nat.ceil ((4 * Ma * Mb / δ + 1) ^ 2)
  have htail : Ma * Mb / Real.sqrt ((J : ℝ) + 1) < δ / 4 := by
    have hJge : (4 * Ma * Mb / δ + 1) ^ 2 ≤ (J : ℝ) := Nat.le_ceil _
    have hpos_rhs : (0 : ℝ) < 4 * Ma * Mb / δ + 1 := by positivity
    have hsqrt_gt : 4 * Ma * Mb / δ < Real.sqrt ((J : ℝ) + 1) := by
      have h1 : 4 * Ma * Mb / δ + 1 < Real.sqrt ((J : ℝ) + 1) := by
        rw [← Real.sqrt_sq hpos_rhs.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      linarith
    have hsqrt_pos : 0 < Real.sqrt ((J : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [div_lt_iff₀ hsqrt_pos]
    have h1 := mul_lt_mul_of_pos_left hsqrt_gt (by positivity : (0 : ℝ) < δ / 4)
    have h2 : (δ / 4) * (4 * Ma * Mb / δ) = Ma * Mb := by field_simp
    linarith
  have hsum_lim := tendsto_finsetSum (Finset.range J) fun j _ => hmode_lim j
  filter_upwards [Metric.tendsto_nhds.mp hsum_lim (δ / 4) (by positivity)] with k hk
  rw [Real.dist_eq] at hk ⊢
  have h1 := edgeAvg_prod_trunc_bound (hn_pos k) (G k) a b hMa hMb ha_bd hb_bd J
  have h2 := hlim_trunc J
  have htri1 := abs_sub_le (edgeAvg (G k) (fun p => a p.1 * b p.2))
    (∑ j ∈ Finset.range J, specLam (G k) j *
      (((1 : ℝ) / (n k : ℝ)) * ∑ u : Fin (n k), a (specCoord (G k) u) * specPhi (G k) j u) *
      (((1 : ℝ) / (n k : ℝ)) * ∑ v : Fin (n k), b (specCoord (G k) v) * specPhi (G k) j v))
    (∫ p, a p.1 * b p.2 * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM))
  have htri2 := abs_sub_le
    (∑ j ∈ Finset.range J, specLam (G k) j *
      (((1 : ℝ) / (n k : ℝ)) * ∑ u : Fin (n k), a (specCoord (G k) u) * specPhi (G k) j u) *
      (((1 : ℝ) / (n k : ℝ)) * ∑ v : Fin (n k), b (specCoord (G k) v) * specPhi (G k) j v))
    (∑ j ∈ Finset.range J, ℓ j * (@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)) *
      (@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j)))
    (∫ p, a p.1 * b p.2 * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM))
  rw [abs_sub_comm
    (∑ j ∈ Finset.range J, ℓ j * (@inner ℝ (Lp ℝ 2 μM) _ aL2 (Ψ j)) *
      (@inner ℝ (Lp ℝ 2 μM) _ bL2 (Ψ j)))] at htri2
  linarith

/-- Lift `edgeAvg (G k) → ∫ · W_L2` from product tests to all `f : C(S × S, ℝ)` via Stone–Weierstrass. -/
lemma tendsto_edgeAvg_continuous {𝒰 : Ultrafilter ℕ}
    {n : ℕ → ℕ} (hn_pos : ∀ k, 0 < n k) (G : ∀ k, SimpleGraph (Fin (n k)))
    {μM : Measure SpecSpace} [IsProbabilityMeasure μM]
    {W_L2 : Lp ℝ 2 (μM.prod μM)}
    (hW_L1 : ∫ p, |(W_L2 : SpecSpace × SpecSpace → ℝ) p| ∂(μM.prod μM) ≤ 1)
    (hprod : ∀ a b : C(SpecSpace, ℝ),
      Tendsto (fun k => edgeAvg (G k) (fun p => a p.1 * b p.2)) (𝒰 : Filter ℕ)
        (𝓝 (∫ p, a p.1 * b p.2 * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM))))
    (f : C(SpecSpace × SpecSpace, ℝ)) :
    Tendsto (fun k => edgeAvg (G k) f) (𝒰 : Filter ℕ)
      (𝓝 (∫ p, f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM))) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨m, a, b, happrox⟩ := exists_prod_sum_near_continuous f (by positivity : 0 < δ / 4)
  let g : SpecSpace × SpecSpace → ℝ := fun p => ∑ i : Fin m, a i p.1 * b i p.2
  have hg_lim : Tendsto (fun k => edgeAvg (G k) g) (𝒰 : Filter ℕ)
      (𝓝 (∫ p, g p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM))) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun i _ => hprod (a i) (b i)
    have hInt_eq : ∑ i : Fin m,
        ∫ p, a i p.1 * b i p.2 * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM) =
        ∫ p, g p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM) := by
      rw [← integral_finsetSum]
      · congr 1; ext p; dsimp only [g]; rw [Finset.sum_mul]
      · intro i _
        have hci : Continuous (fun p : SpecSpace × SpecSpace => a i p.1 * b i p.2) :=
          ((a i).continuous.comp continuous_fst).mul ((b i).continuous.comp continuous_snd)
        exact ((Lp.memLp W_L2).integrable one_le_two).bdd_mul hci.aestronglyMeasurable
          (c := ‖BoundedContinuousFunction.mkOfCompact ⟨_, hci⟩‖)
          (Eventually.of_forall fun p =>
            (BoundedContinuousFunction.mkOfCompact ⟨_, hci⟩).norm_coe_le_norm p)
    rw [hInt_eq] at hsum
    exact hsum.congr fun k => (edgeAvg_sum Finset.univ (G k) (fun i p => a i p.1 * b i p.2)).symm
  filter_upwards [Metric.tendsto_nhds.mp hg_lim (δ / 4) (by positivity)] with k hk
  rw [Real.dist_eq] at hk ⊢
  have h1 : |edgeAvg (G k) f - edgeAvg (G k) g| ≤ δ / 4 := by
    rw [← edgeAvg_sub]
    exact edgeAvg_abs_le (hn_pos k) (G k) _ (by positivity) fun p => (happrox p).le
  have h2 : |∫ p, f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM) -
      ∫ p, g p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM)| ≤ δ / 4 := by
    have hfW : Integrable (fun p => f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p) (μM.prod μM) :=
      ((Lp.memLp W_L2).integrable one_le_two).bdd_mul f.continuous.aestronglyMeasurable
        (c := ‖BoundedContinuousFunction.mkOfCompact f‖)
        (Eventually.of_forall fun p =>
          (BoundedContinuousFunction.mkOfCompact f).norm_coe_le_norm p)
    have hgcont : Continuous g := continuous_finsetSum _ fun i _ =>
      ((a i).continuous.comp continuous_fst).mul ((b i).continuous.comp continuous_snd)
    have hgW : Integrable (fun p => g p * (W_L2 : SpecSpace × SpecSpace → ℝ) p) (μM.prod μM) :=
      ((Lp.memLp W_L2).integrable one_le_two).bdd_mul hgcont.aestronglyMeasurable
        (c := ‖BoundedContinuousFunction.mkOfCompact ⟨g, hgcont⟩‖)
        (Eventually.of_forall fun p =>
          (BoundedContinuousFunction.mkOfCompact ⟨g, hgcont⟩).norm_coe_le_norm p)
    rw [← integral_sub hfW hgW]
    calc
      |∫ p, (f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p -
          g p * (W_L2 : SpecSpace × SpecSpace → ℝ) p) ∂(μM.prod μM)|
          ≤ ∫ p, |f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p -
              g p * (W_L2 : SpecSpace × SpecSpace → ℝ) p| ∂(μM.prod μM) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ p, (δ / 4) * |(W_L2 : SpecSpace × SpecSpace → ℝ) p| ∂(μM.prod μM) := by
            refine integral_mono (hfW.sub hgW).abs
              (((Lp.memLp W_L2).integrable one_le_two).abs.const_mul (δ / 4)) fun p => ?_
            rw [← sub_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right (happrox p).le (abs_nonneg _)
      _ = (δ / 4) * ∫ p, |(W_L2 : SpecSpace × SpecSpace → ℝ) p| ∂(μM.prod μM) :=
            integral_const_mul _ _
      _ ≤ δ / 4 := by nlinarith [hW_L1]
  have htri1 := abs_sub_le (edgeAvg (G k) f) (edgeAvg (G k) g)
    (∫ p, f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM))
  have htri2 := abs_sub_le (edgeAvg (G k) g)
    (∫ p, g p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM))
    (∫ p, f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM))
  rw [abs_sub_comm (∫ p, g p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM))] at htri2
  linarith

/-- Product convergence `μ_k × μ_k → μ × μ` on `C(S × S, ℝ)` via Stone–Weierstrass. -/
lemma tendsto_vertexProb_prod {𝒰 : Ultrafilter ℕ}
    {μs : ℕ → ProbabilityMeasure SpecSpace} {μ : ProbabilityMeasure SpecSpace}
    (hμ_lim : Tendsto μs (𝒰 : Filter ℕ) (𝓝 μ)) (f : C(SpecSpace × SpecSpace, ℝ)) :
    Tendsto (fun k => ∫ p, f p ∂((μs k : Measure SpecSpace).prod (μs k : Measure SpecSpace)))
      (𝒰 : Filter ℕ)
      (𝓝 (∫ p, f p ∂((μ : Measure SpecSpace).prod (μ : Measure SpecSpace)))) := by
  let μM : Measure SpecSpace := (μ : Measure SpecSpace)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨m, a, b, happrox⟩ := exists_prod_sum_near_continuous f (by positivity : 0 < δ / 4)
  let g : SpecSpace × SpecSpace → ℝ := fun p => ∑ i : Fin m, a i p.1 * b i p.2
  have hg_prod : ∀ i : Fin m,
      Tendsto (fun k => ∫ p, a i p.1 * b i p.2 ∂
          ((μs k : Measure SpecSpace).prod (μs k : Measure SpecSpace)))
        (𝒰 : Filter ℕ) (𝓝 (∫ p, a i p.1 * b i p.2 ∂(μM.prod μM))) := by
    intro i
    simp_rw [integral_prod_mul]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_lim
      (BoundedContinuousFunction.mkOfCompact (a i))).mul
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_lim
        (BoundedContinuousFunction.mkOfCompact (b i)))
  have hg_lim : Tendsto (fun k => ∫ p, g p ∂
      ((μs k : Measure SpecSpace).prod (μs k : Measure SpecSpace)))
      (𝒰 : Filter ℕ) (𝓝 (∫ p, g p ∂(μM.prod μM))) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun i _ => hg_prod i
    have hL : ∀ k, ∑ i : Fin m, ∫ p, a i p.1 * b i p.2 ∂
        ((μs k : Measure SpecSpace).prod (μs k : Measure SpecSpace)) =
        ∫ p, g p ∂((μs k : Measure SpecSpace).prod (μs k : Measure SpecSpace)) := fun k => by
      rw [← integral_finsetSum]
      intro i _
      exact (((a i).continuous.comp continuous_fst).mul
        ((b i).continuous.comp continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hR : ∑ i : Fin m, ∫ p, a i p.1 * b i p.2 ∂(μM.prod μM) = ∫ p, g p ∂(μM.prod μM) := by
      rw [← integral_finsetSum]
      intro i _
      exact (((a i).continuous.comp continuous_fst).mul
        ((b i).continuous.comp continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hR] at hsum; exact hsum.congr hL
  have hgcont : Continuous g := continuous_finsetSum _ fun i _ =>
    ((a i).continuous.comp continuous_fst).mul ((b i).continuous.comp continuous_snd)
  filter_upwards [Metric.tendsto_nhds.mp hg_lim (δ / 4) (by positivity)] with k hk
  rw [Real.dist_eq] at hk ⊢
  have hdiff_bound : ∀ (P : Measure (SpecSpace × SpecSpace)) [IsProbabilityMeasure P],
      |∫ p, f p ∂P - ∫ p, g p ∂P| ≤ δ / 4 := by
    intro P _
    have hfP : Integrable f P :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hgP : Integrable g P :=
      hgcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hfP hgP]
    calc
      |∫ p, (f p - g p) ∂P| ≤ ∫ p, |f p - g p| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _p, δ / 4 ∂P := integral_mono (hfP.sub hgP).abs (integrable_const _) fun p => (happrox p).le
      _ = δ / 4 := by simp
  have h1 := hdiff_bound ((μs k : Measure SpecSpace).prod (μs k : Measure SpecSpace))
  have h2 := hdiff_bound (μM.prod μM)
  have htri1 := abs_sub_le
    (∫ p, f p ∂((μs k : Measure SpecSpace).prod (μs k : Measure SpecSpace)))
    (∫ p, g p ∂((μs k : Measure SpecSpace).prod (μs k : Measure SpecSpace)))
    (∫ p, f p ∂(μM.prod μM))
  have htri2 := abs_sub_le
    (∫ p, g p ∂((μs k : Measure SpecSpace).prod (μs k : Measure SpecSpace)))
    (∫ p, g p ∂(μM.prod μM)) (∫ p, f p ∂(μM.prod μM))
  rw [abs_sub_comm (∫ p, g p ∂(μM.prod μM))] at htri2
  linarith

/-- Extract a symmetric measurable version `W` with everywhere `0 ≤ W ≤ 1` from `W_L2`. -/
lemma exists_symm_bounded_version {𝒰 : Ultrafilter ℕ}
    {n : ℕ → ℕ} (hn_pos : ∀ k, 0 < n k) (G : ∀ k, SimpleGraph (Fin (n k)))
    {μ : ProbabilityMeasure SpecSpace}
    (hμ_lim : Tendsto (fun k => vertexProb (hn_pos k) (G k)) (𝒰 : Filter ℕ) (𝓝 μ))
    {W_L2 : Lp ℝ 2 ((μ : Measure SpecSpace).prod (μ : Measure SpecSpace))}
    (hedge_lim : ∀ f : C(SpecSpace × SpecSpace, ℝ),
      Tendsto (fun k => edgeAvg (G k) f) (𝒰 : Filter ℕ)
        (𝓝 (∫ p, f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂
          ((μ : Measure SpecSpace).prod (μ : Measure SpecSpace))))) :
    ∃ W : SpecSpace × SpecSpace → ℝ,
      Measurable W ∧ (∀ p, 0 ≤ W p) ∧ (∀ p, W p ≤ 1) ∧ (∀ x y, W (x, y) = W (y, x)) ∧
      W =ᵐ[(μ : Measure SpecSpace).prod (μ : Measure SpecSpace)]
        (W_L2 : SpecSpace × SpecSpace → ℝ) := by
  let μM : Measure SpecSpace := (μ : Measure SpecSpace)
  have hW_int : Integrable (W_L2 : SpecSpace × SpecSpace → ℝ) (μM.prod μM) :=
    (Lp.memLp W_L2).integrable one_le_two
  have hW_ae_nn : 0 ≤ᵐ[μM.prod μM] (W_L2 : SpecSpace × SpecSpace → ℝ) :=
    ae_nonneg_of_forall_continuous_mul_integral_nonneg hW_int fun f hf =>
      ge_of_tendsto (hedge_lim f) (Eventually.of_forall fun k => edgeAvg_nonneg (G k) hf)
  have hW_ae_le_one : (W_L2 : SpecSpace × SpecSpace → ℝ) ≤ᵐ[μM.prod μM] (fun _ => (1 : ℝ)) := by
    have hsub : 0 ≤ᵐ[μM.prod μM] (fun p => (1 : ℝ) - (W_L2 : SpecSpace × SpecSpace → ℝ) p) := by
      refine ae_nonneg_of_forall_continuous_mul_integral_nonneg
        ((integrable_const (1 : ℝ)).sub hW_int) fun f hf => ?_
      have hfW : Integrable (fun p => f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p) (μM.prod μM) :=
        hW_int.bdd_mul f.continuous.aestronglyMeasurable
          (c := ‖BoundedContinuousFunction.mkOfCompact f‖)
          (Eventually.of_forall fun p =>
            (BoundedContinuousFunction.mkOfCompact f).norm_coe_le_norm p)
      have hf1 : Integrable (fun p => f p) (μM.prod μM) :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hrew : ∫ p, f p * (1 - (W_L2 : SpecSpace × SpecSpace → ℝ) p) ∂(μM.prod μM) =
          ∫ p, f p ∂(μM.prod μM) - ∫ p, f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM) := by
        rw [← integral_sub hf1 hfW]; congr 1; ext p; ring
      rw [hrew, sub_nonneg]
      exact le_of_tendsto_of_tendsto (hedge_lim f) (tendsto_vertexProb_prod hμ_lim f)
        (Eventually.of_forall fun k =>
          edgeAvg_le_integral_vertexProb_prod (hn_pos k) (G k) hf f.continuous)
    filter_upwards [hsub] with p hp; simp only [Pi.zero_apply] at hp; linarith
  have hW_ae_symm : (fun p : SpecSpace × SpecSpace => (W_L2 : SpecSpace × SpecSpace → ℝ) (p.2, p.1)) =ᵐ[μM.prod μM]
      (W_L2 : SpecSpace × SpecSpace → ℝ) := by
    have hmp : MeasurePreserving MeasurableEquiv.prodComm (μM.prod μM) (μM.prod μM) :=
      Measure.measurePreserving_swap
    have hswap_int : Integrable (fun p : SpecSpace × SpecSpace =>
        (W_L2 : SpecSpace × SpecSpace → ℝ) (p.2, p.1)) (μM.prod μM) :=
      (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hW_int
    have heq_all : ∀ f : C(SpecSpace × SpecSpace, ℝ),
        ∫ p, f p * (W_L2 : SpecSpace × SpecSpace → ℝ) (p.2, p.1) ∂(μM.prod μM) =
        ∫ p, f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM) := by
      intro f
      let fs : C(SpecSpace × SpecSpace, ℝ) := f.comp ⟨Prod.swap, continuous_swap⟩
      have h1 : ∫ p, f p * (W_L2 : SpecSpace × SpecSpace → ℝ) (p.2, p.1) ∂(μM.prod μM) =
          ∫ p, fs p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM) := by
        rw [← hmp.integral_comp' (g := fun p => fs p * (W_L2 : SpecSpace × SpecSpace → ℝ) p)]; rfl
      rw [h1]
      exact tendsto_nhds_unique ((hedge_lim fs).congr fun k => edgeAvg_swap (G k) f) (hedge_lim f)
    have hle1 : (W_L2 : SpecSpace × SpecSpace → ℝ) ≤ᵐ[μM.prod μM]
        (fun p => (W_L2 : SpecSpace × SpecSpace → ℝ) (p.2, p.1)) := by
      have hnn := ae_nonneg_of_forall_continuous_mul_integral_nonneg (hswap_int.sub hW_int) fun f _ => by
        have h1 : Integrable (fun p => f p * (W_L2 : SpecSpace × SpecSpace → ℝ) (p.2, p.1)) (μM.prod μM) :=
          hswap_int.bdd_mul f.continuous.aestronglyMeasurable
            (c := ‖BoundedContinuousFunction.mkOfCompact f‖)
            (Eventually.of_forall fun p =>
              (BoundedContinuousFunction.mkOfCompact f).norm_coe_le_norm p)
        have h2 : Integrable (fun p => f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p) (μM.prod μM) :=
          hW_int.bdd_mul f.continuous.aestronglyMeasurable
            (c := ‖BoundedContinuousFunction.mkOfCompact f‖)
            (Eventually.of_forall fun p =>
              (BoundedContinuousFunction.mkOfCompact f).norm_coe_le_norm p)
        have hrw : ∫ p, f p * (((fun q : SpecSpace × SpecSpace => (W_L2 : SpecSpace × SpecSpace → ℝ) (q.2, q.1)) -
            (W_L2 : SpecSpace × SpecSpace → ℝ)) p) ∂(μM.prod μM) =
            ∫ p, f p * (W_L2 : SpecSpace × SpecSpace → ℝ) (p.2, p.1) ∂(μM.prod μM) -
            ∫ p, f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM) := by
          rw [← integral_sub h1 h2]; congr 1; ext p; simp only [Pi.sub_apply]; ring
        rw [hrw, heq_all f, sub_self]
      filter_upwards [hnn] with p hp; simp only [Pi.zero_apply, Pi.sub_apply] at hp; linarith
    have hle2 : (fun p => (W_L2 : SpecSpace × SpecSpace → ℝ) (p.2, p.1)) ≤ᵐ[μM.prod μM]
        (W_L2 : SpecSpace × SpecSpace → ℝ) := by
      have hnn := ae_nonneg_of_forall_continuous_mul_integral_nonneg (hW_int.sub hswap_int) fun f _ => by
        have h1 : Integrable (fun p => f p * (W_L2 : SpecSpace × SpecSpace → ℝ) (p.2, p.1)) (μM.prod μM) :=
          hswap_int.bdd_mul f.continuous.aestronglyMeasurable
            (c := ‖BoundedContinuousFunction.mkOfCompact f‖)
            (Eventually.of_forall fun p =>
              (BoundedContinuousFunction.mkOfCompact f).norm_coe_le_norm p)
        have h2 : Integrable (fun p => f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p) (μM.prod μM) :=
          hW_int.bdd_mul f.continuous.aestronglyMeasurable
            (c := ‖BoundedContinuousFunction.mkOfCompact f‖)
            (Eventually.of_forall fun p =>
              (BoundedContinuousFunction.mkOfCompact f).norm_coe_le_norm p)
        have hrw : ∫ p, f p * (((W_L2 : SpecSpace × SpecSpace → ℝ) -
            (fun q : SpecSpace × SpecSpace => (W_L2 : SpecSpace × SpecSpace → ℝ) (q.2, q.1))) p) ∂(μM.prod μM) =
            ∫ p, f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM) -
            ∫ p, f p * (W_L2 : SpecSpace × SpecSpace → ℝ) (p.2, p.1) ∂(μM.prod μM) := by
          rw [← integral_sub h2 h1]; congr 1; ext p; simp only [Pi.sub_apply]; ring
        rw [hrw, heq_all f, sub_self]
      filter_upwards [hnn] with p hp; simp only [Pi.zero_apply, Pi.sub_apply] at hp; linarith
    filter_upwards [hle1, hle2] with p h1 h2; exact le_antisymm h2 h1
  let W₁ : SpecSpace × SpecSpace → ℝ := (Lp.aestronglyMeasurable W_L2).mk W_L2
  have hW₁_m : Measurable W₁ := (Lp.aestronglyMeasurable W_L2).stronglyMeasurable_mk.measurable
  have hW₁_ae : (W_L2 : SpecSpace × SpecSpace → ℝ) =ᵐ[μM.prod μM] W₁ :=
    (Lp.aestronglyMeasurable W_L2).ae_eq_mk
  let W : SpecSpace × SpecSpace → ℝ := fun p => max 0 (min 1 ((W₁ p + W₁ (p.2, p.1)) / 2))
  refine ⟨W,
    measurable_const.max (measurable_const.min ((hW₁_m.add (hW₁_m.comp measurable_swap)).div_const 2)),
    fun p => le_max_left _ _,
    fun p => max_le (by norm_num) (min_le_left _ _),
    fun x y => by simp only [W, add_comm], ?_⟩
  have hW₁_swap : (fun p : SpecSpace × SpecSpace => W₁ (p.2, p.1)) =ᵐ[μM.prod μM]
      (fun p => (W_L2 : SpecSpace × SpecSpace → ℝ) (p.2, p.1)) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hW₁_ae.symm
  filter_upwards [hW₁_ae, hW₁_swap, hW_ae_symm, hW_ae_nn, hW_ae_le_one] with p h1 h2 hsym hnn hle
  simp only [Pi.zero_apply] at hnn
  dsimp only [W]; rw [← h1, h2, hsym]
  have havg : ((W_L2 : SpecSpace × SpecSpace → ℝ) p + (W_L2 : SpecSpace × SpecSpace → ℝ) p) / 2 =
      (W_L2 : SpecSpace × SpecSpace → ℝ) p := by ring
  rw [havg, min_eq_right hle, max_eq_right hnn]

/-- Uniform convergence and continuity of the limiting walk-count kernel `L_r(x, y)` (`r ≥ 3`). -/
lemma tendsto_Lr_uniform {𝒰 : Ultrafilter ℕ} {r : ℕ} (hr : 3 ≤ r)
    {n : ℕ → ℕ} (hn_lim : Tendsto n (𝒰 : Filter ℕ) atTop) (G : ∀ k, SimpleGraph (Fin (n k)))
    {ℓ : ℕ → ℝ} (hℓ_lim : ∀ j, Tendsto (fun k => specLam (G k) j) (𝒰 : Filter ℕ) (𝓝 (ℓ j)))
    (hℓ_anti : Antitone (fun j => |ℓ j|))
    (hℓ_inv_sqrt : ∀ j, |ℓ j| ≤ 1 / Real.sqrt ((j : ℝ) + 1))
    (hℓ_abs : ∀ j, |ℓ j| ≤ 1) :
    Continuous (fun p : SpecSpace × SpecSpace => ∑' j : ℕ, (ℓ j) ^ (r - 2) * p.1.1 j * p.2.1 j) ∧
    ∀ δ > 0, ∀ᶠ k in (𝒰 : Filter ℕ), ∀ p : SpecSpace × SpecSpace,
      |(∑ j ∈ Finset.range (n k), (specLam (G k) j) ^ (r - 2) * p.1.1 j * p.2.1 j) -
        (∑' j : ℕ, (ℓ j) ^ (r - 2) * p.1.1 j * p.2.1 j)| < δ := by
  let Lr : SpecSpace × SpecSpace → ℝ := fun p => ∑' j : ℕ, (ℓ j) ^ (r - 2) * p.1.1 j * p.2.1 j
  let LrPart : ℕ → SpecSpace × SpecSpace → ℝ := fun J p =>
    ∑ j ∈ Finset.range J, (ℓ j) ^ (r - 2) * p.1.1 j * p.2.1 j
  have hLr_summ : ∀ p : SpecSpace × SpecSpace,
      Summable (fun j => (ℓ j) ^ (r - 2) * p.1.1 j * p.2.1 j) := fun p =>
    Summable.of_norm_bounded (g := fun j => |p.1.1 j * p.2.1 j|)
      (specSpace_summable_abs_mul p.1 p.2) fun j => by
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_pow]
      have h1 : |ℓ j| ^ (r - 2) ≤ 1 := pow_le_one₀ (abs_nonneg _) (hℓ_abs j)
      nlinarith [abs_nonneg (p.1.1 j * p.2.1 j)]
  have hLr_tail : ∀ J p, |Lr p - LrPart J p| ≤ 1 / Real.sqrt ((J : ℝ) + 1) := by
    intro J p
    refine le_of_tendsto (((hLr_summ p).hasSum.tendsto_sum_nat.sub tendsto_const_nhds).abs)
      (eventually_atTop.mpr ⟨J, fun N hNJ => ?_⟩)
    have hdiff : (∑ j ∈ Finset.range N, (ℓ j) ^ (r - 2) * p.1.1 j * p.2.1 j) - LrPart J p =
        ∑ j ∈ (Finset.range N \ Finset.range J), (ℓ j) ^ (r - 2) * p.1.1 j * p.2.1 j := by
      have hsplit := (Finset.sum_union Finset.disjoint_sdiff (f := fun j =>
        (ℓ j) ^ (r - 2) * p.1.1 j * p.2.1 j)
        (s₁ := Finset.range J) (s₂ := Finset.range N \ Finset.range J)).symm
      rw [Finset.union_sdiff_of_subset (Finset.range_mono hNJ)] at hsplit
      dsimp only [LrPart]; linarith
    rw [hdiff]
    calc
      |∑ j ∈ (Finset.range N \ Finset.range J), (ℓ j) ^ (r - 2) * p.1.1 j * p.2.1 j|
          ≤ ∑ j ∈ (Finset.range N \ Finset.range J), |(ℓ j) ^ (r - 2) * p.1.1 j * p.2.1 j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ (Finset.range N \ Finset.range J),
            (1 / Real.sqrt ((J : ℝ) + 1)) * |p.1.1 j * p.2.1 j| := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [mul_assoc, abs_mul, abs_pow]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have hJle : J ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hj).2)
            exact (pow_le_pow_of_le_one (abs_nonneg _) (hℓ_abs j) (by omega : 1 ≤ r - 2)).trans
              (by rw [pow_one]; exact (hℓ_anti hJle).trans (hℓ_inv_sqrt J))
      _ = (1 / Real.sqrt ((J : ℝ) + 1)) *
            ∑ j ∈ (Finset.range N \ Finset.range J), |p.1.1 j * p.2.1 j| :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / Real.sqrt ((J : ℝ) + 1)) * 1 :=
            mul_le_mul_of_nonneg_left (specSpace_sum_abs_mul_le_one p.1 p.2 _) (by positivity)
      _ = 1 / Real.sqrt ((J : ℝ) + 1) := mul_one _
  constructor
  · have htu : TendstoUniformly LrPart Lr atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro δ hδ
      let J₀ : ℕ := Nat.ceil ((1 / δ + 1) ^ 2)
      refine eventually_atTop.mpr ⟨J₀, fun J hJ p => ?_⟩
      rw [Real.dist_eq]
      have hlt : 1 / Real.sqrt ((J : ℝ) + 1) < δ := by
        have hle1 : (1 / δ + 1) ^ 2 ≤ (J₀ : ℝ) := Nat.le_ceil _
        have hle2 : (J₀ : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hJ
        have hpos1 : (0 : ℝ) < 1 / δ + 1 := by positivity
        have hsq : 1 / δ + 1 < Real.sqrt ((J : ℝ) + 1) := by
          rw [← Real.sqrt_sq hpos1.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have := mul_lt_mul_of_pos_left (show 1 / δ < Real.sqrt ((J : ℝ) + 1) by linarith) hδ
        rwa [mul_one_div_cancel hδ.ne'] at this
      exact (hLr_tail J p).trans_lt hlt
    exact htu.continuous ((Eventually.of_forall fun J =>
      continuous_finsetSum (Finset.range J) fun j _ =>
        (continuous_const.mul ((continuous_apply j).comp continuous_subtype_val |>.comp continuous_fst)).mul
          ((continuous_apply j).comp continuous_subtype_val |>.comp continuous_snd)).frequently)
  · intro δ hδ
    let J : ℕ := Nat.ceil ((3 / δ + 1) ^ 2)
    have htail_lt : 1 / Real.sqrt ((J : ℝ) + 1) < δ / 3 := by
      have hle1 : (3 / δ + 1) ^ 2 ≤ (J : ℝ) := Nat.le_ceil _
      have hpos1 : (0 : ℝ) < 3 / δ + 1 := by positivity
      have hsq : 3 / δ + 1 < Real.sqrt ((J : ℝ) + 1) := by
        rw [← Real.sqrt_sq hpos1.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have := mul_lt_mul_of_pos_left (show 3 / δ < Real.sqrt ((J : ℝ) + 1) by linarith)
        (by positivity : (0 : ℝ) < δ / 3)
      have h1 : (δ / 3) * (3 / δ) = 1 := by field_simp
      linarith
    have hhead_lim : Tendsto (fun k =>
        ∑ j ∈ Finset.range J, |(specLam (G k) j) ^ (r - 2) - (ℓ j) ^ (r - 2)|)
        (𝒰 : Filter ℕ) (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _j ∈ Finset.range J, (0 : ℝ) by simp]
      refine tendsto_finsetSum _ fun j _ => ?_
      have h1 := ((hℓ_lim j).pow (r - 2)).sub (tendsto_const_nhds (x := (ℓ j) ^ (r - 2)))
      rw [sub_self] at h1; simpa using h1.abs
    filter_upwards [hn_lim.eventually (eventually_ge_atTop J),
      Metric.tendsto_nhds.mp hhead_lim (δ / 3) (by positivity)] with k hkJ hkhead p
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hkhead
    have hfin_split : (∑ j ∈ Finset.range (n k), (specLam (G k) j) ^ (r - 2) * p.1.1 j * p.2.1 j) -
        LrPart J p =
        (∑ j ∈ Finset.range J, ((specLam (G k) j) ^ (r - 2) - (ℓ j) ^ (r - 2)) * p.1.1 j * p.2.1 j) +
        (∑ j ∈ (Finset.range (n k) \ Finset.range J),
          (specLam (G k) j) ^ (r - 2) * p.1.1 j * p.2.1 j) := by
      dsimp only [LrPart]
      have hsp := (Finset.sum_union Finset.disjoint_sdiff
        (f := fun j => (specLam (G k) j) ^ (r - 2) * p.1.1 j * p.2.1 j)
        (s₁ := Finset.range J) (s₂ := Finset.range (n k) \ Finset.range J)).symm
      rw [Finset.union_sdiff_of_subset (Finset.range_mono hkJ)] at hsp
      rw [← hsp, add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    have hhead_bd : |∑ j ∈ Finset.range J,
        ((specLam (G k) j) ^ (r - 2) - (ℓ j) ^ (r - 2)) * p.1.1 j * p.2.1 j| < δ / 3 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum fun j _ => ?_).trans_lt hkhead)
      rw [abs_mul, abs_mul]
      have h1 := specSpace_abs_le_one p.1 j
      have h2 := specSpace_abs_le_one p.2 j
      have h12 : |p.1.1 j| * |p.2.1 j| ≤ 1 := by nlinarith [abs_nonneg (p.1.1 j), abs_nonneg (p.2.1 j)]
      nlinarith [abs_nonneg ((specLam (G k) j) ^ (r - 2) - (ℓ j) ^ (r - 2))]
    have htail_fin : |∑ j ∈ (Finset.range (n k) \ Finset.range J),
        (specLam (G k) j) ^ (r - 2) * p.1.1 j * p.2.1 j| ≤ 1 / Real.sqrt ((J : ℝ) + 1) := by
      calc
        |∑ j ∈ (Finset.range (n k) \ Finset.range J), (specLam (G k) j) ^ (r - 2) * p.1.1 j * p.2.1 j|
            ≤ ∑ j ∈ (Finset.range (n k) \ Finset.range J),
                |(specLam (G k) j) ^ (r - 2) * p.1.1 j * p.2.1 j| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ (Finset.range (n k) \ Finset.range J),
              (1 / Real.sqrt ((J : ℝ) + 1)) * |p.1.1 j * p.2.1 j| := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [mul_assoc, abs_mul, abs_pow]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              have hJle : J ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hj).2)
              exact (pow_le_pow_of_le_one (abs_nonneg _) (specLam_abs_le_one (G k) j)
                (by omega : 1 ≤ r - 2)).trans (by
                  rw [pow_one]; exact (specLam_abs_antitone (G k) hJle).trans (specLam_abs_le_inv_sqrt (G k) J))
        _ = (1 / Real.sqrt ((J : ℝ) + 1)) *
              ∑ j ∈ (Finset.range (n k) \ Finset.range J), |p.1.1 j * p.2.1 j| :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / Real.sqrt ((J : ℝ) + 1)) * 1 :=
              mul_le_mul_of_nonneg_left (specSpace_sum_abs_mul_le_one p.1 p.2 _) (by positivity)
        _ = 1 / Real.sqrt ((J : ℝ) + 1) := mul_one _
    have h1 : |(∑ j ∈ Finset.range (n k), (specLam (G k) j) ^ (r - 2) * p.1.1 j * p.2.1 j) -
        LrPart J p| < δ / 3 + δ / 3 := by
      rw [hfin_split]; exact (abs_add_le _ _).trans_lt (by linarith)
    have h2 : |Lr p - LrPart J p| < δ / 3 := (hLr_tail J p).trans_lt htail_lt
    have htri := abs_sub_le
      (∑ j ∈ Finset.range (n k), (specLam (G k) j) ^ (r - 2) * p.1.1 j * p.2.1 j)
      (LrPart J p) (Lr p)
    rw [abs_sub_comm (LrPart J p) (Lr p)] at htri
    linarith

/-- Main spectral limit theorem of `CLEANING.md` §1: any sequence of counterexamples with
`n_k → ∞`, `η_k → 0`, and `> ε n_k²` edge-disjoint `η_k`-scarce `r`-walks (`r ≥ 3`) produces
`SpectralLimitData r ε`. -/
theorem exists_spectral_limit_data {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ → ℕ) (hn_pos : ∀ k, 0 < n k) (hn_top : Tendsto n atTop atTop)
    (η : ℕ → ℝ) (hη_top : Tendsto η atTop (𝓝 0))
    (G : ∀ k, SimpleGraph (Fin (n k)))
    (Wfin : ∀ k, Finset (Fin (r + 1) → Fin (n k)))
    (hwalks : ∀ k, ∀ w ∈ Wfin k, IsWalkOfLen (G k) r w ∧
      (walkCount (G k) r (w 0) (w (Fin.last r)) : ℝ) ≤ η k * (n k : ℝ) ^ (r - 1))
    (hdisj : ∀ k, ∀ w₁ ∈ Wfin k, ∀ w₂ ∈ Wfin k, w₁ ≠ w₂ →
      Disjoint (walkEdgeFinset w₁) (walkEdgeFinset w₂))
    (hcard : ∀ k, ε * (n k : ℝ) ^ 2 < ((Wfin k).card : ℝ)) :
    Nonempty (SpectralLimitData r ε) := by
  have hWne : ∀ k, (Wfin k).Nonempty := fun k => by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hlt := hcard k; rw [hemp] at hlt
    have hnR : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hn_pos k)
    have : (0 : ℝ) < ε * (n k : ℝ) ^ 2 := by positivity
    simp only [Finset.card_empty, Nat.cast_zero] at hlt
    linarith
  -- Step 1: Compactness via ultrafilter `𝒰 ≤ atTop`.
  let X := (ℕ → Set.Icc (-1 : ℝ) 1) × ProbabilityMeasure SpecSpace ×
    ProbabilityMeasure (Fin (r + 1) → SpecSpace)
  let seq : ℕ → X := fun k =>
    (fun j => ⟨specLam (G k) j, abs_le.mp (specLam_abs_le_one (G k) j)⟩,
     vertexProb (hn_pos k) (G k), walkProb (G k) (hWne k))
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  obtain ⟨⟨ℓ_sub, μ, ν⟩, -, hseq_lim⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map seq) (by simp)
  let ℓ : ℕ → ℝ := fun j => (ℓ_sub j).1
  have hℓ_lim : ∀ j, Tendsto (fun k => specLam (G k) j) (𝒰 : Filter ℕ) (𝓝 (ℓ j)) := fun j =>
    (continuous_subtype_val.comp
      ((continuous_apply j : Continuous fun f : ℕ → Set.Icc (-1 : ℝ) 1 => f j).comp
        (continuous_fst : Continuous fun x : X => x.1))).continuousAt.tendsto.comp hseq_lim
  have hμ_lim : Tendsto (fun k => vertexProb (hn_pos k) (G k)) (𝒰 : Filter ℕ) (𝓝 μ) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hseq_lim
  have hν_lim : Tendsto (fun k => walkProb (G k) (hWne k)) (𝒰 : Filter ℕ) (𝓝 ν) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hseq_lim
  have hn_lim : Tendsto n (𝒰 : Filter ℕ) atTop := hn_top.mono_left h𝒰_le
  have hη_lim : Tendsto η (𝒰 : Filter ℕ) (𝓝 0) := hη_top.mono_left h𝒰_le
  have hℓ_sq : ∀ N, ∑ j ∈ Finset.range N, (ℓ j) ^ 2 ≤ 1 := fun N =>
    le_of_tendsto (tendsto_finsetSum _ fun j _ => (hℓ_lim j).pow 2)
      (Eventually.of_forall fun k => specLam_sum_range_sq_le_one (G k) N)
  have hℓ_inv_sqrt : ∀ j, |ℓ j| ≤ 1 / Real.sqrt ((j : ℝ) + 1) := fun j =>
    le_of_tendsto (hℓ_lim j).abs (Eventually.of_forall fun k => specLam_abs_le_inv_sqrt (G k) j)
  have hℓ_abs : ∀ j, |ℓ j| ≤ 1 := fun j =>
    le_of_tendsto (hℓ_lim j).abs (Eventually.of_forall fun k => specLam_abs_le_one (G k) j)
  have hℓ_anti : Antitone (fun j => |ℓ j|) := fun i j hij =>
    le_of_tendsto_of_tendsto (hℓ_lim j).abs (hℓ_lim i).abs
      (Eventually.of_forall fun k => specLam_abs_antitone (G k) hij)
  -- Step 2: Second moments `∫ x_i x_j dμ = δ_{ij} ℓ_i²`.
  let μM : Measure SpecSpace := (μ : Measure SpecSpace)
  let νM : Measure (Fin (r + 1) → SpecSpace) := (ν : Measure (Fin (r + 1) → SpecSpace))
  have hmom : ∀ i j : ℕ, ∫ x, x.1 i * x.1 j ∂μM = if i = j then (ℓ i) ^ 2 else 0 := by
    intro i j
    let f : SpecSpace →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact (specCoordMap i * specCoordMap j)
    have ht1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_lim f
    have hev : ∀ᶠ k in (𝒰 : Filter ℕ),
        ∫ x, f x ∂(vertexProb (hn_pos k) (G k) : Measure SpecSpace) =
        specLam (G k) i * specLam (G k) j * (if i = j then 1 else 0) := by
      filter_upwards [hn_lim.eventually (eventually_gt_atTop (max i j))] with k hk
      have hi : i < n k := lt_of_le_of_lt (le_max_left i j) hk
      have hj : j < n k := lt_of_le_of_lt (le_max_right i j) hk
      rw [integral_vertexProb]
      have hfac : ((1 : ℝ) / (n k : ℝ)) * ∑ v : Fin (n k), f (specCoord (G k) v) =
          specLam (G k) i * specLam (G k) j *
            (((1 : ℝ) / (n k : ℝ)) * ∑ v : Fin (n k), specPhi (G k) i v * specPhi (G k) j v) := by
        have hsum : ∑ v : Fin (n k), f (specCoord (G k) v) =
            specLam (G k) i * specLam (G k) j *
              ∑ v : Fin (n k), specPhi (G k) i v * specPhi (G k) j v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [f, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.mul_apply,
            specCoordMap, ContinuousMap.coe_mk, specCoord]; ring
        rw [hsum]; ring
      rw [hfac, specPhi_orthonormal (hn_pos k) (G k) hi hj]
    have ht2 := ((hℓ_lim i).mul (hℓ_lim j)).mul (tendsto_const_nhds (x := if i = j then (1 : ℝ) else 0))
    have huniq := tendsto_nhds_unique (ht1.congr' hev) ht2
    change ∫ x, x.1 i * x.1 j ∂μM = _
    rw [show (∫ x, x.1 i * x.1 j ∂μM) = ∫ x, f x ∂μM from rfl, huniq]
    by_cases hij : i = j
    · subst hij; simp [sq]
    · simp [hij]
  -- Step 3: Limit kernel `W_L2`, edge-measure convergence, and symmetric version `0 ≤ W ≤ 1`.
  obtain ⟨W_L2, hW_L2_lim, hW_L1⟩ := exists_limitKernel_L2 μM ℓ hℓ_sq hmom
  have hedge_lim : ∀ f : C(SpecSpace × SpecSpace, ℝ),
      Tendsto (fun k => edgeAvg (G k) f) (𝒰 : Filter ℕ)
        (𝓝 (∫ p, f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM))) :=
    tendsto_edgeAvg_continuous hn_pos G hW_L1
      (tendsto_edgeAvg_prod hn_pos G hℓ_lim hℓ_anti hℓ_inv_sqrt hμ_lim hmom hW_L2_lim)
  obtain ⟨W, hWm, hW0, hW1, hWsymm, hW_ae_eq⟩ :=
    exists_symm_bounded_version hn_pos G hμ_lim hedge_lim
  have hW_mem : MemLp W 2 (μM.prod μM) :=
    MemLp.of_bound (μ := μM.prod μM) hWm.aestronglyMeasurable 1
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hW0 p)]; exact hW1 p)
  have hW_lp_eq : hW_mem.toLp W = W_L2 := by
    apply Lp.ext
    filter_upwards [hW_mem.coeFn_toLp, hW_ae_eq] with p h1 h2; exact h1.trans h2
  -- Step 4: Consecutive marginal bounds `consec_le`.
  have hconsec : ∀ i : Fin r,
      νM.map (fun ω => (ω i.castSucc, ω i.succ)) ≤
      ENNReal.ofReal ε⁻¹ • (μM.prod μM).withDensity (fun p => ENNReal.ofReal (W p)) := by
    intro i
    have hmap_meas : Measurable (fun ω : Fin (r + 1) → SpecSpace => (ω i.castSucc, ω i.succ)) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have : IsFiniteMeasure (νM.map (fun ω => (ω i.castSucc, ω i.succ))) :=
      Measure.isFiniteMeasure_map νM _
    have : IsFiniteMeasure ((μM.prod μM).withDensity (fun p => ENNReal.ofReal (W p))) := by
      constructor; rw [withDensity_apply _ MeasurableSet.univ]
      exact (lintegral_mono fun p => ENNReal.ofReal_le_one.mpr (hW1 p)).trans_lt (by simp)
    have : IsFiniteMeasure (ENNReal.ofReal ε⁻¹ •
        (μM.prod μM).withDensity (fun p => ENNReal.ofReal (W p))) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    refine measure_le_of_forall_continuous_integral_le fun f hf => ?_
    rw [integral_map hmap_meas.aemeasurable f.continuous.aestronglyMeasurable]
    have hrhs : ∫ p, f p ∂(ENNReal.ofReal ε⁻¹ •
        (μM.prod μM).withDensity (fun p => ENNReal.ofReal (W p))) =
        ε⁻¹ * ∫ p, f p * W p ∂(μM.prod μM) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hε.le), smul_eq_mul]
      congr 1
      change ∫ x, f x ∂(μM.prod μM).withDensity (ENNReal.ofReal ∘ W) = _
      rw [integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hWm)
        (Eventually.of_forall fun p => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [Function.comp_apply]
      rw [ENNReal.toReal_ofReal (hW0 p), smul_eq_mul, mul_comm]
    have hW_int_eq : ∫ p, f p * W p ∂(μM.prod μM) =
        ∫ p, f p * (W_L2 : SpecSpace × SpecSpace → ℝ) p ∂(μM.prod μM) :=
      integral_congr_ae (by filter_upwards [hW_ae_eq] with p hp; rw [hp])
    rw [hrhs, hW_int_eq]
    let fc : (Fin (r + 1) → SpecSpace) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact
        (f.comp ⟨fun ω => (ω i.castSucc, ω i.succ),
          (continuous_apply _).prodMk (continuous_apply _)⟩)
    exact le_of_tendsto_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_lim fc)
      ((hedge_lim f).const_mul ε⁻¹) (Eventually.of_forall fun k =>
        walkProb_consec_le_edgeAvg (hn_pos k) (G k) (hWne k) hε (hcard k).le
          (fun w hw => (hwalks k w hw).1) (hdisj k) f hf i)
  -- Step 5: Scarcity `L_r(ω 0, ω r) = 0` `ν`-a.e. and path-integral formula outside `N₀`.
  let Lr : SpecSpace × SpecSpace → ℝ := fun p => ∑' j : ℕ, (ℓ j) ^ (r - 2) * p.1.1 j * p.2.1 j
  obtain ⟨hLr_cont, hLr_unif⟩ := tendsto_Lr_uniform hr hn_lim G hℓ_lim hℓ_anti hℓ_inv_sqrt hℓ_abs
  have hLr_int_zero : ∫ ω, |Lr (ω 0, ω (Fin.last r))| ∂νM = 0 := by
    let fLr : (Fin (r + 1) → SpecSpace) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun ω => |Lr (ω 0, ω (Fin.last r))|,
          (hLr_cont.comp ((continuous_apply 0).prodMk (continuous_apply (Fin.last r)))).abs⟩
    have ht1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_lim fLr
    have ht2 : Tendsto (fun k => ∫ ω, fLr ω ∂(walkProb (G k) (hWne k) : Measure _))
        (𝒰 : Filter ℕ) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [hLr_unif (δ / 2) (by positivity),
        Metric.tendsto_nhds.mp hη_lim (δ / 2) (by positivity)] with k hkunif hkη
      rw [Real.dist_eq, sub_zero] at hkη ⊢
      rw [integral_walkProb]
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))]
      have hWpos : (0 : ℝ) < ((Wfin k).card : ℝ) := Nat.cast_pos.mpr (hWne k).card_pos
      have hterm : ∀ w ∈ Wfin k, fLr (fun i => specCoord (G k) (w i)) < δ := by
        intro w hw
        have hn_pos_k : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hn_pos k)
        have hdiv : (walkCount (G k) r (w 0) (w (Fin.last r)) : ℝ) / (n k : ℝ) ^ (r - 1) ≤ η k :=
          (div_le_iff₀ (by positivity)).mpr (hwalks k w hw).2
        have hEq := walkCount_div_eq_spec_sum (hn_pos k) (G k) (by omega : 2 ≤ r) (w 0) (w (Fin.last r))
        have hFin_nn : 0 ≤ ∑ j ∈ Finset.range (n k),
            (specLam (G k) j) ^ (r - 2) * (specCoord (G k) (w 0)).1 j *
              (specCoord (G k) (w (Fin.last r))).1 j := by
          rw [← hEq]; positivity
        have hFin_le : ∑ j ∈ Finset.range (n k),
            (specLam (G k) j) ^ (r - 2) * (specCoord (G k) (w 0)).1 j *
              (specCoord (G k) (w (Fin.last r))).1 j ≤ η k := by
          rw [← hEq]; exact hdiv
        have hdiff := hkunif (specCoord (G k) (w 0), specCoord (G k) (w (Fin.last r)))
        have hη_lt : η k < δ / 2 := (le_abs_self _).trans_lt hkη
        change |Lr (specCoord (G k) (w 0), specCoord (G k) (w (Fin.last r)))| < δ
        have htri := abs_sub_le (Lr (specCoord (G k) (w 0), specCoord (G k) (w (Fin.last r))))
          (∑ j ∈ Finset.range (n k), (specLam (G k) j) ^ (r - 2) *
            (specCoord (G k) (w 0)).1 j * (specCoord (G k) (w (Fin.last r))).1 j) 0
        simp only [sub_zero, abs_of_nonneg hFin_nn] at htri
        rw [abs_sub_comm] at hdiff
        linarith
      calc
        1 / ((Wfin k).card : ℝ) * ∑ w ∈ Wfin k, fLr (fun i => specCoord (G k) (w i))
            < 1 / ((Wfin k).card : ℝ) * ∑ _w ∈ Wfin k, δ :=
              mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty (hWne k) hterm) (by positivity)
        _ = δ := by simp [hWpos.ne']
    exact tendsto_nhds_unique ht1 ht2
  have hLr_ae_zero : ∀ᵐ ω ∂νM, Lr (ω 0, ω (Fin.last r)) = 0 := by
    have hcont : Continuous (fun ω : Fin (r + 1) → SpecSpace => |Lr (ω 0, ω (Fin.last r))|) :=
      (hLr_cont.comp ((continuous_apply 0).prodMk (continuous_apply (Fin.last r)))).abs
    have hAE := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hLr_int_zero
    filter_upwards [hAE] with ω hω; exact abs_eq_zero.mp hω
  obtain ⟨N₀, hN₀, hpath⟩ := iterW_eq_L_r_ae_endpoints μM ℓ hℓ_abs hmom W hWm hW0 hW1 hWsymm
    (hW_lp_eq.symm ▸ hW_L2_lim)
  have hmarg_null : ∀ j : Fin (r + 1), ∀ᵐ ω ∂νM, ω j ∉ N₀ := by
    intro j
    rw [ae_iff]
    let M₀ := toMeasurable μM N₀
    have hM₀_meas : MeasurableSet M₀ := measurableSet_toMeasurable μM N₀
    have hM₀_sub : N₀ ⊆ M₀ := subset_toMeasurable μM N₀
    have hM₀_null : μM M₀ = 0 := by rwa [measure_toMeasurable]
    have hwd_le : (μM.prod μM).withDensity (fun p => ENNReal.ofReal (W p)) ≤ μM.prod μM := by
      rw [Measure.le_iff]; intro s hs; rw [withDensity_apply _ hs]
      exact (lintegral_mono fun p => ENNReal.ofReal_le_one.mpr (hW1 p)).trans (by simp)
    refine le_antisymm ?_ bot_le
    by_cases hj : j.val < r
    · let i : Fin r := ⟨j.val, hj⟩
      have hi_eq : i.castSucc = j := Fin.ext rfl
      have hmap_i : Measurable (fun ω : Fin (r + 1) → SpecSpace => (ω i.castSucc, ω i.succ)) :=
        (measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)
      calc
        νM {ω | ¬ ω j ∉ N₀}
            ≤ νM ((fun ω => (ω i.castSucc, ω i.succ)) ⁻¹' (M₀ ×ˢ Set.univ)) :=
              measure_mono fun ω hω => ⟨hM₀_sub (by simpa [hi_eq] using hω), trivial⟩
        _ = (νM.map (fun ω => (ω i.castSucc, ω i.succ))) (M₀ ×ˢ Set.univ) :=
              (Measure.map_apply hmap_i (hM₀_meas.prod MeasurableSet.univ)).symm
        _ ≤ (ENNReal.ofReal ε⁻¹ • (μM.prod μM)) (M₀ ×ˢ Set.univ) :=
              (hconsec i _).trans (by
                simp only [Measure.smul_apply, smul_eq_mul]
                exact mul_le_mul_of_nonneg_left (hwd_le _) bot_le)
        _ = 0 := by simp [Measure.prod_prod, hM₀_null]
    · let i : Fin r := ⟨r - 1, by omega⟩
      have hi_eq : i.succ = j := Fin.ext (by simp [i]; omega)
      have hmap_i : Measurable (fun ω : Fin (r + 1) → SpecSpace => (ω i.castSucc, ω i.succ)) :=
        (measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)
      calc
        νM {ω | ¬ ω j ∉ N₀}
            ≤ νM ((fun ω => (ω i.castSucc, ω i.succ)) ⁻¹' (Set.univ ×ˢ M₀)) :=
              measure_mono fun ω hω => ⟨trivial, hM₀_sub (by simpa [hi_eq] using hω)⟩
        _ = (νM.map (fun ω => (ω i.castSucc, ω i.succ))) (Set.univ ×ˢ M₀) :=
              (Measure.map_apply hmap_i (MeasurableSet.univ.prod hM₀_meas)).symm
        _ ≤ (ENNReal.ofReal ε⁻¹ • (μM.prod μM)) (Set.univ ×ˢ M₀) :=
              (hconsec i _).trans (by
                simp only [Measure.smul_apply, smul_eq_mul]
                exact mul_le_mul_of_nonneg_left (hwd_le _) bot_le)
        _ = 0 := by simp [Measure.prod_prod, hM₀_null]
  have hiter_zero : ∀ᵐ ω ∂νM, iterW μM W (r - 1) (ω 0) (ω (Fin.last r)) = 0 := by
    filter_upwards [hmarg_null 0, hmarg_null (Fin.last r), hLr_ae_zero] with ω h0 hr_end hLr0
    have hr_sub : r - 1 = (r - 2) + 1 := by omega
    rw [hr_sub, hpath (r - 2) (ω 0) h0 (ω (Fin.last r)) hr_end]
    exact hLr0
  exact ⟨⟨μ, ν, W, hWm, hW0, hW1, hWsymm, hconsec, hiter_zero⟩⟩

end RainbowSevenCycle
