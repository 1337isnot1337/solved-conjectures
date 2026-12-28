import Conjectures.CompactPerfectSetSquare.SmoothFixedPoint
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Self-consistent measures

Let `X` and `Q` be compact metric spaces, `i : Q → X` continuous and `H : Q → X × X` continuous and
onto, let `μ` be a probability measure on `X` and `0 ≤ κ ≤ 1`. We construct a probability measure
`ν'` on `Q` whose image `ν` under `i` satisfies `H_* ν' = (1 - κ) ν ⊗ ν + κ μ ⊗ μ`.

The written proof applies the fixed point theorem of Kakutani, Fan and Glicksberg. Here the
problem is discretized: for finitely many states it is a fixed point problem for a quadratic map of
a simplex, which `exists_fixedPoint_probSimplex` solves, and a limit along an ultrafilter in the
compact space of probability measures on `Q` gives the measure.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace CompactPerfectSetSquare

/-- The weight of the pair `z` under `(1 - κ) p ⊗ p + κ q ⊗ q`. -/
def pairWeight {S : Type*} (κ : ℝ) (q p : S → ℝ) (z : S × S) : ℝ :=
  (1 - κ) * (p z.1 * p z.2) + κ * (q z.1 * q z.2)

lemma pairWeight_nonneg {S : Type*} [Fintype S] {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {q p : S → ℝ}
    (hq : q ∈ probSimplex S) (hp : p ∈ probSimplex S) (z : S × S) : 0 ≤ pairWeight κ q p z :=
  add_nonneg (mul_nonneg (by linarith) (mul_nonneg (hp.1 _) (hp.1 _)))
    (mul_nonneg h0 (mul_nonneg (hq.1 _) (hq.1 _)))

lemma sum_pairWeight_mul {S : Type*} [Fintype S] (κ : ℝ) (q p f g : S → ℝ) :
    ∑ z, pairWeight κ q p z * (f z.1 * g z.2) =
      (1 - κ) * ((∑ a, p a * f a) * ∑ a, p a * g a) + κ * ((∑ a, q a * f a) * ∑ a, q a * g a) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  unfold pairWeight
  ring

lemma sum_pairWeight {S : Type*} [Fintype S] {κ : ℝ} {q p : S → ℝ}
    (hq : q ∈ probSimplex S) (hp : p ∈ probSimplex S) : ∑ z, pairWeight κ q p z = 1 := by
  have := sum_pairWeight_mul κ q p (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [mul_one, hq.2, hp.2] at this
  rw [this]; ring

/-- The discrete form of the self-consistency problem. -/
lemma exists_discrete {S : Type*} [Fintype S] [DecidableEq S] {κ : ℝ} (h0 : 0 ≤ κ)
    (h1 : κ ≤ 1) (τ : S × S → S) {q : S → ℝ} (hq : q ∈ probSimplex S) :
    ∃ p ∈ probSimplex S, ∀ f : S → ℝ,
      ∑ a, p a * f a = ∑ z, pairWeight κ q p z * f (τ z) := by
  have : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hq.2
  have hsum : ∀ (p f : S → ℝ), ∑ a, (∑ z, if τ z = a then pairWeight κ q p z else 0) * f a =
      ∑ z, pairWeight κ q p z * f (τ z) := by
    intro p f
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp [ite_mul]
  obtain ⟨p, hp, hfix⟩ := exists_fixedPoint_probSimplex
    (T := fun p a ↦ ∑ z, if τ z = a then pairWeight κ q p z else 0)
    (contDiff_pi.2 fun a ↦ ContDiff.sum fun z _ ↦ by
      split_ifs
      · unfold pairWeight
        fun_prop
      · exact contDiff_const)
    (fun p hp ↦ ⟨fun a ↦ Finset.sum_nonneg fun z _ ↦ by
        split_ifs
        exacts [pairWeight_nonneg h0 h1 hq hp z, le_rfl], by
        simpa [sum_pairWeight hq hp] using hsum p fun _ ↦ 1⟩)
  refine ⟨p, hp, fun f ↦ ?_⟩
  rw [← hsum p f]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [congrFun hfix a]

variable {X Q : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A compact metric space has measurable maps with finitely many values which move no point
farther than `ε`. -/
lemma exists_simpleFunc_dist_lt [Nonempty X] {ε : ℝ} (hε : 0 < ε) :
    ∃ π : SimpleFunc X X, ∀ x, dist (π x) x < ε := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun k : ℕ ↦ Metric.ball (TopologicalSpace.denseSeq X k) ε) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ by
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x hε
      exact mem_iUnion.2 ⟨k, hk⟩)
  refine ⟨SimpleFunc.nearestPt (TopologicalSpace.denseSeq X) (t.sup id), fun x ↦ ?_⟩
  obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  have h1 := SimpleFunc.edist_nearestPt_le (TopologicalSpace.denseSeq X) x
    (Finset.le_sup (f := id) hk)
  rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h1
  exact h1.trans_lt (by rw [dist_comm]; exact hx)

variable [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]

/-- Approximate self-consistent measures. The functionals `A` and `B` are the integrals with
respect to the discretizations of `ν` and `μ`. -/
lemma exists_approx {i : Q → X} {H : Q → X × X} (hs : Function.Surjective H)
    (μ : Measure X) [IsProbabilityMeasure μ] {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ν' : ProbabilityMeasure Q) (A B : (X → ℝ) → ℝ),
      (∀ f g : X → ℝ, ∫ q, f (H q).1 * g (H q).2 ∂(ν' : Measure Q) =
        (1 - κ) * (A f * A g) + κ * (B f * B g)) ∧
      ∀ (f : X → ℝ) (δ : ℝ), Continuous f → (∀ x y, dist x y < ε → |f x - f y| ≤ δ) →
        |A f - ∫ q, f (i q) ∂(ν' : Measure Q)| ≤ δ ∧ |B f - ∫ x, f x ∂μ| ≤ δ := by
  classical
  have : Nonempty X := μ.nonempty_of_neZero
  obtain ⟨π, hπ⟩ := exists_simpleFunc_dist_lt (X := X) hε
  let S := {x // x ∈ π.range}
  choose σ hσ using hs
  let τ : S × S → S := fun z ↦ ⟨π (i (σ (z.1, z.2))), π.mem_range_self _⟩
  let q : S → ℝ := fun a ↦ μ.real (π ⁻¹' {a.1})
  have hqf : ∀ f : X → ℝ, ∑ a, q a * f a = ∫ x, f (π x) ∂μ := by
    intro f
    let π' : X → S := fun x ↦ ⟨π x, π.mem_range_self x⟩
    have hπ' : Measurable π' := π.measurable.subtype_mk
    have e1 : ∫ x, f (π x) ∂μ = ∫ a, f a.1 ∂(μ.map π') :=
      (integral_map (f := fun a : S ↦ f a.1) hπ'.aemeasurable
        (measurable_of_finite _).aestronglyMeasurable).symm
    rw [e1, integral_fintype .of_finite]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have e2 : π' ⁻¹' {a} = π ⁻¹' {a.1} := by
      ext x
      exact Subtype.ext_iff
    rw [map_measureReal_apply hπ' (measurableSet_singleton a), smul_eq_mul, e2]
  have hq : q ∈ probSimplex S := ⟨fun a ↦ measureReal_nonneg, by simpa using hqf fun _ ↦ 1⟩
  obtain ⟨p, hp, hpf⟩ := exists_discrete h0 h1 τ hq
  have hw := pairWeight_nonneg h0 h1 hq hp
  let m : Measure Q := ∑ z : S × S,
    ENNReal.ofReal (pairWeight κ q p z) • Measure.dirac (σ (z.1, z.2))
  have hm : IsProbabilityMeasure m := ⟨by
    simp only [m, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hw z, sum_pairWeight hq hp, ENNReal.ofReal_one]⟩
  have hmf : ∀ F : Q → ℝ, ∫ x, F x ∂m = ∑ z, pairWeight κ q p z * F (σ (z.1, z.2)) := by
    intro F
    simp only [m]
    rw [integral_finsetSum_measure fun z _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw z), smul_eq_mul]
  refine ⟨⟨m, hm⟩, fun f ↦ ∑ a, p a * f a, fun f ↦ ∑ a, q a * f a, fun f g ↦ ?_,
    fun f δ hf hδ ↦ ⟨?_, ?_⟩⟩
  · rw [ProbabilityMeasure.coe_mk, hmf]
    simp only [hσ]
    exact sum_pairWeight_mul κ q p (fun a ↦ f a) (fun a ↦ g a)
  · beta_reduce
    rw [ProbabilityMeasure.coe_mk, hmf, hpf (fun a ↦ f a), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ z, pairWeight κ q p z * δ := Finset.sum_le_sum fun z _ ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg (hw z)]
          exact mul_le_mul_of_nonneg_left (hδ _ _ (hπ _)) (hw z)
      _ = δ := by rw [← Finset.sum_mul, sum_pairWeight hq hp, one_mul]
  · have i1 : Integrable (fun x ↦ f (π x)) μ :=
      SimpleFunc.integrable_of_isFiniteMeasure (π.map f)
    have i2 : Integrable f μ :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    beta_reduce
    rw [hqf, ← integral_sub i1 i2]
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x ↦ f (π x) - f x) (C := δ)
      (Eventually.of_forall fun x ↦ hδ _ _ (hπ x))
    simpa using this

/-- **Existence of a self-consistent measure** (Lemma 1 of the written proof, without the statement
on atoms). -/
theorem exists_selfConsistent {i : Q → X} {H : Q → X × X} (hi : Continuous i) (hH : Continuous H)
    (hs : Function.Surjective H) (μ : Measure X) [IsProbabilityMeasure μ] {κ : ℝ} (h0 : 0 ≤ κ)
    (h1 : κ ≤ 1) :
    ∃ ν' : Measure Q, IsProbabilityMeasure ν' ∧
      ν'.map H = ENNReal.ofReal (1 - κ) • (ν'.map i).prod (ν'.map i) +
        ENNReal.ofReal κ • μ.prod μ := by
  choose V A B hV hAB using fun k : ℕ ↦
    exists_approx (i := i) hs μ h0 h1 (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  obtain ⟨ν', -, hν⟩ := isCompact_univ.ultrafilter_le_nhds (U.map V) (by simp)
  have hν : Tendsto V U (𝓝 ν') := hν
  have hint : ∀ F : Q → ℝ, Continuous F →
      Tendsto (fun k ↦ ∫ q, F q ∂(V k : Measure Q)) U (𝓝 (∫ q, F q ∂(ν' : Measure Q))) :=
    fun F hF ↦ ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν
      (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩)
  have hlim : ∀ f : X → ℝ, Continuous f →
      Tendsto (fun k ↦ A k f) U (𝓝 (∫ q, f (i q) ∂(ν' : Measure Q))) ∧
      Tendsto (fun k ↦ B k f) U (𝓝 (∫ x, f x ∂μ)) := by
    intro f hf
    have hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in (U : Filter ℕ),
        |A k f - ∫ q, f (i q) ∂(V k : Measure Q)| ≤ δ ∧ |B k f - ∫ x, f x ∂μ| ≤ δ := by
      intro δ hδ
      obtain ⟨r, hr, hr'⟩ := Metric.uniformContinuous_iff.1
        (CompactSpace.uniformContinuous_of_continuous hf) δ hδ
      refine hU ?_
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds hr)] with k hk
      refine hAB k f δ hf fun x y hxy ↦ ?_
      have := hr' (hxy.trans hk)
      rw [Real.dist_eq] at this
      exact this.le
    constructor
    · have h3 : Tendsto (fun k ↦ A k f - ∫ q, f (i q) ∂(V k : Measure Q)) U (𝓝 0) := by
        refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
        filter_upwards [hsmall (δ / 2) (by positivity)] with k hk
        rw [Real.dist_0_eq_abs]
        linarith [hk.1]
      simpa using h3.add (hint _ (hf.comp hi))
    · refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
      filter_upwards [hsmall (δ / 2) (by positivity)] with k hk
      rw [Real.dist_eq]
      linarith [hk.2]
  refine ⟨ν', inferInstance, ?_⟩
  have hf1 := ((ν' : Measure Q).map i |>.prod ((ν' : Measure Q).map i)).smul_finite
    (c := ENNReal.ofReal (1 - κ)) ENNReal.ofReal_ne_top
  have hf2 := (μ.prod μ).smul_finite (c := ENNReal.ofReal κ) ENNReal.ofReal_ne_top
  refine Measure.ext_of_integral_mul_boundedContinuousFunction fun f g ↦ ?_
  have hc : Continuous fun q ↦ f (H q).1 * g (H q).2 := by fun_prop
  have hfg : Continuous fun z : X × X ↦ f z.1 * g z.2 := by fun_prop
  have ii : ∀ (m : Measure (X × X)) [IsFiniteMeasure m], Integrable (fun z ↦ f z.1 * g z.2) m :=
    fun m _ ↦ hfg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_map hH.aemeasurable hfg.aestronglyMeasurable,
    integral_add_measure ((ii _).smul_measure ENNReal.ofReal_ne_top)
      ((ii _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_prod_mul, integral_prod_mul,
    integral_map hi.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hi.aemeasurable g.continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0, smul_eq_mul, smul_eq_mul]
  refine tendsto_nhds_unique (hint _ hc) ?_
  simp_rw [hV]
  obtain ⟨a1, a2⟩ := hlim f f.continuous
  obtain ⟨b1, b2⟩ := hlim g g.continuous
  exact ((a1.mul b1).const_mul _).add ((a2.mul b2).const_mul _)

end CompactPerfectSetSquare
