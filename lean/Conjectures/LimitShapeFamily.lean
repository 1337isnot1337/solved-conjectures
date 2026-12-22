import Conjectures.LimitShapeTest
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Compact families of edge laws

`Family j` bounds the mass below `1/j` by `1/2 - 1/j` and the second moment of the minimum of four
independent weights by `j`. Each family is weakly compact, and together the families exhaust the
laws with an atom at zero below one half and a finite second moment of the minimum.
-/

namespace LimitShapes

open MeasureTheory ProbabilityTheory Filter Topology Set AhlbergHoffman AhlbergHoffman.Shape
open scoped NNReal ENNReal

/-- The minimum of the weights of the four edges at the origin. -/
def star : Cost :=
  .min (.min (.edge (true, 0, 0)) (.edge (false, 0, 0)))
    (.min (.edge (true, -1, 0)) (.edge (false, 0, -1)))

theorem eval_star (ω : Config) : star.eval (coord ω) = minEdge ω := rfl

/-- The second moment of the minimum of four independent weights. -/
noncomputable def moment (ν : Measure ℝ≥0) : ℝ≥0∞ := ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂law ν

/-- The laws with mass at most `1/2 - 1/j` below `1/j` and second moment at most `j` for the
minimum of four independent weights. -/
def Family (j : ℕ) : Set (ProbabilityMeasure ℝ≥0) :=
  {ν | (ν : Measure ℝ≥0).real (Iio (1 / j)) ≤ 1 / 2 - 1 / j ∧ moment ν ≤ j}

theorem moment_le_iff (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] {c : ℝ≥0∞} :
    moment ν ≤ c ↔ ∀ A : ℕ,
      ∫⁻ ω, (((min (star.eval (coord ω)) A) ^ 2 : ℝ≥0) : ℝ≥0∞) ∂law ν ≤ c := by
  constructor
  · intro h A
    refine (lintegral_mono fun ω => ?_).trans h
    rw [← ENNReal.coe_pow]
    exact ENNReal.coe_le_coe.2 (pow_le_pow_left₀ (zero_le) (min_le_left _ _) 2)
  · intro h
    have hsup : ∀ ω : Config, (minEdge ω : ℝ≥0∞) ^ 2 =
        ⨆ A : ℕ, (((min (star.eval (coord ω)) A) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
      intro ω
      refine le_antisymm ?_ (iSup_le fun A => ?_)
      · obtain ⟨A, hA⟩ := exists_nat_ge (minEdge ω)
        refine le_iSup_of_le A ?_
        rw [eval_star, min_eq_left hA, ENNReal.coe_pow]
      · rw [← ENNReal.coe_pow]
        exact ENNReal.coe_le_coe.2 (pow_le_pow_left₀ (zero_le) (min_le_left _ _) 2)
    have hm : ∀ A : ℕ, Measurable fun ω : Config =>
        (((min (star.eval (coord ω)) A) ^ 2 : ℝ≥0) : ℝ≥0∞) := fun A =>
      ((measurable_minEdge.min measurable_const).pow_const 2).coe_nnreal_ennreal
    rw [moment, lintegral_congr hsup, lintegral_iSup hm fun A B hAB ω => ENNReal.coe_le_coe.2
      (pow_le_pow_left₀ zero_le (min_le_min le_rfl (Nat.cast_le.2 hAB)) 2)]
    exact iSup_le h

theorem isClosed_family (j : ℕ) : IsClosed (Family j) := by
  have h1 : IsClosed {ν : ProbabilityMeasure ℝ≥0 |
      (ν : Measure ℝ≥0).real (Iio (1 / j)) ≤ 1 / 2 - 1 / j} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro ν hν
    have hν' : (1 / 2 - 1 / j : ℝ) < (ν : Measure ℝ≥0).real (Iio (1 / j)) := not_le.1 hν
    rcases lt_or_ge (1 / 2 - 1 / j : ℝ) 0 with hc | hc
    · exact Eventually.of_forall fun ν' => not_le.2 (hc.trans_le measureReal_nonneg)
    have := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (tendsto_id (x := 𝓝 ν))
      (isOpen_Iio (a := (1 / j : ℝ≥0)))
    have h2 : ENNReal.ofReal (1 / 2 - 1 / j) < (ν : Measure ℝ≥0) (Iio (1 / j)) :=
      (ENNReal.ofReal_lt_iff_lt_toReal hc (measure_ne_top _ _)).2 hν'
    filter_upwards [eventually_lt_of_lt_liminf (h2.trans_le this)] with ν' h3
    exact not_le.2 ((ENNReal.ofReal_lt_iff_lt_toReal hc (measure_ne_top _ _)).1 h3)
  have h2 : IsClosed {ν : ProbabilityMeasure ℝ≥0 | moment ν ≤ j} := by
    have : {ν : ProbabilityMeasure ℝ≥0 | moment ν ≤ j} = ⋂ A : ℕ, {ν : ProbabilityMeasure ℝ≥0 |
        ∫⁻ ω, (((min (star.eval (coord ω)) A) ^ 2 : ℝ≥0) : ℝ≥0∞) ∂law ν ≤ j} := by
      ext ν
      simp only [mem_ofPred_eq, mem_iInter]
      exact moment_le_iff _
    rw [this]
    refine isClosed_iInter fun A => isClosed_le ?_ continuous_const
    exact continuous_lintegral_law star.edges.toFinset
      (Φ := fun w => (min (star.eval w) A) ^ 2)
      (fun w => by rw [star.eval_extend (by simp)])
      (((star.continuous_eval_extend _).min continuous_const).pow 2) (C := (A : ℝ≥0) ^ 2)
      fun _ => pow_le_pow_left₀ zero_le (min_le_right _ _) 2
  exact h1.inter h2

theorem tail_le {ν : ProbabilityMeasure ℝ≥0} {j : ℕ} (hν : ν ∈ Family j) (t : ℝ≥0) :
    (t : ℝ≥0∞) ^ 2 * (ν : Measure ℝ≥0) (Ioi t) ^ 4 ≤ j := by
  rw [← measure_lt_minEdge (isIIDWeights_law _)]
  refine le_trans ?_ ((mul_meas_ge_le_lintegral (μ := law ν)
    (measurable_minEdge.coe_nnreal_ennreal.pow_const 2) ((t : ℝ≥0∞) ^ 2)).trans hν.2)
  gcongr
  intro h
  exact pow_le_pow_left₀ zero_le (ENNReal.coe_le_coe.2 (le_of_lt h)) 2

theorem isCompact_family (j : ℕ) : IsCompact (Family j) := by
  have ht : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) | μ ∈ Family j} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
    rcases eq_or_ne ε ∞ with rfl | hε'
    · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (pow_ne_zero 4 hε.ne') (ENNReal.natCast_ne_top j)
    refine ⟨Iic (n : ℝ≥0), ?_, ?_⟩
    · rw [← Icc_bot]; exact isCompact_Icc
    rintro _ ⟨ν, hν, rfl⟩
    rw [compl_Iic]
    by_contra h
    have h1 := tail_le hν (n : ℝ≥0)
    have h2 : (n : ℝ≥0∞) * ε ^ 4 ≤ (n : ℝ≥0∞) ^ 2 * (ν : Measure ℝ≥0) (Ioi (n : ℝ≥0)) ^ 4 := by
      gcongr
      · exact_mod_cast Nat.le_self_pow two_ne_zero n
      · exact (not_le.1 h).le
    exact absurd (hn.trans_le h2) (not_lt.2 (by simpa using h1))
  have := isCompact_closure_of_isTightMeasureSet ht
  rwa [(isClosed_family j).closure_eq] at this

/-- Members of a family have an atom at zero below one half. -/
theorem atom_lt_half {ν : ProbabilityMeasure ℝ≥0} {j : ℕ} (hj : 3 ≤ j) (hν : ν ∈ Family j) :
    (ν : Measure ℝ≥0) {0} < 1 / 2 := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have h1 : (ν : Measure ℝ≥0).real {0} ≤ 1 / 2 - 1 / j :=
    (measureReal_mono (singleton_subset_iff.2 (by
      simp only [mem_Iio]; positivity))).trans hν.1
  have h2 : (ν : Measure ℝ≥0).real {0} < 1 / 2 := by
    have : (0 : ℝ) < 1 / j := by positivity
    linarith
  rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by simp)]
  simpa [measureReal_def] using h2

/-- The families exhaust the admissible laws. -/
theorem exists_family (ν : ProbabilityMeasure ℝ≥0) (h0 : (ν : Measure ℝ≥0) {0} < 1 / 2)
    (hm : moment ν < ∞) : ∃ j, 3 ≤ j ∧ ν ∈ Family j := by
  have h1 : Tendsto (fun j : ℕ => (ν : Measure ℝ≥0) (Iio (1 / (j + 1 : ℕ)))) atTop
      (𝓝 ((ν : Measure ℝ≥0) {0})) := by
    have hI : (⋂ j : ℕ, Iio (1 / ((j + 1 : ℕ) : ℝ≥0))) = {0} := by
      ext x
      simp only [mem_iInter, mem_Iio, mem_singleton_iff]
      refine ⟨fun h => ?_, by rintro rfl j; positivity⟩
      by_contra hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ≥0) < x from pos_iff_ne_zero.2 hx)
      exact absurd (h n) (not_lt.2 (by push_cast; exact hn.le))
    rw [← hI]
    refine tendsto_measure_iInter_atTop (fun _ => measurableSet_Iio.nullMeasurableSet) ?_
      ⟨0, measure_ne_top _ _⟩
    intro a b hab x hx
    refine lt_of_lt_of_le (mem_Iio.1 hx) ?_
    gcongr
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℝ≥0) {0})).comp h1
  have h3 : ((ν : Measure ℝ≥0) {0}).toReal < 1 / 2 - 0 := by
    rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by simp)] at h0
    simpa using h0
  have h4 : Tendsto (fun j : ℕ => (1 / 2 - 1 / ((j + 1 : ℕ) : ℝ) : ℝ)) atTop (𝓝 (1 / 2 - 0)) :=
    tendsto_const_nhds.sub ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1))
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hm.ne
  obtain ⟨j, hj, hj2, hj3⟩ := ((h2.eventually_lt h4 h3).and
    ((eventually_ge_atTop 2).and (eventually_ge_atTop n))).exists
  refine ⟨j + 1, by omega, hj.le, hn.le.trans ?_⟩
  exact_mod_cast hj3.trans (Nat.le_succ j)

end LimitShapes
