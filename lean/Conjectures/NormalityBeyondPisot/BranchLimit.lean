import Conjectures.NormalityBeyondPisot.BranchLemma

/-!
# Passage to the limit in the branch lemma
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal BoundedContinuousFunction NNReal

namespace NormalityBeyondPisot

lemma natDepth_add {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (r : ℕ) {k l : ℕ}
    (h : k + ⌈r * Real.logb b a⌉₊ ≤ l) : Sampling.natDepth a b k + r ≤ Sampling.natDepth a b l := by
  have hl : 0 < Real.logb b a := Real.logb_pos hb ha
  refine Nat.le_floor ?_
  have h1 : (Sampling.natDepth a b k : ℝ) ≤ k / Real.logb b a := Nat.floor_le (by positivity)
  have h2 := Nat.le_ceil (r * Real.logb b a)
  have h3 : (k : ℝ) + ⌈r * Real.logb b a⌉₊ ≤ l := by exact_mod_cast h
  push_cast
  calc (Sampling.natDepth a b k : ℝ) + r ≤ k / Real.logb b a + r := by gcongr
    _ = (k + r * Real.logb b a) / Real.logb b a := by field_simp
    _ ≤ l / Real.logb b a := by gcongr; linarith

namespace Sampling

variable {Ω : Type*} {𝓕₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ : Kernel ℝ Ω} {a b : ℝ}
  {f : ℝ → ℝ} {α β : ℝ} {x c h : Ω → ℝ} {lam : ℕ → Ω → Law}

/-- The triple `(t_k, λ_j, z)` at the intercept of the branch `w`. -/
noncomputable def site (a b : ℝ) (f : ℝ → ℝ) (c h x : Ω → ℝ) (lam : ℕ → Ω → Law) (k : ℕ) (w : ℝ)
    (ω : Ω) : ℝ × Law × ℝ :=
  (phase a b c k ω, lam (natDepth a b k) ω, intercept a b f c h x k w ω)

/-- The event that `w` is counted, with at most `M` branches. -/
def few (a b : ℝ) (f : ℝ → ℝ) (c h x : Ω → ℝ) (M k : ℕ) (w : ℝ) : Set Ω :=
  {ω | w ∈ labels a b f c h x k (natDepth a b k) ω ∧
    (labels a b f c h x k (natDepth a b k) ω).ncard ≤ M}

/-- The average over the times `1, …, N` of the point masses at all intercepts. -/
noncomputable def intercepts (a b : ℝ) (f : ℝ → ℝ) (c h x : Ω → ℝ) (lam : ℕ → Ω → Law)
    (W : ℕ → Finset ℝ) (M : ℕ) (ν : Measure Ω) (N : ℕ) : Measure (ℝ × Law × ℝ) :=
  ENNReal.ofReal (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, ∑ w ∈ W (k + 1),
    (ν.restrict (few a b f c h x M (k + 1) w)).map (site a b f c h x lam (k + 1) w)

instance (W : ℕ → Finset ℝ) (M : ℕ) (ν : Measure Ω) [IsFiniteMeasure ν] (N : ℕ) :
    IsFiniteMeasure (intercepts a b f c h x lam W M ν N) := by
  unfold intercepts
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

variable (H : Sampling 𝓕₀ P κ a b f α β x c h lam)
include H

lemma measurable_site (k : ℕ) (w : ℝ) : Measurable (site a b f c h x lam k w) := by
  have hle := past_le (a := a) H.le H.measurable_y
  exact Measurable.prodMk ((H.measurable_phase k 0).mono (hle 0) le_rfl) (Measurable.prodMk
    ((H.law _).measurable.mono (hle _) le_rfl) ((H.measurable_intercept k w).mono (hle _) le_rfl))

lemma measurableSet_few (M k : ℕ) (w : ℝ) : MeasurableSet (few a b f c h x M k w) := by
  refine past_le (a := a) H.le H.measurable_y (natDepth a b k) _
    (MeasurableSet.inter (H.measurableSet_mem_labels k _ w) ?_)
  have := measurableSet_le (H.measurable_ncard k (natDepth a b k)) (measurable_const (a := (M : ℝ)))
  simp only [Nat.cast_le] at this
  exact this

lemma integral_intercepts {W : ℕ → Finset ℝ} (M : ℕ) (u : ℝ) [IsMarkovKernel κ] (N : ℕ)
    (G : (ℝ × Law × ℝ) →ᵇ ℝ) :
    ∫ q, G q ∂(intercepts a b f c h x lam W M (κ u) N)
      = avg κ N u fun k => spread a b f c h x (W k) M k
          (fun ω z => G (phase a b c k ω, lam (natDepth a b k) ω, z)) := by
  classical
  have hGi : ∀ (ν : Measure (ℝ × Law × ℝ)) [IsFiniteMeasure ν], Integrable G ν := fun ν _ => G.integrable ν
  have h1 : ∀ k w, Integrable (fun ω => if ω ∈ few a b f c h x M k w then G (site a b f c h x lam k w ω)
      else 0) (κ u) := fun k w =>
    Integrable.of_bound (Measurable.ite (H.measurableSet_few M k w)
      (G.continuous.measurable.comp (H.measurable_site k w)) measurable_const).aestronglyMeasurable ‖G‖
      (Eventually.of_forall fun ω => by
        split_ifs
        · exact G.norm_coe_le_norm _
        · simp)
  rw [intercepts, integral_smul_measure, avg, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  congr 1
  rw [integral_finsetSum_measure fun k _ => hGi _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum_measure fun k _ => hGi _]
  have e : ∀ ω, spread a b f c h x (W (k + 1)) M (k + 1)
      (fun ω z => G (phase a b c (k + 1) ω, lam (natDepth a b (k + 1)) ω, z)) ω
      = ∑ w ∈ W (k + 1), if ω ∈ few a b f c h x M (k + 1) w then G (site a b f c h x lam (k + 1) w ω)
        else 0 := fun ω => by
    rw [spread]
    exact Finset.sum_congr rfl fun w _ => if_congr Iff.rfl rfl rfl
  simp only [e]
  rw [integral_finsetSum _ fun w _ => h1 _ w]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_map (H.measurable_site _ w).aemeasurable G.continuous.aestronglyMeasurable,
    ← integral_indicator (H.measurableSet_few M _ w)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [indicator_apply]

lemma intercepts_mass_le {W : ℕ → Finset ℝ} (hW : ∀ k m ω, labels a b f c h x k m ω ⊆ W k) (M : ℕ)
    (u : ℝ) [IsMarkovKernel κ] (N : ℕ) : intercepts a b f c h x lam W M (κ u) N univ ≤ M := by
  have h1 := H.integral_intercepts (W := W) M u N 1
  have h2 : avg κ N u (fun k => spread a b f c h x (W k) M k (fun ω z =>
      (1 : (ℝ × Law × ℝ) →ᵇ ℝ) (phase a b c k ω, lam (natDepth a b k) ω, z))) ≤ M := by
    have h3 : ∀ k ∈ Finset.range N, ∫ ω, spread a b f c h x (W (k + 1)) M (k + 1) (fun ω z =>
        (1 : (ℝ × Law × ℝ) →ᵇ ℝ) (phase a b c (k + 1) ω, lam (natDepth a b (k + 1)) ω, z)) ω ∂(κ u)
        ≤ M := fun k _ => by
      have h4 : ∀ ω, ‖spread a b f c h x (W (k + 1)) M (k + 1) (fun ω z =>
          (1 : (ℝ × Law × ℝ) →ᵇ ℝ) (phase a b c (k + 1) ω, lam (natDepth a b (k + 1)) ω, z)) ω‖ ≤ M * 1 :=
        fun ω => H.abs_spread_le (hW (k + 1)) M zero_le_one (fun ω z => by simp) ω
      have := norm_integral_le_of_norm_le_const (μ := κ u) (Eventually.of_forall h4)
      rw [probReal_univ, mul_one, mul_one] at this
      exact (le_abs_self _).trans this
    rw [avg]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ h3) (by positivity)).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · rw [inv_mul_cancel_left₀ (by exact_mod_cast hN)]
  rw [← h1] at h2
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, integral_const, smul_eq_mul,
    mul_one] at h2
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_of_le_toReal (by simpa using h2)

lemma intercepts_box {Z T : ℝ} (hT : Real.logb b a + 1 ≤ T) (hZ : ∀ k, 1 ≤ k → ∀ ω,
    ∀ w ∈ labels a b f c h x k (natDepth a b k) ω, |intercept a b f c h x k w ω| ≤ Z) (W : ℕ → Finset ℝ)
    (M : ℕ) (ν : Measure Ω) (N : ℕ) : intercepts a b f c h x lam W M ν N (box T Z)ᶜ = 0 := by
  have hbox : MeasurableSet (box T Z)ᶜ := (isCompact_box T Z).measurableSet.compl
  have hl := H.ell_pos
  rw [intercepts, Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_eq_zero, smul_zero]
  intro k _
  rw [Measure.finsetSum_apply, Finset.sum_eq_zero]
  intro w _
  rw [Measure.map_apply (H.measurable_site _ w) hbox,
    Measure.restrict_apply (H.measurable_site _ w hbox)]
  refine measure_mono_null (t := ∅) ?_ measure_empty
  rintro ω ⟨h1, h2⟩
  have h3 := H.phase_mem (k + 1) ω
  have h4 : -T ≤ phase a b c (k + 1) ω := by linarith [h3.1]
  exact h1 ⟨⟨h4, h3.2.trans hT⟩, mem_univ _, abs_le.1 (hZ (k + 1) (by omega) ω w h2.1)⟩

omit mΩ H in
/-- Integration of a spread test in a parameter. -/
lemma integral_spread {V : Type*} [MeasurableSpace V] (W : Finset ℝ) (M k : ℕ) (F : V → Ω → ℝ → ℝ)
    (ω : Ω) (ν : Measure V) [IsFiniteMeasure ν] (hF : ∀ z, Integrable (fun v => F v ω z) ν) :
    ∫ v, spread a b f c h x W M k (F v) ω ∂ν
      = spread a b f c h x W M k (fun ω z => ∫ v, F v ω z ∂ν) ω := by
  classical
  simp only [spread]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · rfl
    · simp
  · intro w _
    split_ifs
    · exact hF _
    · exact integrable_const _

end Sampling

end NormalityBeyondPisot
