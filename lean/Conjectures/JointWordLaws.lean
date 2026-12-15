import Conjectures.JointWordTight

/-! Subsequence laws of a signed circuit. Work on the compact set of
subpartitions before showing that the limiting law has no missing mass. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

namespace Circuits

def admissible : Set (ℕ → ℝ) := {x | subPartition x}

abbrev CompactRanks := ↥admissible

local instance compactRanks_space : CompactSpace CompactRanks :=
  isCompact_iff_compactSpace.mp (compact_rankCube.of_isClosed_subset closed_subPartition
    fun _ hx => subPartition_cube hx)

variable {I A : Type*} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts} {i : I}
    (ht : ∀ a, target (c.flip a) = !target a) (b : {a // target a = true})
    {n : ℕ} [NeZero n]


omit [Fintype I] [Fintype A] in
def point (i : I) (n N : ℕ) (g : {a // target a = true} → Perm (Fin (N+1))) :
    CompactRanks := ⟨rankedCycles N (walk ht g i n), ranked_subPartition _⟩

def Marginal (i : I) (n : ℕ) (φ : ℕ → ℕ) (μ : Measure (ℕ → ℝ)) : Prop :=
  ∀ F : (ℕ → ℝ) → ℝ, Continuous F →
    Tendsto (fun k => ranks ht i n F (φ k)) atTop (𝓝 (∫ x, F x ∂μ))

omit [Fintype I] [NeZero n] in
theorem marginal_subsequence (i : I) (n : ℕ) (d : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ μ : ProbabilityMeasure (ℕ → ℝ),
      (∀ᵐ x ∂(μ : Measure (ℕ → ℝ)), subPartition x) ∧ Marginal ht i n (d ∘ ψ) μ := by
  let ν (N : ℕ) := finiteLaw (point ht i n N)
  obtain ⟨ρ,ψ,hψ,hl⟩ := CompactSpace.tendsto_subseq (ν ∘ d)
  refine ⟨ψ,hψ,ρ.map Subtype.val,?_,?_⟩
  · rw [ProbabilityMeasure.toMeasure_map,ae_map_iff measurable_subtype_coe.aemeasurable
      closed_subPartition.measurableSet]
    exact Eventually.of_forall fun x => x.property
  intro F hF
  let G := BoundedContinuousFunction.mkOfCompact
    (ContinuousMap.mk (fun x : CompactRanks => F x.val) (hF.comp continuous_subtype_val))
  rw [ProbabilityMeasure.toMeasure_map, integral_map measurable_subtype_coe.aemeasurable
    hF.aestronglyMeasurable]
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl G).congr ?_
  intro k
  exact finiteLaw_mean (point ht i n (d (ψ k))) G

variable {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ] {φ : ℕ → ℕ}

/-- Uniform capture by finitely many ranks excludes dust for any limit law. -/
theorem full_of_heads (hs : ∀ᵐ x ∂μ, subPartition x)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ m, 1 - ε ≤ ∫ x, headSum m x ∂μ) :
    ∀ᵐ x ∂μ, massPartition x := by
  have ht' : Integrable rankMass μ := by
    refine Integrable.of_bound (Measurable.tsum (fun j : ℕ =>
      measurable_pi_apply (X := fun _ => ℝ) j)).aestronglyMeasurable 1 ?_
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ rankMass x from tsum_nonneg hx.1)]
    exact (subPartition_sum hx).2.1
  have hg : Integrable (fun x => 1 - rankMass x) μ := (integrable_const 1).sub ht'
  have hp : 0 ≤ᵐ[μ] (fun x => 1 - rankMass x) := by
    filter_upwards [hs] with x hx
    exact sub_nonneg.mpr (subPartition_sum hx).2.1
  have hz : (∫ x, 1 - rankMass x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hp)
    rw [integral_sub (integrable_const 1) ht',integral_const,probReal_univ,one_smul]
    refine sub_nonpos.mpr (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨m,he⟩ := hc ε hε
    have hu : Integrable (headSum m) μ := by
      refine Integrable.of_bound (continuous_headSum m).aestronglyMeasurable 1 ?_
      filter_upwards [hs] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ headSum m x from
        sum_nonneg fun j _ => hx.1 j)]
      exact hx.2.2 m
    rw [← sub_le_iff_le_add]
    refine he.trans (integral_mono_ae hu ht' ?_)
    filter_upwards [hs] with x hx
    exact (subPartition_sum hx).2.2 m
  have he := (integral_eq_zero_iff_of_nonneg_ae hp hg).mp hz
  filter_upwards [hs,he] with x hx h1
  have heq : (∑' j, x j) = 1 := (sub_eq_zero.mp (show 1 - rankMass x = 0 from h1)).symm
  exact ⟨hx.1,hx.2.1,heq ▸ (subPartition_sum hx).1.hasSum⟩

theorem Roots.unit (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    (hφ : Tendsto φ atTop atTop) (hs : ∀ᵐ x ∂μ, subPartition x)
    (hl : Marginal ht i n φ μ) : ∀ᵐ x ∂μ, massPartition x := by
  refine full_of_heads hs fun ε hε => ?_
  obtain ⟨m,hm⟩ := h.tight ht hi hn hε
  refine ⟨m,ge_of_tendsto (hl _ (continuous_headSum m)) ?_⟩
  filter_upwards [hφ.eventually hm] with k hk
  exact (hk m le_rfl).1

omit [IsProbabilityMeasure μ] in
theorem Roots.invariant (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    (hφ : Tendsto φ atTop atTop) (hl : Marginal ht i n φ μ) :
    InvariantPower μ (c.multiplicityAt b i n) := by
  intro F
  let G := splitMerge^[c.multiplicityAt b i n] F
  let u (N : ℕ) := uniformMean fun g : {a // target a = true} → Perm (Fin (N+1)) =>
    (oneCut^[c.multiplicityAt b i n] (fun W => F (rankedCycles N W))) (walk ht g i n)
  have hd : Tendsto (fun N => u N - ranks ht i n F N) atTop (𝓝 0) := by
    refine (h.original_drift ht b hi hn F.continuous).congr fun N => ?_
    rw [drift_iterated,mean_sub]
    rfl
  have he : Tendsto (fun N => u N - ranks ht i n G N) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [uniform_stack (c.multiplicityAt b i n) F (half_pos hε)] with N hN
    rw [Real.dist_eq,sub_zero]
    exact (mean_diff fun g => hN (walk ht g i n)).trans_lt (half_lt_self hε)
  have hlF := (hd.comp hφ).add (hl _ F.continuous)
  have hlG := (he.comp hφ).add (hl _ G.continuous)
  simp only [Function.comp_def,sub_add_cancel,zero_add] at hlF hlG
  exact tendsto_nhds_unique hlG hlF

end Circuits

end
end FerayNonpower.Joint
