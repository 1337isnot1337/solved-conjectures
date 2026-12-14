import Conjectures.JointWordProducts

/-! A compactness criterion for the joint limit. Stationarity only needs
to be tested on products. The time vector is allowed to depend on the
coordinate to be separated and on the chosen finite subfamily. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

local instance joint_compactRanks : CompactSpace CompactRanks :=
  isCompact_iff_compactSpace.mp (compact_rankCube.of_isClosed_subset closed_subPartition
    fun _ hx => subPartition_cube hx)

variable {J : Type*} [Fintype J] {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] [∀ N, Nonempty (Ω N)]
    (Y : (N : ℕ) → Ω N → J → CompactRanks)

def coord (j : J) (z : J → CompactRanks) : RankSpace := (z j).val

omit [Fintype J] in
theorem continuous_coord (j : J) : Continuous (coord j) :=
  continuous_subtype_val.comp (continuous_apply j)

def productMean (s : Finset J) (F : J → RankTest) (N : ℕ) :=
  uniformMean fun a => productTest s coord F (Y N a)

def WeakProducts (Y : (N : ℕ) → Ω N → J → CompactRanks)
    (ψ : ℕ → ℕ) (ν : Measure (J → CompactRanks)) : Prop :=
  ∀ f : (J → CompactRanks) → ℝ, Continuous f →
    Tendsto (fun k => uniformMean fun a => f (Y (ψ k) a)) atTop (𝓝 (∫ z, f z ∂ν))

theorem product_subsequence (d : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ν : ProbabilityMeasure (J → CompactRanks),
      WeakProducts Y (d ∘ ψ) ν := by
  let laws (N : ℕ) := finiteLaw (Y N)
  obtain ⟨ν,ψ,hψ,hν⟩ := CompactSpace.tendsto_subseq (laws ∘ d)
  refine ⟨ψ,hψ,ν,?_⟩
  intro f hf
  let F := BoundedContinuousFunction.mkOfCompact (ContinuousMap.mk f hf)
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν F).congr ?_
  intro k
  exact finiteLaw_mean (Y (d (ψ k))) F

variable {Y} {φ : ℕ → ℕ} {ν : Measure (J → CompactRanks)}

omit [∀ N, Nonempty (Ω N)] in
theorem WeakProducts.coord_law [IsProbabilityMeasure ν]
    (hw : WeakProducts Y φ ν) (hφ : Tendsto φ atTop atTop) (i : J)
    (hl : ∀ F : RankTest, Tendsto (fun N => uniformMean fun a => F (coord i (Y N a)))
      atTop (𝓝 (stickMean F))) :
    ν.map (coord i) = (stickProbability : Measure RankSpace) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (continuous_coord i).measurable.aemeasurable F.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique (hw _ (F.continuous.comp (continuous_coord i))) ((hl F).comp hφ)

omit [Fintype J] [∀ N, Nonempty (Ω N)] in
theorem WeakProducts.test (hw : WeakProducts Y φ ν) (s : Finset J) (F : J → RankTest) :
    Tendsto (fun k => productMean Y s F (φ k)) atTop (𝓝 (∫ z, productTest s coord F z ∂ν)) :=
  hw _ (continuous_finsetProd s fun j _ => (F j).continuous.comp (continuous_coord j))

def StationaryTests (Y : (N : ℕ) → Ω N → J → CompactRanks) (s : Finset J) (r : J → ℕ) :=
  ∀ F : J → RankTest, Tendsto (fun N => productMean Y s F N -
    productMean Y s (advance r F) N) atTop (𝓝 0)

omit [Fintype J] [∀ N, Nonempty (Ω N)] in
theorem WeakProducts.preserves (hw : WeakProducts Y φ ν) (hφ : Tendsto φ atTop atTop)
    {s : Finset J} {r : J → ℕ} (hs : StationaryTests Y s r) :
    Preserves ν coord s r := by
  intro F
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hw.test s F).sub (hw.test s (advance r F)))
    ((hs F).comp hφ))

theorem joint_product_limit (s : Finset J)
    (hl : ∀ j ∈ s, ∀ F : RankTest, Tendsto
      (fun N => uniformMean fun a => F (coord j (Y N a))) atTop (𝓝 (stickMean F)))
    (hs : ∀ t ⊆ s, ∀ i ∈ t, ∃ r : J → ℕ, 0 < r i ∧ StationaryTests Y t r)
    (F : J → RankTest) :
    Tendsto (productMean Y s F) atTop (𝓝 (∏ j ∈ s, stickMean (F j))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hbad
  rw [eventually_atTop] at hbad
  push Not at hbad
  choose d hd hdist using hbad
  have hd' : Tendsto d atTop atTop := tendsto_atTop_mono hd tendsto_id
  obtain ⟨ψ,hψ,ρ,hw⟩ := product_subsequence Y d
  have hφ := hd'.comp hψ.tendsto_atTop
  have hp : ∀ t ⊆ s, ∀ i ∈ t, ∃ r : J → ℕ, 0 < r i ∧ Preserves ρ coord t r := by
    intro t ht i hi
    obtain ⟨r,hr,hstat⟩ := hs t ht i hi
    exact ⟨r,hr,hw.preserves hφ hstat⟩
  have hρ := product_limit (fun j _ => (continuous_coord j).measurable)
    (fun j hj => hw.coord_law hφ j (hl j hj)) hp F
  have he := hw.test s F
  rw [hρ] at he
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp he ε hε).exists
  exact (hdist (ψ k)).not_gt hk


end
end FerayNonpower.Joint
