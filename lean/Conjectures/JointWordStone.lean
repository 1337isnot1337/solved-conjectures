import Conjectures.JointWordFixedLabel
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.Pi

/-! Product tests determine the law on any finite family of compact
subpartitions. Separate two points by reading one coordinate in one
list. A subalgebra of multipliers avoids choosing polynomial generators. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

local instance compact_family : CompactSpace CompactRanks :=
  isCompact_iff_compactSpace.mp (compact_rankCube.of_isClosed_subset closed_subPartition
    fun _ hx => subPartition_cube hx)

variable {J : Type*} [Fintype J]

def bundle (F : J → RankTest) : C(J → CompactRanks, ℝ) :=
  ⟨fun z => ∏ j, F j (coord j z), continuous_finsetProd univ fun j _ =>
    (F j).continuous.comp (continuous_coord j)⟩

theorem bundle_mul (F G : J → RankTest) :
    bundle F * bundle G = bundle (fun i => F i * G i) := by
  ext z
  simp only [bundle, ContinuousMap.mul_apply, ContinuousMap.coe_mk,
    BoundedContinuousFunction.mul_apply,prod_mul_distrib]

theorem bundle_one :
    bundle (fun _ : J => (1 : RankTest)) = 1 := by
  ext z
  simp [bundle]

variable (P : ℕ → ProbabilityMeasure (J → CompactRanks)) (Q : ProbabilityMeasure (J → CompactRanks))

def tracks (f : C(J → CompactRanks, ℝ)) :=
  Tendsto (fun N => ∫ z, f z ∂(P N : Measure (J → CompactRanks))) atTop
    (𝓝 (∫ z, f z ∂(Q : Measure (J → CompactRanks))))

def tested (f : C(J → CompactRanks, ℝ)) :=
  ∀ F : J → RankTest, tracks P Q (f * bundle F)

theorem tracks_add {f g : C(J → CompactRanks, ℝ)}
    (hf : tracks P Q f) (hg : tracks P Q g) : tracks P Q (f+g) := by
  have he (μ : ProbabilityMeasure (J → CompactRanks)) :
      (∫ z, (f+g) z ∂(μ : Measure (J → CompactRanks))) =
        (∫ z, f z ∂(μ : Measure (J → CompactRanks))) +
          ∫ z, g z ∂(μ : Measure (J → CompactRanks)) :=
    integral_add ((BoundedContinuousFunction.mkOfCompact f).integrable _)
      ((BoundedContinuousFunction.mkOfCompact g).integrable _)
  unfold tracks
  simp_rw [he]
  exact hf.add hg

omit [Fintype J] in
theorem tracks_scale {f : C(J → CompactRanks, ℝ)}
    (hf : tracks P Q f) (r : ℝ) : tracks P Q (algebraMap ℝ _ r * f) := by
  have he (μ : ProbabilityMeasure (J → CompactRanks)) :
      (∫ z, (algebraMap ℝ C(J → CompactRanks, ℝ) r * f) z ∂(μ : Measure (J → CompactRanks))) =
        r * ∫ z, f z ∂(μ : Measure (J → CompactRanks)) :=
    integral_const_mul r _
  unfold tracks
  simp_rw [he]
  exact hf.const_mul r

def multipliers : Subalgebra ℝ C(J → CompactRanks, ℝ) where
  carrier := {f | ∀ g, tested P Q g → tested P Q (f * g)}
  add_mem' := by
    intro f g hf hg a ha F
    rw [add_mul,add_mul]
    exact tracks_add P Q (hf a ha F) (hg a ha F)
  mul_mem' := by
    intro f g hf hg a ha
    rw [mul_assoc]
    exact hf _ (hg _ ha)
  algebraMap_mem' := by
    intro r g hg F
    rw [mul_assoc]
    exact tracks_scale P Q (hg F) r

theorem bundle_mem (F : J → RankTest) : bundle F ∈ multipliers P Q := by
  intro g hg G
  rw [mul_comm (bundle F),mul_assoc,bundle_mul]
  exact hg _

theorem multiplier_separation : (multipliers P Q).SeparatesPoints := by
  intro x y hxy
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hxy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (x j).val ≠ (y j).val from
    fun h => hj (Subtype.ext h))
  obtain ⟨f,hf⟩ := cube_extension (show Continuous (fun z : RankSpace => z i) from continuous_apply i)
  let F := Function.update (fun _ : J => (1 : RankTest)) j f
  have he (z : J → CompactRanks) : bundle F z = (z j).val i := by
    change (∏ k, F k (coord k z)) = _
    rw [prod_eq_single j]
    · rw [show F j = f from Function.update_self _ _ _]
      exact hf _ (subPartition_cube (z j).property)
    · intro k _ hkj
      simp [F,hkj]
    · simp
  exact ⟨_,⟨bundle F,bundle_mem P Q F,rfl⟩,by simpa only [he] using hi⟩

theorem multipliers_track (h : ∀ F : J → RankTest, tracks P Q (bundle F))
    {f : C(J → CompactRanks, ℝ)} (hf : f ∈ multipliers P Q) : tracks P Q f := by
  have hu : tested P Q 1 := by
    intro G
    rw [one_mul]
    exact h G
  have he := hf 1 hu (fun _ => 1)
  simpa only [bundle_one,mul_one] using he

theorem separating_convergence (A : Subalgebra ℝ C(J → CompactRanks, ℝ))
    (hs : A.SeparatesPoints) (h : ∀ f ∈ A, tracks P Q f) :
    Tendsto P atTop (𝓝 Q) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε / 4 := by positivity
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    A hs f f.continuous _ hp
  let u := g.val
  have hu := h _ g.property
  have hd (ν : ProbabilityMeasure (J → CompactRanks)) :
      |(∫ x, u x ∂(ν : Measure (J → CompactRanks))) -
        ∫ x, f x ∂(ν : Measure (J → CompactRanks))| ≤ ε / 4 := by
    have hi : Integrable u (ν : Measure (J → CompactRanks)) :=
      (BoundedContinuousFunction.mkOfCompact u).integrable _
    rw [← integral_sub hi (f.integrable _),← Real.norm_eq_abs]
    have hb : ∀ᵐ x ∂(ν : Measure (J → CompactRanks)), ‖u x - f x‖ ≤ ε / 4 :=
      Eventually.of_forall fun x => (hg x).le
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hb
  filter_upwards [(Metric.tendsto_nhds.mp hu) _ hp] with N hN
  rw [Real.dist_eq] at hN ⊢
  have hn := hd (P N)
  have hq := hd Q
  unfold u at hn hq
  exact abs_lt.mpr (by constructor <;> linarith only [abs_le.mp hn,abs_le.mp hq,abs_lt.mp hN])


theorem product_convergence (h : ∀ F : J → RankTest, tracks P Q (bundle F)) :
    Tendsto P atTop (𝓝 Q) := by
  exact separating_convergence P Q _ (multiplier_separation P Q)
    (fun _ hg => multipliers_track P Q h hg)

end
end FerayNonpower.Joint
