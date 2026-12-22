/-
Source: https://github.com/plasma-ai/erdos-173 at aecd9f4346a62acacbef0f430cadd86055866207,
  OAI/Geometry/PlaneColoring/BorelTransfer.lean, Apache License 2.0. The file comes from
  openai/math, commit adc7f1241b42e322a6451854ab7e4b4c146bf78a, and changed by Plasma AI. Changed here:
  the module keywords and import paths. See LICENSE-erdos-173 and NOTICE-erdos-173 in lean/.
-/
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Conjectures.PlaneRigidity.OAI.Analysis.PlaneSpectrum.Ergodicity
import Conjectures.PlaneRigidity.OAI.Geometry.PlaneColoring.Coloring

namespace OAI

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
namespace PlaneFiveColor.LabelModel
open Spectral EuclideanFiveColor EuclideanFiveColor.ContinuousVectors
variable [Carrier]
variable (k : ℕ) (ω : Space k)
def colorValue (i : Fin k) (η : Space k) : ℂ := if η.val 0 = i then 1 else 0
lemma color_memLp (i : Fin k) : MemLp (colorValue k i) 2 (measure k ω) := by
  refine MemLp.of_bound ?_ 1 ?_
  · apply Measurable.aestronglyMeasurable
    apply Measurable.ite _ measurable_const measurable_const
    exact (measurableSet_singleton i).preimage (show Measurable (fun η : Space k => η.val 0) from
      ((continuous_apply (0 : E)).comp continuous_subtype_val).measurable)
  · exact .of_forall fun η => by dsimp [colorValue]; split_ifs <;> simp
abbrev colorVector (i : Fin k) : Hilbert k ω := (color_memLp k ω i).toLp (colorValue k i)
instance continuous_complete : CompleteSpace (space (A := E) (representation k ω)) :=
  (isClosed_space (A := E) (representation k ω)).completeSpace_coe
def projected (i : Fin k) : Hilbert k ω := (space (A := E) (representation k ω)).starProjection (colorVector k ω i)
end PlaneFiveColor.LabelModel
end

noncomputable section
open MeasureTheory Filter Topology
namespace PlaneFiveColor.LabelModel
open Spectral EuclideanFiveColor EuclideanFiveColor.ContinuousVectors
variable [Carrier]
variable (k : ℕ) (ω : Space k)
end PlaneFiveColor.LabelModel
end

noncomputable section
open Filter Topology
open scoped ComplexConjugate
namespace PlaneFiveColor.Spectral
variable [Carrier]
end PlaneFiveColor.Spectral
end

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace PlaneFiveColor.Spectral
open EuclideanFiveColor.ContinuousVectors
variable [Carrier]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : DiscreteE →* unitary (H →L[ℂ] H))
lemma orbit_uniformContinuous {v : H} (hv : v ∈ space (A := E) U) : UniformContinuous (fun a : E => op U a v) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (orbit_continuous U hv).continuousAt ε hε
  refine ⟨δ,hδ,fun a b hab => ?_⟩
  have ht : dist (op U (a-b) v) v < ε := by
    have hh := h (show dist (a-b) 0 < δ by simpa only [dist_zero_right,dist_eq_norm,sub_zero] using hab)
    simpa only [op_zero (A := E) U] using hh
  calc
    _ = dist (op U b (op U (a-b) v)) (op U b v) := by
      rw [← op_add (A := E) U]
      congr 2
      abel_nf
    _ = dist (op U (a-b) v) v := dist_op U b _ _
    _ < ε := ht
end PlaneFiveColor.Spectral
end

noncomputable section
open Filter Topology
namespace PlaneFiveColor.Spectral
variable [Carrier]
end PlaneFiveColor.Spectral
end

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace PlaneFiveColor.LabelModel
open Spectral EuclideanFiveColor EuclideanFiveColor.ContinuousVectors
variable [Carrier]
variable (k : ℕ) (ω : Space k)
end PlaneFiveColor.LabelModel
end

noncomputable section
open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal
namespace EuclideanFiveColor
variable {T X : Type*} [TopologicalSpace T] [SeparableSpace T] [Nonempty T]
  [MeasurableSpace T] [BorelSpace T] [MeasurableSpace X] (μ : Measure X)
  (f : T → Lp ℂ 2 μ) (hf : Continuous f)
include hf
omit [MeasurableSpace T] [BorelSpace T] in
lemma dense_approx (t : T) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, dist (f (TopologicalSpace.denseSeq T n)) (f t) < ε := by
  have h := mem_closure_image hf.continuousAt (TopologicalSpace.denseRange_denseSeq T t)
  rw [← Set.range_comp] at h
  obtain ⟨n,hn⟩ := Metric.mem_closure_range_iff.mp h ε hε
  exact ⟨n,by simpa only [Function.comp_apply,dist_comm] using hn⟩
def approxIndex (n : ℕ) (t : T) : ℕ := Nat.find (dense_approx μ f hf t ((1/2:ℝ)^n) (by positivity))
lemma index_measurable (n : ℕ) : Measurable (approxIndex μ f hf n) := by
  apply measurable_find
  intro j
  exact isOpen_lt (continuous_const.dist hf) continuous_const |>.measurableSet
omit [MeasurableSpace T] [BorelSpace T] in
lemma index_bound (n : ℕ) (t : T) :
    dist (f (TopologicalSpace.denseSeq T (approxIndex μ f hf n t))) (f t) < (1/2:ℝ)^n := by
  unfold approxIndex
  exact Nat.find_spec (dense_approx μ f hf t ((1/2:ℝ)^n) (by positivity))
def approxField (n : ℕ) (p : T × X) : ℂ :=
  f (TopologicalSpace.denseSeq T (approxIndex μ f hf n p.1)) p.2
lemma approxField_measurable (n : ℕ) : Measurable (approxField μ f hf n) := by
  have h : Measurable (fun p : ℕ × X => f (TopologicalSpace.denseSeq T p.1) p.2) :=
    measurable_from_prod_countable_right fun j => (Lp.stronglyMeasurable (f (TopologicalSpace.denseSeq T j))).measurable
  exact h.comp (((index_measurable μ f hf n).comp measurable_fst).prodMk measurable_snd)
omit [MeasurableSpace T] [BorelSpace T] in
lemma approxField_tendsto (t : T) : ∀ᵐ x ∂μ,
    Tendsto (fun n => approxField μ f hf n (t,x)) atTop (𝓝 (f t x)) := by
  let g : ℕ → Lp ℂ 2 μ := fun n => f (TopologicalSpace.denseSeq T (approxIndex μ f hf n t))-f t
  have hs : Summable (fun n => ‖g n‖) := summable_geometric_two.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by simpa only [g,dist_eq_norm] using (index_bound μ f hf n t).le)
  have ha : ∀ᵐ x ∂μ, Summable (fun n => ‖g n x‖) := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1:ℝ≥0∞) ≤ 2)
    simpa only [← Lp.enorm_def] using (tsum_enorm_ne_top_iff_summable_norm.mpr hs)
  have he : ∀ᵐ x ∂μ, ∀ n, g n x = approxField μ f hf n (t,x)-f t x :=
    ae_all_iff.mpr fun n => Lp.coeFn_sub _ _
  filter_upwards [ha,he] with x hx he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [he] using hx.tendsto_atTop_zero
def measurableField (p : T × X) : ℂ :=
  ⟨limsup (fun n => (approxField μ f hf n p).re) atTop,
   limsup (fun n => (approxField μ f hf n p).im) atTop⟩
lemma measurableField_measurable : Measurable (measurableField μ f hf) := by
  have hr := Measurable.limsup fun n => Complex.continuous_re.measurable.comp (approxField_measurable μ f hf n)
  have hi := Measurable.limsup fun n => Complex.continuous_im.measurable.comp (approxField_measurable μ f hf n)
  have hh := (Complex.continuous_ofReal.measurable.comp hr).add ((Complex.continuous_ofReal.measurable.comp hi).mul_const Complex.I)
  convert hh using 1
  funext p
  apply Complex.ext <;> simp [measurableField]
lemma exists_measurable_field : ∃ F : T × X → ℂ, Measurable F ∧ ∀ t, (fun x => F (t,x)) =ᵐ[μ] f t := by
  refine ⟨measurableField μ f hf,?_,?_⟩
  · exact measurableField_measurable μ f hf
  · intro t
    filter_upwards [approxField_tendsto μ f hf t] with x hx
    apply Complex.ext
    · exact (Complex.continuous_re.continuousAt.tendsto.comp hx).limsup_eq
    · exact (Complex.continuous_im.continuousAt.tendsto.comp hx).limsup_eq
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace EuclideanFiveColor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology
namespace PlaneFiveColor.LabelModel
open Spectral EuclideanFiveColor EuclideanFiveColor.ContinuousVectors
variable [Carrier]
variable (k : ℕ) (ω : Space k)
end PlaneFiveColor.LabelModel
end

noncomputable section
open MeasureTheory
namespace EuclideanFiveColor
variable {X : Type*} [MeasurableSpace X] {k : ℕ} [NeZero k]
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter
namespace EuclideanFiveColor
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure S) [SFinite ν]
  (d : S → ℂ) (hd : Measurable d) {k : ℕ} [NeZero k]
include hd
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory
namespace EuclideanFiveColor
variable [PlaneFiveColor.Spectral.Carrier]
end EuclideanFiveColor
end

end OAI
