import Conjectures.JointWordResample

/-! Factor the refreshed observations using the projection onto
the independent ranked stick sequences. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J : Type} [Fintype J] {m : ℕ} [NeZero m]

variable {μ : ProbabilityMeasure (Arrays J m)} {r : J → ℕ}
    {k l : ℕ} {M L C : ℝ} {H : J → Reading (Fin k) m → ℝ}
    {G : SlotTest ℕ (ZMod m)}

def freshDraw (H : Reading (Fin k) m → ℝ) (x : CompactRanks) :=
  draw (recolor H) (x.val,(0 : ℕ → ZMod m))

def freshMean (H : Reading (Fin k) m → ℝ) :=
  ∫ x, freshDraw H (unitInclusion x) ∂(stickUnitLaw : Measure UnitRanks)

theorem fresh_product_measurable (hM : 0 ≤ M) (hH : ∀ j w, |H j w| ≤ M) :
    Measurable (fun x : J → CompactRanks => ∏ j, freshDraw (H j) (x j)) := by
  refine Finset.measurable_fun_prod _ fun j _ => ?_
  exact (draw_regular hM (recolor_bound (hH j))).1.comp
    ((measurable_subtype_coe.comp (measurable_pi_apply j)).prodMk measurable_const)

theorem SampleLimit.factor (h : SampleLimit μ) (hM : 1 ≤ M)
    (hH : ∀ j w, |H j w| ≤ M) : arrayMoment μ H = ∏ j, freshMean (H j) := by
  let F := fun x : J → CompactRanks => ∏ j, freshDraw (H j) (x j)
  have hf : Measurable F := fresh_product_measurable (zero_le_one.trans hM) hH
  rw [h.resample hM hH]
  trans ∫ x, F x ∂(μ.map Prod.fst : Measure (J → CompactRanks))
  · rw [ProbabilityMeasure.toMeasure_map,
      integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => prod_congr rfl fun j _ => ?_
    exact fresh_ignores (x := (z.1 j).val) (z.2 j) 0 (H j)
  rw [show μ.map Prod.fst = _ from h.projection,ProbabilityMeasure.toMeasure_map,
    integral_map inducing_unitFamily.continuous.measurable.aemeasurable hf.aestronglyMeasurable]
  let A (j : J) (x : UnitRanks) := freshDraw (H j) (unitInclusion x)
  change (∫ z, ∏ j, A j (z j) ∂Measure.pi (fun _ : J => (stickUnitLaw : Measure UnitRanks))) = _
  rw [integral_fintype_prod_eq_prod]
  rfl

end
end FerayNonpower.Joint
