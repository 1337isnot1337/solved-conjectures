import Conjectures.JointWordMarkIntegral

/-! Realize the refreshed mean on a single reference space. All
observations of the same root use the same sequence of marks. -/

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

abbrev MarkedRoot (m : ℕ) := UnitRanks × (ℕ → ZMod m)

def rootLaw (m : ℕ) [NeZero m] : Measure (MarkedRoot m) :=
  (stickUnitLaw : Measure UnitRanks).prod (markLaw m)

instance rootLaw_probability : IsProbabilityMeasure (rootLaw m) := by
  unfold rootLaw
  infer_instance

def rootState (t : MarkedRoot m) : SlotState ℕ (ZMod m) := (t.1.val,t.2)

omit [NeZero m] in
theorem root_mass (t : MarkedRoot m) : GoodMass (rootState t).1 :=
  ⟨t.1.property.1,t.1.property.2.2⟩

omit [NeZero m] in
theorem root_measurable : Measurable (rootState (m := m)) :=
  (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd

theorem fresh_integral {B : Reading (Fin k) m → ℝ} (hM : 0 ≤ M) (hb : ∀ w, |B w| ≤ M) :
    (∫ t, draw B (rootState t) ∂rootLaw m) = freshMean B := by
  have h := draw_regular (P := ℕ) hM hb
  have hi : Integrable (fun t => draw B (rootState t)) (rootLaw m) := by
    refine Integrable.of_bound (h.1.comp root_measurable).aestronglyMeasurable M ?_
    exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact h.2.2 _ (root_mass t)
  unfold rootLaw at hi ⊢
  rw [integral_prod _ hi]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    mark_draw hb (x := x.val) ⟨x.property.1,x.property.2.2⟩)

def independentRoots (J : Type) [Fintype J] (m : ℕ) [NeZero m] : Measure (J → MarkedRoot m) :=
  Measure.pi (fun _ : J => rootLaw m)

instance independentRoots_probability : IsProbabilityMeasure (independentRoots J m) := by
  unfold independentRoots
  infer_instance

theorem fresh_integrals (hM : 0 ≤ M) (hH : ∀ j w, |H j w| ≤ M) :
    (∫ t, ∏ j, draw (H j) (rootState (t j)) ∂independentRoots J m) = ∏ j, freshMean (H j) := by
  let F (j : J) (x : MarkedRoot m) := draw (H j) (rootState x)
  unfold independentRoots
  rw [integral_fintype_prod_eq_prod F]
  exact prod_congr rfl fun j _ => fresh_integral hM (hH j)

end
end FerayNonpower.Joint
