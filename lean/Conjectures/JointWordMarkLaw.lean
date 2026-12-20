import Conjectures.JointWordSampleAlgebra

/-! A sequence of independent uniform marks on all the slots.
Its restriction to any fixed finite set is uniform on functions. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {k n m : ℕ} {M : ℝ} {x : ℕ → ℝ}

theorem finite_point {X : Type} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (a : X) :
    (finiteLaw (id : X → X) : Measure X) {a} = (Fintype.card X : ENNReal)⁻¹ := by
  change ((Fintype.card X : ENNReal)⁻¹ • ∑ x : X, Measure.dirac x) {a} = _
  rw [Measure.smul_apply,Measure.finsetSum_apply]
  simp [Set.indicator]

variable [NeZero m]

def markLaw (m : ℕ) [NeZero m] : Measure (ℕ → ZMod m) :=
  Measure.infinitePi (fun _ : ℕ => (finiteLaw (id : ZMod m → ZMod m) : Measure (ZMod m)))

instance markLaw_probability : IsProbabilityMeasure (markLaw m) := by
  unfold markLaw
  infer_instance

theorem finite_marks (s : Finset ℕ) :
    (markLaw m).map (s.restrict (π := fun _ => ZMod m)) =
      (finiteLaw (id : (s → ZMod m) → (s → ZMod m)) : Measure (s → ZMod m)) := by
  rw [markLaw,Measure.infinitePi_map_restrict]
  apply Measure.ext_of_singleton
  intro f
  rw [Measure.pi_singleton,finite_point]
  simp only [finite_point,Fintype.card_fun,Nat.cast_pow,prod_const,card_univ,ENNReal.inv_pow]

theorem mark_mean (s : Finset ℕ) (F : (s → ZMod m) → ℝ) :
    (∫ a, F (s.restrict a) ∂markLaw m) = uniformMean F := by
  have hm : Measurable (s.restrict (π := fun _ => ZMod m)) :=
    measurable_pi_iff.mpr (fun i : s => measurable_pi_apply i.val)
  rw [← integral_map hm.aemeasurable (measurable_of_finite F).aestronglyMeasurable,
    finite_marks,finiteLaw_mean]
  rfl

end
end FerayNonpower.Joint
