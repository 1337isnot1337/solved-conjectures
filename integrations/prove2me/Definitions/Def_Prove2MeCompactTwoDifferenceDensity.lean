import Mathlib

namespace Prove2MeCompactTwoDifferenceDensity

def Avoids {G : Type*} [AddCommGroup G] (A : Set G) (a b : G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, y-x ≠ a ∧ y-x ≠ b

noncomputable def motzkin {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) (a b : G) : ℝ :=
  sSup {v : ℝ | ∃ A : Set G, MeasurableSet A ∧ Avoids A a b ∧ v=(μ A).toReal}

noncomputable def characterValue {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (a b : G) : ℝ :=
  sSup {v : ℝ | ∃ χ : G →+ UnitAddCircle, Continuous χ ∧ v=min ‖χ a‖ ‖χ b‖}

end Prove2MeCompactTwoDifferenceDensity
