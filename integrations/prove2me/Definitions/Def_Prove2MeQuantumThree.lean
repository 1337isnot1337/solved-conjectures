import Mathlib

namespace Prove2MeQuantumThree

open scoped ComplexOrder

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def balanced (A : Fin 3 → Mat) : Prop :=
  (∀ i, (A i).PosSemidef ∧ (A i).trace = 1) ∧ ∑ i, A i = 1

noncomputable def mixed (B : Fin 3 → Mat) : ℝ :=
  (∑ σ : Equiv.Perm (Fin 3),
    (Matrix.of fun i j => B (σ j) i j).det).re

noncomputable def lhsValue (A : Fin 3 → Mat) : ℝ :=
  mixed fun i => A i * (1 - A i)

noncomputable def productDet (A : Fin 3 → Mat) : ℝ :=
  (∏ i, (1 - A i).det).re

end Prove2MeQuantumThree
