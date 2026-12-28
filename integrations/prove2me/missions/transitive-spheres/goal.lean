import Definitions.Def_Prove2MeTransitiveSpheres

open Prove2MeTransitiveSpheres

theorem Prove2MeTransitiveSpheres.classification {V : Type*} [Fintype V] (A : V → V → Prop) :
    (IsOrientation A ∧ IsVertexTransitive A ∧
      ∀ x, (secondSphere A x).card ≤ (out A x).card) ↔ IsIterated A := by sorry
