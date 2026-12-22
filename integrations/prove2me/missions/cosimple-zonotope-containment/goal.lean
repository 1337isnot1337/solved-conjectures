import Definitions.Def_Prove2MeRigidZonotopes

open Prove2MeRigidZonotopes

theorem Prove2MeRigidZonotopes.arbitrary_excess (k : ℕ) (hk : 2 ≤ k) (D : ℕ) :
    ∃ (d : ℕ) (U : Fin (d+k) → Vec d), D ≤ d ∧ cosimple U ∧
      ∀ (m : ℕ) (W : Fin m → Vec d) (t : Vec d), cosimple W →
        (∀ x ∈ zone W, t + x ∈ zone U) →
        ∃ e : Fin m ≃ Fin (d+k), ∀ i, W i = U (e i) ∨ W i = -U (e i) := by sorry
