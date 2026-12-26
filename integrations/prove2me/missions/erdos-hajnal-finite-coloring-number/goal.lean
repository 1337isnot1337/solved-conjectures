import Definitions.Def_Prove2MeErdosHajnalFiniteColoringNumber

open Prove2MeErdosHajnalFiniteColoringNumber

theorem Prove2MeErdosHajnalFiniteColoringNumber.sharp_finite_coloring_number :
    ∀ k : ℕ, 2 ≤ k →
      ∃ V : Type, ∃ G : SimpleGraph V,
        Cardinal.mk V = vertexCardinal ∧
        HasColoringNumber G (2 * k - 2) ∧
        (∀ S : Set V, Cardinal.mk S < vertexCardinal → AdmitsOrder (G.induce S) (k : Cardinal.{0})) ∧
        ∃ S : Set V, S.Finite ∧ HasColoringNumber (G.induce S) k := by sorry
