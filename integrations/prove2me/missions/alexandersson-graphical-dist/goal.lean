import Definitions.Def_Prove2MeAlexanderssonGraphicalDist

open Prove2MeAlexanderssonGraphicalDist

open scoped BigOperators

theorem Prove2MeAlexanderssonGraphicalDist.arbitrarily_many_roots (r : ℕ) (hr : 2 ≤ r) (he : Even r) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.Connected ∧ ChordalWidthTwo G ∧
      ∃ z : Fin r → ℂ, Function.Injective z ∧
        ∀ i, (distPolynomial G).eval (z i)=0 ∧ (z i).im ≠ 0 := by sorry
