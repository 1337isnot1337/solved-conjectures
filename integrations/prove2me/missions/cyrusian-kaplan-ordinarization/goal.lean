import Definitions.Def_Prove2MeCyrusianKaplanOrdinarization

open Prove2MeCyrusianKaplanOrdinarization

open scoped BigOperators

theorem Prove2MeCyrusianKaplanOrdinarization.exact_quasipolynomial (r : ℕ) (_hr : 0 < r) :
    ∃ (period : ℕ) (_hperiod : 0 < period) (poly : ℕ → Polynomial ℚ),
      (∀ j < period, (poly j).natDegree = 2*r) ∧
      ∀ g : ℕ, 0 < g → (poly (g%period)).eval (g : ℚ) = (count g r : ℚ) := by sorry
