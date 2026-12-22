import Definitions.Def_Prove2MeUnsignedRibbons

open Prove2MeUnsignedRibbons

theorem Prove2MeUnsignedRibbons.coefficient_bound (n : ℕ) (D E : Shape n) (hD : young D) (hE : young E)
    (hd : D.card = n) (he : E.card = n) :
    0 ≤ coeff D E ∧ (3 ≤ n → standard D * standard E ≤ 3 * coeff D E) := by sorry
