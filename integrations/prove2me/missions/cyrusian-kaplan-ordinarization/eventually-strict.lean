import Definitions.Def_Prove2MeCyrusianKaplanOrdinarization

open Prove2MeCyrusianKaplanOrdinarization

open scoped BigOperators

theorem Prove2MeCyrusianKaplanOrdinarization.eventually_strict (r : ℕ) (_hr : 0 < r) :
    ∃ G : ℕ, ∀ g : ℕ, G ≤ g → count g r < count (g+1) r := by sorry
