import Definitions.Def_Prove2MeUncountableTripleRainbow

open Prove2MeUncountableTripleRainbow

open scoped BigOperators

theorem Prove2MeUncountableTripleRainbow.prescribed_pair_collision :
    ∃ f : Triple → OmegaOne,
      (∀ γ : OmegaOne, {p : Triple | f p = γ}.encard ≤ 2) ∧
      ∀ (u v : OmegaOne) (huv : u < v) (X : Set OmegaOne),
        ¬ X.Countable → ∀ (hTail : ∀ x ∈ X, v < x),
        ∃ (a b : OmegaOne) (ha : a ∈ X) (_hb : b ∈ X) (hab : a < b),
          f ⟨(u,a,b), lt_trans huv (hTail a ha), hab⟩ =
            f ⟨(v,a,b), (hTail a ha), hab⟩ := by sorry
