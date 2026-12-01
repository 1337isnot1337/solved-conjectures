import Definitions.Def_Prove2MeHadamard2396Automorphism

open Prove2MeHadamard2396Automorphism

open scoped BigOperators

theorem Prove2MeHadamard2396Automorphism.coprime_automorphism_order (H : Fin 2396 → Fin 2396 → Bool) (hH : Hadamard H) :
    Nat.Coprime (Set.ncard {a : SignedAction 2396 | Preserves H a}) 479 := by sorry
