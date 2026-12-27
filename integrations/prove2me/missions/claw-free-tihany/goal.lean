import Definitions.Def_Prove2MeClawFree

open Prove2MeClawFree

theorem Prove2MeClawFree.prescribed_splits {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : IsClawFree G) (s t : ℕ) (hs : 2 ≤ s) (hst : s ≤ t)
    (hχ : G.chromaticNumber.toNat = s + t - 1)
    (hω : G.cliqueNum < G.chromaticNumber.toNat) :
    ∃ S : Set V, s ≤ (G.induce S).chromaticNumber.toNat ∧
      t ≤ (G.induce Sᶜ).chromaticNumber.toNat := by sorry
