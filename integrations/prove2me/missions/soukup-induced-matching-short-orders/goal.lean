import Definitions.Def_Prove2MeSoukupInducedMatchingShortOrders

open Prove2MeSoukupInducedMatchingShortOrders

open scoped BigOperators

theorem Prove2MeSoukupInducedMatchingShortOrders.induced_matching {V : Type*} (G : SimpleGraph V) (hV : Cardinal.mk V=Cardinal.aleph 1)
    (h : Witness G) (b : Bool) (Y : Set V) (hY : Cardinal.aleph0 < Cardinal.mk Y) :
    let H := (factor G b).induce Y
    ∀ c : H.edgeSet → ℕ, MonochromaticInducedMatching H c := by sorry
