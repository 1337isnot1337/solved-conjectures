import Definitions.Def_Prove2MeSoukupInducedMatchingShortOrders

open Prove2MeSoukupInducedMatchingShortOrders

open scoped BigOperators

theorem Prove2MeSoukupInducedMatchingShortOrders.no_short_open_decoder {V : Type*} (G : SimpleGraph V) (hV : Cardinal.mk V=Cardinal.aleph 1)
    (h : Witness G) (b : Bool) (Y : Set V) (hY : Cardinal.aleph0 < Cardinal.mk Y) :
    ¬ ShortOpen ((factor G b).induce Y) := by sorry
