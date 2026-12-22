import Definitions.Def_Prove2MeSearlesFacets

open scoped Classical
open Filter Topology

open Prove2MeSearlesFacets

theorem Prove2MeSearlesFacets.many_facets :
    ∃ f : Fin 35 → Set Vector8, Function.Injective f ∧ ∀ i, facet (f i) := by sorry
