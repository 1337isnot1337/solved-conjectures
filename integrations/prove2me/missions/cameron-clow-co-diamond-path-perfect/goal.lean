import Definitions.Def_Prove2MeCoDiamondPathPerfect

open Prove2MeCoDiamondPathPerfect

open scoped BigOperators

theorem Prove2MeCoDiamondPathPerfect.co_diamond_path_perfect {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : ¬ Induces G coDiamond) :
    ∀ S : Set V, pathSpan (G.induce S) = (G.induce S).chromaticNumber := by sorry
