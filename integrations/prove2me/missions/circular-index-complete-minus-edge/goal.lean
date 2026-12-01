import Definitions.Def_Prove2MeCircularMinusEdge

open Prove2MeCircularMinusEdge

open scoped BigOperators

theorem Prove2MeCircularMinusEdge.index_after_one_deletion (d : ℕ) (hd : 6 ≤ d) (he : Even d) (u v : Fin (d+1)) (hne : u ≠ v) :
    circleIndex (deleted (d+1) {s(u,v)}) = (d : ℝ)+1 := by sorry
