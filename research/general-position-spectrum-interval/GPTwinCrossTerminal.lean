import GPCrossTerminal
import GPTwinCrossBase

/-!
# Terminal sets for a crossing around a separated block

The shared terminal-set argument uses the two opposite outer cliques.
All allowed changes of Hamilton order keep the intervening block
between its two attachment vertices.
-/

namespace GPInterval.Rank.Pair.Gap
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
  {X : Finset V} {p q a b : V} {t : ℕ}

private theorem crossing_direction (m : MissingDegree U t) (path : GapPath U t r X p q)
    (e : Admissible U t r p q a b) (first : NoEarlier U t (r a + reverseRank r b))
    (both : Clique U (insert a (front r (r a))) →
      Clique U (insert b (front (reverseRank r) (reverseRank r b)))) : False := by
  have := e.ax
  have := e.xb
  have := path.pq
  exact crossing_order m path.ord path.step (path.rev m.sym).step
    (fun {_} => path.left m) (fun {_} => path.right m) (by omega) e.edge
    (profile m path e) (cross_separate path e first) (fun {_} => cross_full m path e first)
    (fun {_} => cross_partial m path e) both

/-- A minimum admissible crossing is impossible in either direction. -/
theorem earliest_impossible (m : MissingDegree U t) (path : GapPath U t r X p q)
    (e : Admissible U t r p q a b) (first : NoEarlier U t (r a + reverseRank r b)) : False := by
  by_cases complete : Clique U (insert b (front (reverseRank r) (reverseRank r b)))
  · exact crossing_direction m path e first (fun _ => complete)
  apply crossing_direction m (path.rev m.sym) (e.rev path m.sym)
  · rwa [path.back, Nat.add_comm (reverseRank r b)]
  exact fun h => (complete h).elim

end GPInterval.Rank.Pair.Gap
