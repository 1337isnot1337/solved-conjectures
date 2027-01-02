import Conjectures.GyarfasNearlyBipartite.Basic
import Conjectures.GyarfasNearlyBipartite.Convention
import Conjectures.GyarfasNearlyBipartite.Eleven
import Conjectures.GyarfasNearlyBipartite.GateLinks
import Conjectures.GyarfasNearlyBipartite.Gates
import Conjectures.GyarfasNearlyBipartite.MobiusGrid
import Conjectures.GyarfasNearlyBipartite.Sharp
import Conjectures.GyarfasNearlyBipartite.SplitWitnesses
import Conjectures.GyarfasNearlyBipartite.Transversal

/-!
# Gyárfás's nearly bipartite graph conjecture: the parts proved in Lean

A graph is nearly bipartite if every set of `2 t` vertices contains an independent set of size `t`.
The written result says that five vertex deletions make every finite nearly bipartite graph
bipartite. **That theorem is not proved here for all graphs.** The modules below prove the following
parts without extra hypotheses.

* `Basic`: a nearly bipartite graph has no two disjoint odd cycles and no totally odd subdivision of
  the complete graph on four vertices.
* `Sharp`: a nearly bipartite graph with `65` vertices needs exactly five deletions.
* `Convention`: subdividing just the horizontal edges of the five-by-five grid, in either coordinate
  convention, does not give a nearly bipartite graph.
* `MobiusGrid`: five deletions suffice for every nearly bipartite subdivision of a Möbius grid.
* `NearlyBipartite.seven_le_of_not_deletableTo`, in this file: five deletions suffice if there is an
  odd cycle of length at most five.
* `Transversal`: the two gluing steps across small boundaries in the projective reduction.
* `Eleven`, `Gates`, `GateLinks`, `Splits`, `SplitWitnesses`: the finite calculations for the words
  on a circuit with and without split vertices. They concern explicit labelled graphs and the
  interval inequalities of the disk linkage criterion.

The published theorems of Slilaty, Randby and Lam, the topological arguments that connect an
arbitrary graph to the finite calculations, and the exchange of a split with a crossing are not
formalized, and nothing here assumes them.
-/

namespace GyarfasNearlyBipartite

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A nearly bipartite graph with an odd closed walk of length at most `k` becomes bipartite after
deleting at most `k` vertices, namely the vertices of the walk. -/
theorem NearlyBipartite.deletableTo_of_odd_walk (h : NearlyBipartite G) {u : V} (w : G.Walk u u)
    (hw : Odd w.length) {k : ℕ} (hk : w.length ≤ k) : DeletableTo G k := by
  classical
  refine ⟨_, le_trans ?_ hk, h.bipartiteOff_support w hw⟩
  have hnil : ¬w.Nil := by
    intro hn
    rw [← Walk.length_eq_zero_iff] at hn
    rw [hn] at hw
    exact Nat.not_odd_zero hw
  have hs : w.support.toFinset ⊆ w.support.tail.toFinset := by
    intro x hx
    rw [List.mem_toFinset, Walk.mem_support_iff] at hx
    rw [List.mem_toFinset]
    rcases hx with rfl | hx
    · exact Walk.end_mem_tail_support hnil
    · exact hx
  exact (Finset.card_le_card hs).trans ((List.toFinset_card_le _).trans (by simp))

/-- The bound of five holds for every nearly bipartite graph with an odd cycle of length at most
five. Every odd cycle of a counterexample to the conjecture has length at least seven. -/
theorem NearlyBipartite.seven_le_of_not_deletableTo (h : NearlyBipartite G)
    (hG : ¬DeletableTo G 5) {u : V} (w : G.Walk u u) (hw : Odd w.length) : 7 ≤ w.length := by
  by_contra hlt
  obtain ⟨m, hm⟩ := hw
  exact hG (h.deletableTo_of_odd_walk w ⟨m, hm⟩ (by omega))

end GyarfasNearlyBipartite
