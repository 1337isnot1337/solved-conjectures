import Conjectures.Erdos596EdgeRamsey.BallWindows
import Conjectures.Erdos596EdgeRamsey.Stars
import Conjectures.Erdos596EdgeRamsey.Targets
import Conjectures.Erdos596EdgeRamsey.Triangle

/-!
# Finite and countable edge colors in Erdős Problem 596

Lean proofs for the results in `results/erdos-596-edge-ramsey`. A pair of finite graphs `F`, `H` is
exceptional if for every positive number of colors there is an `F`-free graph that arrows `H`, but
there is none for countably many colors. `Basic.lean` has the definitions.

## Last forward edges (`last-edges.md`)

* `last_forward_edges`: the theorem of Section 1 (`LastEdges.lean`).
* `forced_cone`, `forced_join_of_not_bipartite`: cones over finite nonbipartite targets, and joins of
  such targets with cliques.
* `shift_odd_walk`, `cycle_contained_shift`, `exists_shift_not_colorable`: shift graphs
  (`Shift.lean`).
* `forced_of_shift_pattern`, `forced_join_shift`, `forced_join_cycle`, `forced_odd_wheel`,
  `forced_join_large_chromatic`, `forced_clique`: the targets (`Targets.lean`).
* `clique_pair_decided`, `clique_pair_not_exceptional`, `join_shift_decides`: the pairs with a
  forbidden clique.

## Split links (`ordered-lifts.md`)

* `window_lemma`: the window lemma (`Directions.lean`, `BallWindows.lean`).
* `exists_lift`: the lift with a direction at each pair of indices (`Lift.lean`).
* `exists_split_host_subgraph`, `exists_split_host`, `exists_host_avoiding`: the theorem and its
  first consequence (`Split.lean`).
* `contains_of_arrows_triangle`: triangle Ramsey graphs for countably many colors contain all finite
  three-colorable graphs (`Countable.lean`).
* `exists_coloring_of_treewidth_two`: graphs of treewidth at most two fail the finite premise
  (`Finite.lean`).
* `premise_of_treewidth_three`, `finite_criterion`, `exceptional_triangle_iff`: one direction of the
  finite criterion, the finite criterion (`Girth.lean`) and the classification (`Triangle.lean`). They have the girth Ramsey theorem of Reiher and Rödl as the
  explicit hypothesis `GirthRamseyTheorem`. No other result here has an unproved hypothesis.
* `exists_host_without_cycleSquare`, `exists_host_without_odd_wheel`: the examples.

## Stars (`star-reduction.md`)

* `star_host`: the theorem and the tests for cliques and finite graphs, for one host
  (`StarHost.lean`, `Stars.lean`).
* `star_clique_test`, `exists_blowup`, `star_host_of_tests`: the clique test, independent blowups,
  and the sufficient test for a finite target.
-/

/-! ## Additions -/

namespace Erdos596EdgeRamsey

open SimpleGraph Cardinal

universe u v

/-- **Iterated cones.** If the finite nonbipartite graph `X` can be forced for every infinite palette
without `K_{r+1}`, then the join of `X` and `K_s` can be forced without `K_{r+s+1}`. -/
theorem forced_join_of_not_bipartite {W : Type v} [Finite W] {X : SimpleGraph W}
    (hX : ¬ X.Colorable 2) {r : ℕ} (h : ForcedWithoutClique.{u} X (r + 1)) (s : ℕ) :
    ForcedWithoutClique.{u} (joinClique X s) (r + s + 1) := by
  induction s with
  | zero =>
    refine h.mono ⟨⟨⟨fun x => x.elim id fun i => i.elim0, ?_⟩, ?_⟩⟩ le_rfl
    · rintro (x | i) (y | j) hxy
      · exact hxy
      · exact j.elim0
      · exact i.elim0
      · exact i.elim0
    · rintro (x | i) (y | j) hxy
      · exact congrArg Sum.inl hxy
      · exact j.elim0
      · exact i.elim0
      · exact i.elim0
  | succ s ih =>
    have hs : ¬ (joinClique X s).Colorable 2 := fun hc =>
      hX (hc.of_hom (⟨Sum.inl, fun {_ _} h => h⟩ : X →g joinClique X s))
    exact (forced_cone hs ih).mono (joinClique_succ_contained X s) le_rfl

/-- In a triangle-free graph the split graph is a matching: every vertex has at most one neighbor. -/
theorem splitGraph_matching {W : Type*} {F : SimpleGraph W} (hF : F.CliqueFree 3)
    {a b c : SplitVertex F} (hb : (splitGraph F).Adj a b) (hc : (splitGraph F).Adj a c) : b = c := by
  have hlink : ∀ x, link F x = ⊥ := by
    intro x
    ext y z
    refine ⟨fun h => ?_, fun h => h.elim⟩
    classical
    exact hF {x, y.1, z.1} (is3Clique_triple_iff.2 ⟨y.2, z.2, h⟩)
  have hinj : ∀ (x : W) (y z : F.neighborSet x),
      (link F x).connectedComponentMk y = (link F x).connectedComponentMk z → y = z := by
    intro x y z h
    have h1 := ConnectedComponent.exact h
    rw [hlink x] at h1
    exact reachable_bot.1 h1
  rcases a with a | a
  · rcases b with ⟨b, B⟩ | b
    · rcases c with ⟨c, C⟩ | c
      · obtain ⟨h1, h2, h3⟩ := hb
        obtain ⟨h4, h5, h6⟩ := hc
        obtain rfl : b = c := congrArg Subtype.val (hinj _ _ _ (h2.symm.trans h5))
        exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (h3.trans h6.symm)))
      · exact hc.elim
    · exact hb.elim
  · exact hb.elim

end Erdos596EdgeRamsey
