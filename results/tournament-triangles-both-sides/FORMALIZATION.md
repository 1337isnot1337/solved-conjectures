# Lean formalization: cyclic triangles on both sides of a vertex

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3343) with Claude Sonnet 5.6.

Source: [`TournamentTrianglesBothSides.lean`](../../lean/Conjectures/TournamentTrianglesBothSides.lean), namespace `TournamentTrianglesBothSides`. It formalizes [the written proof](PROOF.md): the theorem, Lemmas 1 to 3, property (R), (P1), (P2), the three classes (inside the proof of `three_classes`) and the eight-vertex example. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Main statements

**Lean excerpt**

```lean
theorem three_colorable [Finite V] (ht : IsTournament r)
    (h : ∀ v, TransitiveSet r {u | r v u} ∨ TransitiveSet r {u | r u v}) : Colorable r 3

theorem exists_vertex_both_sides [Finite V] (ht : IsTournament r) (h : 4 ≤ chi r) :
    ∃ v, HasCyclicTriangle r {u | r v u} ∧ HasCyclicTriangle r {u | r u v}

theorem isLeast_four :
    IsLeast {d : ℕ | ∀ (W : Type) [Finite W] (s : W → W → Prop), IsTournament s → d ≤ chi s →
      ∃ v, HasCyclicTriangle s {u | s v u} ∧ HasCyclicTriangle s {u | s u v}} 4
```

- `three_colorable`: if every vertex of a finite tournament has a transitive out-neighborhood or a transitive in-neighborhood, the vertices split into three transitive sets.
- `exists_vertex_both_sides`: if $`\chi(T)\ge4`$, some vertex has a cyclic triangle among its out-neighbors and one among its in-neighbors. `exists_vertex_of_not_colorable` is the same statement with the hypothesis that there is no partition into three transitive sets.
- `isLeast_four`: four is the least $`d`$ such that $`\chi(T)\ge d`$ forces such a vertex in every finite tournament. The tournaments range over vertex types in `Type`.

## Definitions

- `IsTournament r`: the relation `r u v` (the arc from `u` to `v`) is asymmetric, so it has no loops, and holds in at least one direction between any two distinct vertices.
- `TransitiveSet r S`: `S` contains no cyclic triangle. `HasCyclicTriangle r S` is its negation (`not_hasCyclicTriangle_iff`).
- `Colorable r k`: there is a map from the vertices to `Fin k` with every fiber transitive. `chi r` is the infimum of such `k`; `colorable_chi` shows that it is attained for a finite tournament.
- `Strong r S`: any vertex of `S` reaches any other by a directed path inside `S`.
- `Cyc pos a b c`: `b` is met strictly between `a` and `c` going forward in the cyclic order given by the positions `pos : V → ℕ`. `seg pos S u w` is the segment $`[u,w]`$.
- `IsRound r S pos`: `pos` is injective on `S`; every vertex of `S` has an out-neighbor and an in-neighbor in `S`; and for every arc from `u` to `w` in `S`, each `z` in `S` strictly between them has arcs from `u` to `z` and from `z` to `w`. This says that the out-neighbors of a vertex immediately follow it and its in-neighbors immediately precede it.
- `Succ r S d c`: `c` comes immediately after `d`, stated as: `c` is the first vertex of the out-neighborhood of `d` in `S`.

## Correspondence with the written proof

| Written | Lean |
| --- | --- |
| Lemma 1 | `lemma1` |
| The bound $`\chi(D)\le2`$ and the two transitive sets after Lemma 1 | `colorable_two_of_out_transitive`, `lemma1_two_classes` |
| Lemma 2 | `lemma2` (the order can be started at any chosen vertex) |
| Property (R) | `round_R` |
| (P1), (P2) | `P1`, `P2` |
| Lemma 3, part 1 | `lemma3_out_convex`, `lemma3_out_segment` |
| Lemma 3, part 2 | `lemma3_subset` |
| Lemma 3, part 3 | `lemma3_in_convex`, `lemma3_in_segment` |
| Section 2 | `three_colorable` |
| Section 3 | `three_classes` |
| Section 4 | `exampleArc`, `example_isTournament`, `example_one_side`, `example_not_two_colorable`, `example_chi`, `example_no_vertex`, `isLeast_four` |

The lemmas assume the facts about the two sides that their proofs use, not the whole setting of Section 2. The formal proof of Section 3 follows the written one, with two changes of bookkeeping: consecutive vertices are described by `Succ`, and the walk along $`G'`$ is an induction on positions.

## Further statements

- `lemma3_out_segment_mem`, `lemma3_in_segment_mem`: the segments of Lemma 3 with their endpoints in the set.
- `transitiveSet_iff_exists_order`: a set is transitive exactly when it has an order in which all arcs go forward.
- `exists_vertex_two_le_chi`: some vertex has both neighbourhoods of chromatic number at least two.

## Not covered

The script `check.py` and the computer runs described in [the review](REVIEW.md) are not formalized; the proof does not depend on them. The example is checked in Lean by kernel `decide`. Results of other papers quoted on the landing page, such as the general theorem of Nguyen, Scott and Seymour, are not formalized.
