# Lean formalization of the universal graph theorem for list colouring

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3771) with Claude Opus 5.6.

The main theorem of the written proof and the claims of its two remarks are proved in Lean, with no published theorem assumed as a hypothesis. The list size in the remark on larger lists differs, as explained below. The [main module](../../lean/Conjectures/ListColourUniversal.lean) contains the final statements.

## Statements

**Lean excerpt**

```lean
theorem hasUniversalGraph_iff (d : ℕ) : HasUniversalGraph d ↔ d ≤ 2

theorem not_contains_bounded_degree {d : ℕ} (hd : 3 ≤ d) {V : Type} [Countable V]
    (U : SimpleGraph V) (hU : Choosable U d) :
    ∃ (W : Type) (_ : Countable W) (G : SimpleGraph W), Choosable G d ∧
      (∀ v, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ d + 2) ∧ ¬ G ⊑ U

theorem exists_larger_lists (d : ℕ) : ∃ (k : ℕ) (U : SimpleGraph ℕ), Choosable U k ∧
    ∀ (W : Type*) [Countable W] (G : SimpleGraph W), Choosable G d → G ⊑ U
```

All names are in the namespace `ListColourUniversal`.

- `hasUniversalGraph_iff`: the class of finite or countably infinite $`d`$-list-colourable graphs has a universal graph if and only if $`d\le2`$. The case $`d=0`$, which the question excludes, is included; there the universal graph has no vertices.
- `not_contains_bounded_degree`: for $`d\ge3`$ and every countable $`d`$-choosable graph $`U`$ there is a countable $`d`$-choosable graph of maximum degree at most $`d+2`$ that $`U`$ does not contain.
- `exists_larger_lists`: for every $`d`$ there are a number $`k`$ and a countable $`k`$-choosable graph that contains all countable $`d`$-choosable graphs. By `exists_larger_lists_lt` one can take $`k\gt d`$, and `lt_of_contains_choosable` shows that this is necessary for $`d\ge3`$.

## Definitions

The definitions are in the [basic module](../../lean/Conjectures/ListColourUniversal/Basic.lean).

- `Choosable G d`: for every assignment of a list of exactly $`d`$ colours to each vertex there is a proper colouring (Mathlib's `SimpleGraph.Coloring`) that takes every colour from its list. The colours are natural numbers. `Choosable.of_colours` shows that on a countable graph this gives colourings from lists in any other set of colours as well.
- `IsUniversal U d`: `U` is $`d`$-choosable and contains every finite or countably infinite $`d`$-choosable graph.
- `HasUniversalGraph d`: some finite or countably infinite graph is universal.
- Containment is Mathlib's `G ⊑ U`: `U` has a subgraph isomorphic to `G`, which need not be induced, as in the source of the question.

## Correspondence with the written proof

| Written proof | Lean | Module |
| --- | --- | --- |
| Compactness | `choosable_iff_finite` | [Basic](../../lean/Conjectures/ListColourUniversal/Basic.lean) |
| Lemma 1 | `roundGraph_choosable` | [Rounds](../../lean/Conjectures/ListColourUniversal/Rounds.lean) |
| Lemma 2 | `exists_attached_const` | [Attached](../../lean/Conjectures/ListColourUniversal/Attached.lean) |
| Alon's theorem | `exists_degenerate`, `alon_choice_number` | [Sparse](../../lean/Conjectures/ListColourUniversal/Sparse.lean), [main module](../../lean/Conjectures/ListColourUniversal.lean) |
| Lemma 3 | `exists_groupings_const` | [Groupings](../../lean/Conjectures/ListColourUniversal/Groupings.lean) |
| Section 3 | `exists_roundGraph_not_isContained`, `not_hasUniversalGraph` | [Negative](../../lean/Conjectures/ListColourUniversal/Negative.lean), [main module](../../lean/Conjectures/ListColourUniversal.lean) |
| Section 4 | `bot_isUniversal`, `twoGraph_isUniversal` | [Two](../../lean/Conjectures/ListColourUniversal/Two.lean), [main module](../../lean/Conjectures/ListColourUniversal.lean) |
| Section 5, larger lists | `exists_larger_lists` | [Larger](../../lean/Conjectures/ListColourUniversal/Larger.lean) |
| Section 5, small degrees | `roundGraph_degree`, `not_contains_bounded_degree` | [Rounds](../../lean/Conjectures/ListColourUniversal/Rounds.lean), [main module](../../lean/Conjectures/ListColourUniversal.lean) |

## Differences from the written proof

- **Starting graph.** The Lean graphs $`G_y`$ start with two rounds of disjoint cliques $`K_d`$ instead of the graph $`J_0`$ without edges. The later rounds are the same.
- **No probability theory.** The bijections are not random. All positions of the first two rounds in $`U`$ get positive weights with a finite sum, and each bijection is chosen such that the weighted number of copies is at most half of the previous one. This is the same averaging argument.
- **Lemma 3.** The cliques and their neighbours are counted directly, without the partitions of the image. The bound has the same form $`r!\,C^m`$.
- **Two colours.** The classification of the 2-choosable graphs by Erdős, Rubin and Taylor is neither proved nor assumed. The Lean graph for $`d=2`$ consists of countably many copies of $`R^*`$ for all finite 2-choosable graphs $`R`$, not only for the cores in the classification. It is enough to show that every connected 2-choosable graph arises from a finite graph by attaching trees. For this, [Gadgets](../../lean/Conjectures/ListColourUniversal/Gadgets.lean) shows that three kinds of graphs are not 2-choosable, and [Excess](../../lean/Conjectures/ListColourUniversal/Excess.lean) derives a bound for the number of edges.
- **Larger lists.** The number $`k`$ is $`(D+1)^2+D+1`$, where $`D`$ is the constant from Alon's theorem. The written remark gets the smaller number $`D+1`$ from a published universal graph for the class of all graphs whose finite subgraphs are $`D`$-degenerate. That published result and the number $`D+1`$ are not formalized. Put $`D'=(D+1)^2+D`$. By `exists_degenerate_larger_lists` the $`d`$-choosable graphs and the Lean graph are $`D'`$-degenerate, and the Lean graph is $`(D'+1)`$-choosable. It is not shown to contain all $`D'`$-degenerate graphs.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
