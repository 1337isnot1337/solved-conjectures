# Lean formalization of the prescribed-parity theorem

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean proof with Claude Opus 5.6 in [#4033](https://github.com/1337isnot1337/solved-conjectures/pull/4033). The formalization adapts [Jayden’s parity-free proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/chen-parity-free-exact-one-marker.lean).

The [Lean module](../../lean/Conjectures/ChenPrescribedParityMarker.lean) and its submodules prove the theorem of the [written proof](PROOF.md), its cycle form, the [signed extension](SIGNED-EXTENSION.md), the [necessity of congestion two](WHY-CONGESTION-TWO.md) and the [lower bound for the cover](COVER-LOWER-BOUND.md). No published theorem is assumed.

## Definitions

Graphs are Mathlib's `SimpleGraph` on a finite type `V`. A demand family is an injection `d : ι × Bool ↪ V`. The demand `i` joins `d (i, false)` and `d (i, true)`, so all terminals are distinct.

- `Eligible G d even i p`: the walk `p` between the terminals of `i` is a simple path, and its length is even exactly when `even i = true`.
- `Packing G d even t k`: there are eligible paths for `t` different demands such that every vertex lies on at most `k` of them.
- `Covers G d even S`: the finite set `S` meets every eligible path of every demand.
- `MarkerCycle H d even i c`: the closed walk `c` is a cycle, it uses the marker edge of `i` and no other marker edge, and its length has the parity prescribed for `i`. Chen prescribes the parity of the part of the cycle outside the marker. That part is one edge shorter than the cycle, so this is the same condition with the opposite parity. All parities are allowed, so the theorem covers both conventions.

## Main theorem

**Lean excerpt**

```lean
theorem parity_packing_or_cover (t : ℕ) : ∃ bound : ℕ, ∀ (V ι : Type) [Fintype V]
    (G : SimpleGraph V) (d : ι × Bool ↪ V) (even : ι → Bool),
    Packing G d even t 2 ∨ ∃ S : Finset V, S.card ≤ bound ∧ Covers G d even S
```

The bound depends only on `t`. It does not depend on the graph, the number of demands or the parities. The Lean proof gives no explicit value.

- `marker_packing_or_cover` is the cycle form. The marker edges are disjoint edges of a graph `H`, and the paths are replaced by cycles through exactly one marker.
- `parity_free_packing_or_cover` is the same statement for all simple paths between the terminals.
- `signed_packing_or_cover` is the extension in the signed note. Every edge has a bit, a demand prescribes the sum of the bits on its path modulo two, and different demands may share terminals. The set of demands is finite.
- `Mission.parity_packing_or_cover` is the [formalization goal](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/chen-prescribed-parity-exact-one-marker/goal.lean) of this repository, with its definitions copied into `Mission.lean`.

## Congestion two is necessary

`SubGrid n` is the grid with `n` rows and `n + 2` columns in which every edge is subdivided once. The left end of each row is paired with the right end of the row in the reversed position.

- `subdivided_grid`: if all demands ask for even paths, then eligible paths for different demands always have a common vertex, and every set `S` that meets all eligible paths satisfies `n ≤ 2 * S.card`. The two terminals of a demand are not adjacent.
- `plain_grid`: in the grid without subdivision, any two walks for different demands have a common vertex, and every set that meets all simple paths for the demands has at least `n / 2` vertices.
- `subdivided_grid_no_packing`: there are no two eligible paths for different demands with at most one path through each vertex.
- `congestion_one_fails`: for every number `bound` there is a graph with even demands that has no two vertex-disjoint eligible paths for different demands and no cover with at most `bound` vertices.
- `marker_congestion_one_fails`: the same for cycles of odd length through exactly one marker.

The crossing of the paths in the grid is proved by a parity count, without a theorem on planar curves.

## The cover bound is at least of order t log t

For a graph `H`, the graph `OddGraph H` has two private leaves for each edge of `H`, one for each end of the edge. The demand for the edge asks for an even path between the two leaves. In Lean the leaves are attached by paths of length two. In the written note they are attached by single edges. This does not change the parities.

- `covers_iff_meets_odd_cycles`: there is a cover of the demands with at most `k` vertices exactly if at most `k` vertices of `H` meet all odd cycles of `H`.
- `packing_bound`: if all cycles of `H` have length at least `g`, then `t` eligible paths with at most two through each vertex satisfy `t * g ≤ 2 * Fintype.card V`. Demands may be repeated.
- `cover_lower_bound`: there are a constant $`c\gt 0`$ and a number $`t_0`$ such that for every $`t\ge t_0`$ there is a graph with even demands between private leaves, without `t` eligible paths of congestion at most two, in which every cover has at least $`c\,t\log t`$ vertices.
- `bound_lower_bound`: every function $`f`$ that can serve as the bound for even demands satisfies $`f(t)\ge c\,t\log t`$ for all $`t\ge t_0`$.

The random graph with edge probability $`100/n`$ is treated by counting functions on the pairs of vertices, with lemmas from the module `FoxWigdersonRemovalThresholds.RandomGraph` of this repository. The constants differ from those in the note.

## How the Lean proof differs from the written proof

The written proof uses the structure theorem of Huynh, Joos and Wollan, the theorem that a tangle gives a wall, and theorems of Marx and Wollan and of Marx, Seymour and Wollan. The Lean proof uses none of them.

1. A counterexample gives a haven whose values contain all eligible paths (`parity_sets`).
2. If no `t` demands have independent terminals in the haven, a sunflower argument gives disjoint eligible paths (`parity_sunflower`).
3. Otherwise a maximum cut of a large mesh gives a two-colouring that keeps a large mesh (`colour_haven`). A theorem of Gallai type, proved from Tutte's theorem, gives many disjoint paths between rows that do not fit the colouring, or a bounded set that meets all of them (`odd_paths`).
4. In the first case these paths serve as parity switches in a routing (`free_case`). In the second case the parity-free theorem finishes the proof (`hitting_case`).

The routing lemmas in the notes on odd bricks, odd cliques and odd handles, and the tangle statements in the note on free terminals, are steps of the written proof that this argument does not need. They are not formalized as separate statements. The script `verify_annulus.py` is not covered either.

The modules `Conn`, `Haven`, `Minor` and `Free` are ported from Jaaaayden's Lean proof of the parity-free theorem in this repository, under the Apache License 2.0. The sunflower argument and the induction in `Parity` are adapted from the same proof.

## Checks

All declarations are proved without `sorry`. The theorems named above in the main, congestion and lower-bound sections depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
