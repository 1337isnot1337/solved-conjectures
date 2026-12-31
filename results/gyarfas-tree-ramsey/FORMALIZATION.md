# Lean formalization: tree chromatic Ramsey numbers

Module: [`lean/Conjectures/TreeChromaticRamsey.lean`](../../lean/Conjectures/TreeChromaticRamsey.lean). Namespace: `TreeChromaticRamsey`.

## What is proved

`exists_weak_coloring` proves the theorem of the [written proof](PROOF.md). Let `T` be a hypertree with `k ≥ 2` edges of size `r ≥ 2`, each with at most `b ≥ 1` vertices shared with other edges. Let a finite `r`-uniform hypergraph carry `t` edge labels and contain no copy of `T` in one label. Then it has a vertex coloring with `1 + 32 * t * b ^ 2 * k ^ 3` colors in which no edge has all its vertices the same color.

## How the hypertree is stated

`Tree W k r` lists `k` edges of size `r` which cover the vertex set `W`. Each edge after the first meets the union of the earlier ones in exactly one vertex. This is an ordering of the edges of a hypergraph whose incidence graph is a tree. The module does not prove that equivalence.

A copy of `T` is an injective vertex map sending every edge of `T` to an edge of the host, all with the same label.

## Not formalized

- The notation `χ(T,t) ≤ 2 + 32 t b² k³` as a statement about the Ramsey number.
- The corollary `2 + 32 t k⁵`, which uses `b ≤ k - 1`.
- The [bounded-depth theorem](HEIGHT.md).

## Differences from the written proof

- The excluded colors and the pair requests are not separate state. Both are read off the stored records and the present coloring. A color which is heavy in a full list is therefore excluded as soon as it becomes heavy.
- The charge transfers of the coloring lemma are one growing set of arcs in which every vertex has equal indegree and outdegree.
- Edges are processed until every edge with at most `b` uncolored vertices is safe. No set of processed edges is kept.
- A record holds a probability distribution on vertex maps together with their color and vertex tokens.
- For edges of size at most `b`, the auxiliary graph argument of Section 7 uses at most `k r` arcs from a vertex in one label.

## Existing Lean search

On 31 December 2026 we searched every branch of this repository. We found no Lean for this result. `GyarfasOneIntersection.lean` concerns a different question of the same paper.

## Checks

The module builds under the pinned toolchain. The targeted gate reports only `propext`, `Classical.choice` and `Quot.sound` and replays the module in the kernel. No independent review.

## Credit

The mathematics is by OpenAI Codex under the direction of Cinna Davis. The question is due to Gyárfás, Riasanovsky and Sherman-Bennett. The argument for small edges uses work of Bohman, Frieze and Mubayi. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this formalization with Claude.
