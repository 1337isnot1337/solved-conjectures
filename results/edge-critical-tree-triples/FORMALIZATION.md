# Lean formalization of the results on edge-critical tree triples

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3829) contributed the Lean formalization with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

The Lean development covers the theorems of all three written files, [PROOF.md](PROOF.md), [EXACT.md](EXACT.md) and [STABILITY.md](STABILITY.md). It has no unproved hypotheses and assumes no published theorem. The thresholds hidden in "for all large $`n`$" are existential and not computed.

- [Main module](../../lean/Conjectures/EdgeCriticalTreeTriples.lean)
- [Definitions](../../lean/Conjectures/EdgeCriticalTreeTriples/Defs.lean)

All names below live in the namespace `EdgeCriticalTreeTriples`.

## What the definitions model

- `expansionEdge` and `ContainsExpansion` describe the triple expansion $`T^3`$. Its vertex set is the disjoint sum of the vertices and the edges of $`T`$, so every edge has its own new vertex. A copy in a triple system is an injection of this vertex set that sends every triple of the expansion to a member of the system.
- `ExpansionFree T H` says that all members of the finite set system `H` have three elements and that `H` contains no copy of $`T^3`$. `exTriples n T` is the maximum of the number of members over all such systems on `Fin n`.
- `triangleExpansion` is the graph $`T^\triangle`$. `exTriangles n T` is the maximum number of triangles in a graph on `Fin n` without a subgraph isomorphic to $`T^\triangle`$. `isContained_triangleExpansion_iff` proves that a graph contains $`T^\triangle`$ exactly when its triangles contain a copy of $`T^3`$.
- $`\tau`$ is `SimpleGraph.vertexCoverNum` from Mathlib. `crosscutNum` is $`\sigma`$, the minimum of $`\lvert I\rvert+e(T-I)`$ over independent sets, and `indepCoverNum` is the minimum size of an independent cover. `IsCriticalEdge T e` says that `e` is an edge whose deletion lowers $`\sigma`$.
- `doubleBroom` is the tree on 14 vertices formed by a path with three edges and five further leaves at each end.

## The counterexample (PROOF.md)

[Source](../../lean/Conjectures/EdgeCriticalTreeTriples/Example.lean)

- `vertexCoverNum_doubleBroom`, `crosscutNum_doubleBroom` and `crosscutNum_doubleBroom_deleteEdges` give $`\tau=\sigma=3`$ and the value 2 after deletion of the middle edge. `indepCoverNum_doubleBroom` gives independent cover number 7.
- `linearExample_free` and `card_linearExample` prove that the construction is free of the expansion and count its triples.
- `exTriples_doubleBroom_lower` is the theorem, for every $`n\ge21`$.
- `edgeCritical_question_false` combines these facts: the value proposed in the question is exceeded for every $`n\ge21`$.

**Lean excerpt**

```lean
theorem exTriples_doubleBroom_lower (n : ℕ) (hn : 21 ≤ n) :
    n.choose 3 - (n - 2).choose 3 + 3 * (n - 20) ≤ exTriples n doubleBroom
```

## The exact maximum (EXACT.md)

[Source](../../lean/Conjectures/EdgeCriticalTreeTriples/Exact.lean)

`exTriples_doubleBroom_eq` states that there is an $`n_0`$ such that for every $`n\ge n_0`$ three things hold.

- The maximum is $`n^2-41`$.
- A system is free of the expansion and has $`n^2-41`$ triples exactly when it is `exactSystem W Y g` for a partition of the vertices into a pair `W`, a set `Y` and nine points listed by `g`. This is the construction of Section 1 of the written proof.
- Any two extremal systems are carried to each other by a permutation of the vertices.

The lower bound `exTriples_doubleBroom_ge` holds for every $`n\ge11`$. `exTriples_doubleBroom_excess` states that for all large $`n`$ the maximum exceeds the value proposed in the question by exactly $`4n-45`$. The edge bound of Section 3, at most 22 edges when all degrees are at most five and no five edges are pairwise disjoint, is `card_edges_le_twentytwo`. Its proof uses maximum matchings directly instead of the Tutte–Berge formula. The proof of the exact maximum uses the weaker bound `degree_sum_bound` in its place.

## Stability and eventual formulas (STABILITY.md)

In this section $`T`$ is a finite tree with $`\tau=\sigma=t+1`$ and $`t\ge1`$. The asymptotic statements are written with tolerances: for every $`\varepsilon`$ there are $`\delta`$ and $`n_0`$ that work for all systems or graphs on at least $`n_0`$ vertices.

- `repeated_forest` is the repeated forest lemma, for the largest size $`i`$ of an independent set attaining $`\sigma`$. For every degree bound and every $`\delta`$ there is an $`s_0`$ such that the total excess is at most $`\delta mN`$ whenever $`m,N\ge s_0`$. [Source](../../lean/Conjectures/EdgeCriticalTreeTriples/ForestLemma.lean)
- `shadow_bound` is the bound of Section 3 with its near-equality statement. The shadow is counted in ordered pairs. The labels are attached to vertices, which expresses that the supports of different labels are disjoint.
- `triple_stability` is the first stability statement. A set of $`t`$ vertices meets all but $`\varepsilon n^2`$ triples, and each of its members has degree within $`\varepsilon n^2`$ of $`n^2/2`$. [Source](../../lean/Conjectures/EdgeCriticalTreeTriples/Stability.lean)
- `triangle_stability` is the second one. Each vertex of $`W`$ has degree at least $`(1-\varepsilon)n`$. The graph $`G-W`$ has $`n^2/4`$ edges up to $`\varepsilon n^2`$, at most $`\varepsilon n^2`$ triangles, and a bipartite subgraph missing at most $`\varepsilon n^2`$ of its edges. In Lean, `away G W` keeps the vertex set and removes the edges that meet $`W`$. [Source](../../lean/Conjectures/EdgeCriticalTreeTriples/TriangleStability.lean)
- `triangle_stability_zero_false` proves the remark that this statement fails at $`t=0`$, with a single edge as the tree and empty graphs.

If $`T`$ also has a critical edge, the extremal theorem holds for all sufficiently large $`n`$, with real constants depending only on $`T`$:

```math
\mathop{\mathrm{ex}}(n,T^3)=\tfrac t2n^2+\alpha n+\beta,\qquad
\mathop{\mathrm{ex}}(n,K_3,T^\triangle)=\tfrac t4n^2+\gamma n+\eta_{n\bmod 2}.
```

- `exTriples_formula` and `exTriangles_formula` are the two formulas. [Triples](../../lean/Conjectures/EdgeCriticalTreeTriples/Formula.lean), [triangles](../../lean/Conjectures/EdgeCriticalTreeTriples/GraphFormula.lean)
- `exists_template` and `exists_graph_template` give the finite template description: the maximum is the value of one of finitely many parameter choices, and each choice gives a lower bound for all sizes.
- `coverTriples_le` and `coverTriangles_le` prove that the cover constructions are admissible, and `card_joinGraph_balanced` counts the triangles of the second one. `exTriples_sub_cover` and `exTriangles_sub_cover` prove that both extremal numbers exceed these constructions by $`O_T(n)`$ at most. [Source](../../lean/Conjectures/EdgeCriticalTreeTriples/Covers.lean)
- `graphExample_free`, `card_graphExample_balanced` and `graphExample_excess` treat the graph of Section 7 for the double broom, with the exact number of triangles and the exact excess $`15\lfloor(n-8)/2\rfloor-6n+44`$ over the cover construction, for $`n\ge8`$. `linear_excess_doubleBroom` proves for $`n\ge21`$ that both differences are at least linear for this tree, namely at least $`3(n-20)`$ and $`(3n-47)/2`$. `linear_order_doubleBroom` adds the linear upper bounds for all large $`n`$. [Source](../../lean/Conjectures/EdgeCriticalTreeTriples/GraphExample.lean)

**Lean excerpt**

```lean
theorem exTriangles_formula (hT : T.IsTree) (ht : 1 ≤ t) (hτ : T.vertexCoverNum = (t + 1 : ℕ))
    (hσ : crosscutNum T = (t + 1 : ℕ)) (he : ∃ e, IsCriticalEdge T e) :
    ∃ c b₀ b₁ : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      (exTriangles n T : ℝ) = t / 4 * (n : ℝ) ^ 2 + c * n + if Even n then b₀ else b₁
```

## Scope

- Some steps inside the written proofs are organized differently in Lean, so not every intermediate estimate appears as a separate statement. In particular the exact maximum replaces Section 2 of EXACT.md by `exists_dominating_set`, the general structure theorem from which `triple_stability` is also derived.
- STABILITY.md quotes exact formulas of Liu, Song and Yuan for the case in which $`\sigma`$ equals the independent cover number. Those sharper published values are neither used nor formalized. The two formulas above include that case, without identifying the constants.
