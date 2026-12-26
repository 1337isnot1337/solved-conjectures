# Lean formalization of the connected residual graph theorem

[Lean source](../../lean/Conjectures/HararyKlaweResidualGraphs.lean), namespace `HararyKlaweResidualGraphs`.

The formalization covers the main theorem of [the written proof](PROOF.md) and the bounds for the least cutoff in [the review](REVIEW.md). It contains no `sorry` and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

A move at a vertex $`v`$ of the surviving set keeps the vertices of that set which differ from $`v`$ and are not adjacent to it. The predicate `ResidualOn G n k S` says that every sequence of fewer than $`k`$ moves in $`S`$ leaves a nonempty set and every sequence of $`k`$ moves leaves an induced copy of $`K_n`$. `IsConnectedResidual m n G` adds connectivity of the initial graph. `productGraph m n` is Mathlib's box product of the complete graphs on $`m+1`$ and $`n+m`$ vertices. These match the definitions of the prove2me goal for this result.

The 1980 paper does not say that the graphs in the recursion are nonempty. As in the review, we require it; otherwise $`K_1`$ would qualify for every $`m\ge2`$.

## Main theorem

**Lean excerpt**

```lean
theorem connected_residual_minimum (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hlarge : 2 * m * (m + 1) < n) :
    IsConnectedResidual m n (productGraph m n) ∧
    Nat.card (Fin (m + 1) × Fin (n + m)) = (m + 1) * (n + m) ∧
    ∀ (V : Type*) (G : SimpleGraph V), Finite V → IsConnectedResidual m n G →
      (m + 1) * (n + m) ≤ Nat.card V ∧
      (Nat.card V = (m + 1) * (n + m) ↔
        Nonempty (SimpleGraph.Iso G (productGraph m n)))
```

For positive $`m, n`$ with $`n \gt 2m(m+1)`$ the product is connected and residual, every finite connected residual graph has at least $`(m+1)(n+m)`$ vertices, and a graph attains this order exactly when it is isomorphic to the product. This has the same statement as the prove2me goal `Prove2MeErdosHararyKlawe.connected_residual_minimum`.

`classification` is the underlying step: a finite connected residual graph with at most $`(m+1)(n+m)`$ vertices is isomorphic to the product.

## Least cutoff

`UniqueMinimizer m n` says that every finite connected residual graph with at most $`(m+1)(n+m)`$ vertices is isomorphic to the product. `cutoffs m` is the set of $`N`$ such that this holds for every $`n \ge N`$. The graphs in `UniqueMinimizer` have vertex types in `Type`.

**Lean excerpt**

```lean
theorem cutoff_bounds (m : ℕ) (hm : 0 < m) :
    ∃ P, IsLeast (cutoffs m) P ∧ 1 + max (2 * (m + 1)) ((m ^ 2 + 1) / 2) ≤ P ∧
      P ≤ 2 * m * (m + 1) + 1

theorem cutoff_one : IsLeast (cutoffs 1) 5
```

The lower bound uses two families.

- `tie`: for every $`m \ge 1`$ there is a connected residual graph with $`n = 2(m+1)`$ and the order of the product which is not isomorphic to it. It replaces each vertex of Example 3 of Erdős, Harary and Klawe by a clique of order $`m+1`$. The paper states without proof that Example 3 is $`m`$-$`K_2`$-residual; `example3_res` proves it, by induction on the graph with three vertices added at each step.
- `quadratic`: for $`m \ge 2`$ and $`n \ge 2`$ there is a connected $`m`$-$`K_n`$-residual graph of order $`4n+(m-1)(n+1)`$ which is not isomorphic to the product. The bound `lower_cutoff` takes $`n = \lfloor (m^2+1)/2 \rfloor`$ when $`m \ge 5`$. There $`n`$ exceeds $`2(m+1)`$ and the order is at most that of the product.

Both proofs of non-isomorphism use two adjacent vertices with the same other neighbors, which the product does not have. The review argues instead from non-regularity and, for $`m = 1`$, from a 5-cycle in the complement.

## Why exact clique sizes are needed

`marked_cliques` treats $`m+1`$ cliques of order $`n+1`$ with one vertex of each marked and the marked vertices joined, for $`n \ge 1`$. It is connected, every independent set of fewer than $`m`$ vertices leaves a vertex, and every independent set of $`m`$ vertices leaves a clique of order at least $`n`$. It has $`(m+1)(n+1)`$ vertices, which is fewer than $`(m+1)(n+m)`$ when $`m \ge 2`$. `marked_cliques` states these three properties in terms of independent sets; the vertex count is that of the type `Fin (m + 1) × Fin (n + 1)`. `marked_exact` shows that the number of survivors is exactly $`n`$ or $`n+1`$, and `marked_small` gives the order comparison.

## Further statements

- `conjecture_two`: for $`n>2m(m+1)`$ there is a unique smallest connected $`m`$-$`K_n`$-residual graph, without naming it.
- `uniqueAlone_le`: the least cutoff for uniqueness alone is at most $`P(m)`$.
- `cutoff_quadratic`: $`m^2\le 2P(m)`$ and $`P(m)\le 5m^2`$.
- `productGraph_degree` and `UniqueMinimizer.all_universes`: the product is regular of degree $`n+2m-1`$, and restricting vertex types to `Type` loses nothing.

## Relation to the written proof

The structure is that of the written proof: recovering the rows, the two-row count, constant degrees into short rows, the equation for two short rows with a common neighbor, the payment of deficient components by distinct long rows, and the column matching. The random choice in bound (2) is replaced by a deterministic averaging induction.

## Not covered

- The alternative derivation of the row partition from the hypergraph theorem of Liu, Ren and Wang, mentioned in the review.
- The survey of earlier literature and the remarks on conventions for the empty graph.
- The exact value of either least cutoff for $`m\ge2`$, which the written pages do not claim.

The written pages make no priority claim: Liao, Long and Li announced the large-$`n`$ conclusion in 2012, and the review found no published proof for general $`m`$.
