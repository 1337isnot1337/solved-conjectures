# Lean formalization of the induced-tree transition

The theorem of the [written proof](PROOF.md) is formalized in Lean 4 in
[`ErdosSaksSosInducedTrees.lean`](../../lean/Conjectures/ErdosSaksSosInducedTrees.lean): both the limit and the two-sided estimate. No result from the literature is taken as a hypothesis. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

All names are in the namespace `ErdosSaksSosInducedTrees`. Graphs are Mathlib `SimpleGraph (Fin n)`, and an induced tree is a vertex set $`S`$ with `(G.induce S).IsTree`.

- `logLogTwo n` is $`L=\log_2\log_2 n`$.
- `IsExcessGraph r G` says that $`G`$ is connected, has $`n-1+r`$ edges, $`n\ge1`$ and $`0\le r\le\binom{n-1}{2}`$.
- `IsMinimaxOrder n r k` says that every such graph has an induced tree on at least $`k`$ vertices, and that some such graph has no induced tree on more than $`k`$ vertices. So $`k=f(n,r)`$. `IsMinimaxOrder.unique` shows that at most one $`k`$ qualifies.

These repeat the definitions of the [mission goal](../../integrations/prove2me/missions/erdos-saks-sos-induced-tree-excess/goal.lean). The limit theorem has the same statement as that goal.

## Main theorems

**Lean excerpt**

```lean
theorem sharp_induced_tree_limit (c : ℝ) (hc : 0 < c) (ρ : ℕ → ℤ)
    (hρ : Filter.Tendsto (fun n : ℕ => (ρ n : ℝ) * logLogTwo n / (n : ℝ))
      Filter.atTop (nhds c)) :
    ∃ f : ℕ → ℕ,
      (∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → IsMinimaxOrder n (ρ n) (f n)) ∧
      Filter.Tendsto (fun n : ℕ => (f n : ℝ) / logLogTwo n)
        Filter.atTop (nhds (2 + 2 / c))
```

**Lean excerpt**

```lean
theorem sharp_induced_tree_bounds (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℤ,
      a ≤ r * logLogTwo n / n → r * logLogTwo n / n ≤ b →
      ∃ k : ℕ, IsMinimaxOrder n r k ∧
        2 * logLogTwo n + 2 * n / r
          - C * (1 + Real.logb 2 (Real.logb 2 (logLogTwo n))) ≤ k ∧
        (k : ℝ) ≤ 2 * logLogTwo n + 2 * n / r + 2 * Real.logb 2 (logLogTwo n) + C
```

In words: for $`0\lt a`$, any $`b`$, all large $`n`$ and every integer $`r`$ with $`a\le rL/n\le b`$,

```math
2L+\frac{2n}{r}-C\,(1+\log_2\log_2 L)\le f(n,r)\le 2L+\frac{2n}{r}+2\log_2 L+C.
```

The constant $`C`$ is chosen before $`n`$ and $`r`$. How large $`n`$ must be depends on $`a`$ and $`b`$.

## Ingredients

- `exists_induced_path_of_radius`: Fan Chung's theorem. A finite connected graph in which every vertex has some vertex at distance at least $`r`$ has an induced path on $`2r-1`$ vertices.
- `exists_indep`, `layer_sq_le`, `exists_long_path`: the independent-set bound, the bound on consecutive distance layers and the resulting long induced path.
- `core_decomp`: a connected vertex set splits into induced trees rooted on its 2-core.
- `card_le_excess_mul`: the repeated deletion of the smaller end tree.
- `lineG`, `lineG_tree_card`, `card_edges_lineG`, `exists_levels`: the upper construction.

## Differences from the written proof

The upper construction is still the line graph of a layered tree, but the tree is described by the number of nodes at each depth, with node $`j`$ of one depth attached to node $`j \bmod w`$ of the previous depth of size $`w`$.

- The doubly exponential part has depth sizes that are powers of two, $`2^{M-(2^i+i-1)}`$ counted from the bottom (with truncated subtraction), where $`2^M`$ is the largest power of two not exceeding $`\lfloor r/L\rfloor`$. It replaces the branching sequence of the written proof.
- The binary splits and the path extensions are added a whole depth at a time.
- To bound induced trees, the proof shows that an induced tree of this line graph has at most two vertices at each depth. It does not pass through the statement that such a tree is a path.

## Compiling

From the `lean` directory, run `lake build Conjectures.ErdosSaksSosInducedTrees`.

## Further claims of the written pages

| Lean theorem | Statement |
|---|---|
| `levelTree_isTree`, `lineG_iso_lineGraph` | the graph of the upper construction is the line graph of a layered tree |
| `lineGraph_induced_tree_degree` | an induced tree in a line graph has maximum degree at most two |
| `limit_of_any` | the limit holds for every choice of minimal orders |
| `example_four` | at excess $`\lceil n/L\rceil`$ the coefficient is four |

The general formula for the excess of the line graph of a tree and the equality of $`t(L(T))`$ with the diameter of $`T`$ are not formalized. The construction used here does not need them.

