# Lean formalization of the bilevel subgraph results

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3292) with Claude Sonnet 5.6.

The module is `ErdosMoserBilevelSubgraphs`, and all names below lie in that namespace. [Root Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/ErdosMoserBilevelSubgraphs.lean). Theorems 1, 2 and 3 of the written proof are formalized. Theorem 4 is partially formalized. The proof covers the two main packing procedures and their guarantees. The final selection of a prescribed size is existential, and the running-time argument remains written.

## Definitions

- `HasBilevelSize G k`: there are pairwise disjoint vertex sets, grouped in pairs with all cross edges present, whose products of sizes add to `k`. It is the same definition as in the [mission statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/Definitions/Def_Prove2MeErdosMoserBilevelSubgraphs.lean).
- `initialInterval G` is $`a(G)`$ and `maxSize G` is $`b(G)`$. `sMinus m`, `sCommon m` and `sPlus m` are $`s_-(m)`$, $`s(m)`$ and $`s_+(m)`$, over all graphs with `m` edges on `Fin n` for every `n`. `sMinusOn (n, m)`, `sCommonOn (n, m)` and `sPlusOn (n, m)` fix the number of vertices.
- `cst` is $`c=\mathrm e/\sqrt2`$, and `adjCount G A B` counts ordered adjacent pairs in $`A\times B`$.
- `densityFilter p` is the limit $`n\to\infty`$, $`2m/n^2\to p`$ on pairs `(n, m)`, and `Fdens p` is $`F(p)`$.

## Theorem 1

`theorem_one`: there are positive constants $`C_1,C_2`$ such that for all large `m`,

```math
cX(h-2\log h-C_1)\le s_-(m)\le s(m)\le s_+(m)\le cX(h-\log h+C_2),
```

with $`X=\sqrt m`$ and $`h=\log X`$. The two sides over individual graphs are `lower_bound` (all finite graphs) and `upper_bound`.

`sharp_bilevel_bounds` is the deficit form and has the statement of the [mission goal](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/erdos-moser-bilevel-subgraphs/goal.lean). The mission files are unchanged.

`four_cycle`: the four-cycle has a packing with four edges and none with three. `four_cycle_sizes` gives the full set of attainable sizes, $`0,1,2,4`$, and `four_cycle_invariants` gives $`a(C_4)=2`$ and $`b(C_4)=4`$.

`deficit_extremal` states that the deficit of $`s_-(m)`$, $`s(m)`$ and $`s_+(m)`$ below the leading term has order $`\sqrt m\log\log m`$.

## Theorem 2

`theorem_two`: for every $`\varepsilon\gt 0`$ there is $`\delta\gt 0`$ such that for all large `m`, every finite graph with `m` edges and $`a(G)\le(c+\delta)Xh`$ has a vertex set $`C`$ with

- $`\lvert\,\lvert C\rvert-\sqrt2\,\mathrm eX\rvert\le\varepsilon X`$,
- at least $`2m-\varepsilon m`$ ordered adjacent pairs inside $`C`$,
- $`\lvert E(A,B)-\mathrm e^{-2}\lvert A\rvert\,\lvert B\rvert\rvert\le\varepsilon m`$ for all $`A,B\subseteq C`$.

`theorem_two_maxSize` is the same conclusion from $`b(G)\le(c+\delta)Xh`$. The proof replaces the limiting argument for the weights by explicit inequalities (`g_gap` isolates the maximum of $`g`$).

## Theorem 3

`theorem_three`: for $`0\lt p\lt 1`$, each of `sMinusOn`, `sCommonOn` and `sPlusOn`, divided by $`n\log n`$, tends to $`F(p)`$ along `densityFilter p`. `densityFilter_neBot` shows that this limit is not vacuous. The lower bound uses one tangent line of the concave majorant (`exists_tangent`) in place of Jensen's inequality.

## Theorem 4

The procedure of Section 8 is a set of computable functions on graphs on `Fin N` with decidable adjacency: the mean test, the choice of a `t`-set by conditional expectations, the update of the blocks, the reserved star, and the two parameter choices `sparseAlgorithm` and `denseAlgorithm`.

- `finalBlocks_spec`: when $`T^2\lt L`$, the result is a packing built with at most $`TN/(L-T^2)`$ updates, and no pair of classes passes the test. `finalBlocks_updates` shows that the number of updates performed is the number of final blocks.
- `sparse_guarantee`: for all large `m`, when $`N\le10Xb`$, the packing has at least $`cX(h-6000-30\log h)`$ edges, and every size up to its total occurs.
- `dense_guarantee`: at fixed density, the packing has at least $`(F(p)-\varepsilon)n\log n`$ edges, and every size up to its total occurs.

Not formalized:

- Polynomial running time or bit complexity. No model of computation is used. The bound on the number of updates is the only complexity statement.
- The last step of the algorithm, which cuts the packing down to a requested size. It is proved as an existence statement (`hasBilevelSize_of_le_total`), not as a computable function.
- The other branches as part of the algorithm: removal of isolated vertices, the star forest when there are more than $`10Xb`$ non-isolated vertices, and the fallbacks for small inputs. The star-forest bounds are the existence statements `hasBilevelSize_of_two_mul_le` and `sparse_star_forest`. `sparse_guarantee` counts all `N` vertices, including isolated ones.
