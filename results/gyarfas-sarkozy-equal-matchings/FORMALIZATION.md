# Lean formalization of the equal-matchings threshold

This formalizes the written [result](README.md). The [Lean source](../../lean/Conjectures/GyarfasSarkozyEqualMatchings.lean) uses the namespace `GyarfasSarkozyEqualMatchings`. It has no unproved assumptions; the main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Main statements

**Lean excerpt**

```lean
theorem exact_threshold :
    (∀ t : ℕ, 0 < t →
      IsGreatest (fractions (fun _ _ f => AColoring f) t) (optimum t) ∧
      IsGreatest (fractions (fun _ _ f => CColoring f) t) (optimum t) ∧
      optimum t ∈ fractions (fun _ _ f => SquareFreeStar f) t) ∧
    IsGreatest (unboundedFractions fun _ _ f => AColoring f) (2 / 3) ∧
    IsGreatest (unboundedFractions fun _ _ f => CColoring f) (2 / 3)
```

For every $`t\ge 1`$, `optimum t` is the largest ratio $`r/n`$, over all $`n\ge 1`$ and $`r\ge 1`$, such that some bipartite graph with $`n`$ vertices per part has an A-coloring with $`t`$ color classes of $`r`$ edges each. The same holds for C-colorings, and a graph without four-cycles attains the value. For A and for C, $`2/3`$ is the largest ratio that is attained with more than $`k`$ colors for every $`k`$. With $`s=\lfloor t/3\rfloor`$, `optimum t` is $`3(s+1)(2s+1)/(3s+2)^2`$ when $`t\equiv 2\pmod 3`$ and $`(2s+1)/(3s+1)`$ otherwise.

`graph_exact_threshold` states the same for `SimpleGraph`: graphs on `Fin n ⊕ Fin n` below the complete bipartite graph, a coloring of unordered vertex pairs, and `graphFractions` counting the edges of each color.

## What the definitions model

- `Table L R C` is `L → R → Option C`: a simple bipartite graph with colored edges, `none` meaning no edge.
- `AColoring` is a proper coloring in which no walk of four edges, from either part, has colors $`a,b,a,b`$ with $`a\ne b`$. `CColoring` adds that every four-cycle has four colors. `SquareFreeStar` is an A-coloring of a graph without four-cycles.
- `IsStarEdgeColoring` says that the coloring is proper and that no path and no cycle of four edges uses at most two colors. `FourCyclesRainbow` and `FourCycleFree` are stated with Mathlib cycles. `aColoring_tableOf`, `cColoring_tableOf` and `squareFreeStar_tableOf` prove that these agree with the table conditions.

## Steps of the written proof

| Written step | Lean name |
| --- | --- |
| Moment bound $`3\sum d^2\le(2t+1)\sum d`$, via arrows at each vertex | `moment_bound` |
| Integer step and the upper bound | `class_size_bound`, `ratio_le_optimum` |
| Local tournaments give an A-coloring of a $`t!`$-fold cover | `tournament_cover`, `tournament_cover_isCover` |
| Lift over a prime field, removing four-cycles | `shift_lift` |
| Base graphs for $`t=3s+1`$, $`t=3s`$, $`t=3s+2`$ | `attains_one`, `attains_zero`, `attains_two` |

`tournament_cover` needs $`t\ge 1`$. It also proves that every copy keeps the degree of its base vertex, that the color classes have equal size, and that at a copy the color of a second edge occurs at the other end of the first edge exactly when the tournament points from the first to the second.

## Consequences

- `optimum_eq_bound`, `optimum_le` and `optimum_small`: the value equals $`(2t+1)/(3t)`$ for $`t\equiv 1\pmod 3`$, never exceeds it, and is $`3/4`$ for $`t=2,3,4`$.
- `two_thirds_lt_optimum` and `tendsto_optimum`: $`c_t\gt 2/3`$ and $`c_t\to 2/3`$.
- `eventually_two_thirds`: for each $`t\ge 1`$ and all large $`m`$, there is a graph without four-cycles with $`3m`$ vertices per part and an A-coloring with $`t`$ classes of size $`2m`$.
- `exists_colors_tendsto`: the number of colors in such colorings can be chosen to tend to infinity with $`m`$.
- `max_colors_tendsto`: for all large $`m`$ the largest number of colors at $`n=3m`$, $`r=2m`$ exists, and it tends to infinity. The theorem applies to A-colorings and to C-colorings.
- `one_matching`: one color class of size $`2m`$ exists for every $`m`$.

## Not covered

The formalization does not include results that the written page cites from other papers (the Dvořák, Mohar and Šámal cube-cover theorem, the perfect matchings for condition B alone, and the earlier proofs of the upper bound), its remark about the Knödel-graph coloring in another paper, its literature search, or its remarks on questions that remain open. The reading of the source question is the one described under Scope on the result page.

## Further claims of the written page

| Lean theorem | Statement |
|---|---|
| `tournament_cover_isCover` | the tournament construction, including that every new edge lies over an old one and each old edge lifts to a matching |
| `max_colors_A`, `max_colors_C` | the maximum number of colors tends to infinity under each condition |
| `three_copies` | three disjoint copies, trimmed |
| `shift_lift_colors` | the shift lift keeps the color set at every vertex |
