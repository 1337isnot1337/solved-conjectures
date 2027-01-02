# Lean formalization of the initial interval theorem

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean formalization with Claude Opus 5.6 in [#4038](https://github.com/1337isnot1337/solved-conjectures/pull/4038).

The [main Lean file](../../lean/Conjectures/MubayiInitialInterval.lean) proves the theorem of the [written proof](PROOF.md) without hypotheses. The results it takes from Gu, Li and Liu, and Liu and Pikhurko are proved in the development to the extent needed. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Statements

Write $`\alpha_r=r!/r^r`$, `alpha r` in Lean.

`MubayiInitialInterval.initial_interval`: there is a real number $`\eta\gt0`$ such that for every integer $`r\ge5`$ every point of

```math
[\alpha_r,(1+\eta)\alpha_r]
```

is the Turán density of a family of $`r`$-graphs and is not a jump for $`r`$. The number $`\eta`$ is chosen before $`r`$.

**Lean excerpt**

```lean
theorem initial_interval : ∃ η : ℝ, 0 < η ∧ ∀ r : ℕ, 5 ≤ r →
    ∀ z ∈ Set.Icc (alpha r) ((1 + η) * alpha r), IsTuranDensity r z ∧ ¬ IsJump r z
```

`MubayiInitialInterval.alpha_isLeast`: for every $`r\ge1`$, $`\alpha_r`$ is the least positive Turán density of a family of $`r`$-graphs. This is the description of the left endpoint on the [result page](README.md). The dense case of Erdős's theorem on complete partite hypergraphs comes from an [earlier module](../../lean/Conjectures/GtzExpansionMatching/Extremal.lean).

`MubayiInitialInterval.five_dense`: for some $`\varepsilon\gt0`$ and all $`1\lt x\lt y\le1+\varepsilon`$, a finite simple 5-graph has relative Lagrangian in $`(x,y]`$. This is the [density step](../../lean/Conjectures/MubayiInitialInterval/Fill.lean) behind the main theorem. The Lagrangian is normalized so that one edge has value one.

`MubayiInitialInterval.initial_interval_accumulation`: with one $`\eta\gt0`$ for all $`r\ge5`$, Turán densities accumulate from above at every point of the interval.

`MubayiInitialInterval.alpha_not_isJump` is Gu's theorem that the left endpoint is not a jump for $`r\ge5`$.

## Definitions

- An `r`-graph is a finite set of `r`-element vertex sets. A [family](../../lean/Conjectures/MubayiInitialInterval/Transfer.lean) is an arbitrary, possibly infinite set of finite hypergraphs. `IsTuranDensity r x` says that all members of some family are `r`-uniform and that the largest number of edges of an `r`-graph on `n` vertices with no member as a subgraph, not necessarily induced, divided by the number of `r`-sets tends to `x`.
- `IsJump r x` is [Erdős's definition](../../lean/Conjectures/Erdos1075UniformityFour.lean). Some $`c\gt0`$ has the following property. For all $`\epsilon\gt0`$ and $`t\ge r`$, every sufficiently large `r`-graph of density at least $`x+\epsilon`$ has `t` vertices spanning density at least $`x+c`$.
- `Approx r x y` says that a finite simple `r`-graph has edge polynomial at most `y` on all nonnegative weightings of total weight `r`, and larger than `x` on one of them.

## Coverage

Gu's two completed-square identities, the edge polynomial and the counting lemmas for blow-ups are reused from an [earlier module](../../lean/Conjectures/Erdos1075UniformityFour.lean). The Lean proof includes the following parts.

- [Graph](../../lean/Conjectures/MubayiInitialInterval/Graph.lean) constructs the 5-graph with Gu's two cubics, the exchanged pairs and the component edges, proves that it is simple, and computes its polynomial.
- [Scalar](../../lean/Conjectures/MubayiInitialInterval/Scalar.lean), [Comp](../../lean/Conjectures/MubayiInitialInterval/Comp.lean), [Tree](../../lean/Conjectures/MubayiInitialInterval/Tree.lean), [Reader](../../lean/Conjectures/MubayiInitialInterval/Reader.lean) and [List](../../lean/Conjectures/MubayiInitialInterval/List.lean) prove the maximum formula for the list of $`Q=(153\cdot10^6+31)2^{16}+1`$ cubic components, for all coefficients within $`10^{-4}`$ of one, and the comparisons between words.
- [Cycle](../../lean/Conjectures/MubayiInitialInterval/Cycle.lean), [Outer](../../lean/Conjectures/MubayiInitialInterval/Outer.lean) and [Localize](../../lean/Conjectures/MubayiInitialInterval/Localize.lean) prove the deficit bound, the lower bound for every cyclic weight and the estimates that force the coefficients into the box. The constants are explicit.
- [Value](../../lean/Conjectures/MubayiInitialInterval/Value.lean), [Realize](../../lean/Conjectures/MubayiInitialInterval/Realize.lean) and [Fill](../../lean/Conjectures/MubayiInitialInterval/Fill.lean) identify the Lagrangians with the values of an optimization problem and fill the interval using words and consecutive cycle lengths.
- [Transfer](../../lean/Conjectures/MubayiInitialInterval/Transfer.lean) proves the passage to larger uniformities, the density conclusion and the non-jump conclusion.

The Lean argument differs from the written one in these details.

- It uses finite words in place of infinite ones, so all graphs are finite. The last path vertex has no leaves. The ends of the intervals are given by the terminal coefficients 8 and 7/4, in place of the two constant infinite words.
- The controls along the path use the maps to the next and the previous vertex.
- The estimates apply to every weighting whose value is at least that of the test weighting. The existence of a maximizer is not needed.
- The density conclusion uses the family of all `r`-graphs whose relative Lagrangian exceeds the target. The general closure theorem of Liu and Pikhurko is not formalized.

Mubayi's question for densities beyond the initial interval stays open. No numerical value of $`\eta`$ is given. The results of Li and Liu for large uniformities are not formalized.
