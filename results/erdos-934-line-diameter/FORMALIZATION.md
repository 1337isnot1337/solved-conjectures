# Lean formalization of the limit theorem

This page covers the [limit theorem](LIMIT.md) of the [Erdős #934 package](README.md). For every fixed $`t\ge2`$ it states that $`m_t(d)/d^t`$ and $`M_t(d)/d^t`$ converge as $`d\to\infty`$, each to its own finite-example supremum. The module is `Erdos934LimitSup`.

## Definitions

- `MaxDegLE G d` says that every vertex of `G` has at most $`d`$ neighbours.
- `IsLineClique G t F`, for `F : Set G.edgeSet` (a set of vertices of Mathlib's line graph `G.lineGraph`), says that any two members of `F`, repetitions included, are at line-graph distance `edist` at most $`t`$. Distances are measured in the whole line graph, so `F` is a clique of $`L(G)^t`$.
- `edgeCounts t d` collects the edge counts `G.edgeSet.ncard` of all finite simple graphs `G : SimpleGraph V`, with `V : Type` and `Finite V`, that satisfy `MaxDegLE G d` and `G.lineGraph.ediam ≤ t`. Then `m t d = sSup (edgeCounts t d)`, so $`h_t(d)=m_t(d)+1`$.
- `markedCounts t d` collects the sizes `F.ncard` of the sets `F` with `IsLineClique G t F` in such graphs (Lean also admits the empty set, which does not change the supremum), and `M t d = sSup (markedCounts t d)`.

The module proves that both sets are nonempty and bounded by $`(2d+1)^t`$. It does so by counting balls in the line graph, whose maximum degree is at most $`2d`$. So the suprema are attained maxima and need no external finiteness theorem.

## External hypothesis

`DegreeDiameterLower k` is the order half of [Cames van Batenburg and Korsky, Theorem 1.1](https://arxiv.org/abs/2608.03965v1) (an arXiv preprint, not known to be refereed) for diameter $`k`$. For every $`\varepsilon>0`$ and every sufficiently large $`\Delta`$ there is a finite simple graph of maximum degree at most $`\Delta`$ and diameter (`ediam`) at most $`k`$ with at least $`(1-\varepsilon)\Delta^k`$ vertices. The main theorems take it as an explicit hypothesis, which the written proof also cites. The module proves `degreeDiameterLower_one` for $`k=1`$ using complete graphs. Hence the case $`t=2`$ is unconditional.

## Main theorems

**Lean excerpt**

```lean
theorem m_div_pow_tendsto_sSup (t : ℕ) (ht : 2 ≤ t) (hDD : DegreeDiameterLower (t - 1)) :
    Tendsto (fun d : ℕ => (m t d : ℝ) / (d : ℝ) ^ t) atTop
      (𝓝 (sSup ((fun b : ℕ => (m t b : ℝ) / (b : ℝ) ^ t) '' Set.Ici 1)))

theorem M_div_pow_tendsto_sSup (t : ℕ) (ht : 2 ≤ t) (hDD : DegreeDiameterLower (t - 1)) :
    Tendsto (fun d : ℕ => (M t d : ℝ) / (d : ℝ) ^ t) atTop
      (𝓝 (sSup ((fun b : ℕ => (M t b : ℝ) / (b : ℝ) ^ t) '' Set.Ici 1)))
```

In words: for $`t\ge2`$, under the degree–diameter hypothesis for diameter $`t-1`$,

```math
\lim_{d\to\infty}\frac{f(d)}{d^t}=\sup_{b\ge1}\frac{f(b)}{b^t}\qquad(f=m_t\ \text{or}\ f=M_t).
```

Other declarations:

- `h_div_pow_tendsto_sSup` gives the same limit for $`h_t(d)=m_t(d)+1`$.
- `m_two_div_pow_tendsto_sSup` and `M_two_div_pow_tendsto_sSup` prove the case $`t=2`$ with no hypothesis.
- `example_le_sSup` and `marked_example_le_sSup` show that one finite graph of maximum degree at most $`b\ge1`$ bounds the limit constant below by $`\lvert E\rvert/b^t`$ or $`\lvert F\rvert/b^t`$.
- `one_le_sSup` gives $`c_t\ge1`$ from the single-edge seed.

## What the proof covers

The written product argument is proved in full, with the one deviation noted after the list:

- **Parity padding** (`EW_of_lineGraph_edist_le`). Line-graph distance at most $`k+1`$ yields a walk of exactly $`k`$ steps between endpoints. This holds even for a repeated edge.
- **Converse** (`lineGraph_edist_le_of_EW`). Such a walk gives line-graph distance at most $`k+1`$.
- **Tensor product** (`tensorR`). The construction takes the product with the reflexive closure $`R`$ of $`B`$. It has maximum degree at most $`b(\Delta+1)`$.
- **Walk lifting** (`lift_walk`). Walks lift by padding with stationary steps.
- **Lifted clique** (`liftSet_clique`). The preimage of a marked clique is again a clique.
- **Exact count** (`liftSet_ncard`). This count is $`\lvert F\rvert\cdot\lvert R\rvert`$.
- **Breadth-first bound** (`card_le_bfs`, `reflPairs_lower`). It gives $`\lvert R\rvert(\Delta+1)^{k-1}\ge N^2`$.
- **Limit step** (`tendsto_of_product`). The liminf/sup argument takes the supremum after the lower limit for each fixed seed.

For the minimum-degree step, the Lean proof replaces the $`(a-2)^j`$ sum of the written proof by the cruder ball bound $`N\le 1+\deg(x)(\Delta+1)^{k-1}`$, which suffices asymptotically.

## Not covered

The strict $`3/2`$ saving bounds of [GAP.md](GAP.md) and [MARKED.md](MARKED.md) are not formalized. Neither are the other results of the package, such as the distance-regular, girth and Witt-graph statements. The degree–diameter theorem for $`k\ge2`$ is taken from the preprint above as an explicit hypothesis and is not proved here, so the theorems for $`t\ge3`$ are conditional on it.

## Checks

The module compiles with `lake env lean -DwarningAsError=true` under the pinned toolchain. It has no `sorry`, no custom axioms and no `native_decide`. `#print axioms` for every main theorem reports only `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/Erdos934LimitSup.lean)

The module is a research checkpoint. It is not yet imported by `lean/Conjectures.lean` or `lean/ProofAudit.lean` and not yet registered in `docs/lean-status.md` or the audit and kernel-recheck scripts; that integration is required before promotion to `main`.
