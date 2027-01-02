# Lean formalization of the local triangle bound

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean formalization with Claude Opus 5.6 in [#4039](https://github.com/1337isnot1337/solved-conjectures/pull/4039).

The Lean development proves both degree theorems and both clique bounds of this result. It assumes no published theorem. The proof follows [the weighted argument](WEIGHTED.md), with the changes listed below.

[Main Lean file](../../lean/Conjectures/Erdos813LocalTriangle.lean) · [Supporting modules](../../lean/Conjectures/Erdos813LocalTriangle)

## What is proved

All names are in the namespace `Erdos813LocalTriangle`.

| Lean theorem | Statement |
| --- | --- |
| `average_degree_le` | There is an absolute constant $`C>0`$ such that every nonempty finite simple graph $`G`$ with no four-clique and no Moser spindle has average degree at most $`C\,\alpha(G)^{11/8}`$. |
| `average_degree_le_two_thresholds` | The same with exponent $`18/13`$, the theorem of [the two-threshold note](TWO-THRESHOLDS.md). |
| `clique_lower_bound` | There is an absolute constant $`c>0`$ such that every graph on $`n`$ vertices in which every seven vertices contain a triangle has clique number at least $`c\,n^{8/19}`$. |
| `h_lower_bound` | $`h(n)\ge c\,n^{8/19}`$ for every natural number $`n`$. |
| `h_lower_bound_two_thresholds` | $`h(n)\ge c\,n^{13/31}`$ for every natural number $`n`$. |

**Lean excerpt**

```lean
theorem average_degree_le : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type u) [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 4 → moserSpindle.Free G →
      averageDegree G ≤ C * (G.indepNum : ℝ) ^ (11 / 8 : ℝ)

theorem clique_lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Fintype V] (Γ : SimpleGraph V),
    (∀ S : Finset V, #S = 7 → ∃ T ⊆ S, Γ.IsNClique 3 T) →
      c * (Fintype.card V : ℝ) ^ (8 / 19 : ℝ) ≤ Γ.cliqueNum
```

The supporting statements of the written proof also appear separately. `rpow_isBigO_h` is the bound for $`h(n)`$ in asymptotic notation. `moserSpindle_no_triple` says that the spindle has no independent triple, and `moserSpindle_indepNum` that its independence number is two. `SevenTriangle.compl_free` excludes the spindle from the complement. `SevenTriangle.card_le_of_four` treats a complement with a four-clique. `card_le_indepNum_mul` is the inequality $`n\le\alpha(G)(1+\overline d(G))`$.

## Definitions

- `moserSpindle` is a graph on seven labelled vertices with eleven edges, two diamonds that share one tip and an edge between the other two tips. `moserSpindle.Free G` is Mathlib's statement that $`G`$ has no copy of it as an ordinary, not necessarily induced, subgraph.
- `averageDegree G` is the sum of the degrees divided by the number of vertices.
- `G.indepNum` and `Γ.cliqueNum` are Mathlib's independence and clique numbers.
- `h n` is the minimum clique number over graphs on `Fin n` in which every seven vertices contain a triangle. `h_attained` shows that the minimum is attained.

## Where the Lean proof differs from the written one

- The inequality between the size of a vertex set, its edges and its independence number is proved directly. Hall's theorem comes from Mathlib.
- The isolated class consists of the extenders with no neighbor among **all** extenders. The supporting edges of every other extender meet one fixed pair of vertices. This replaces the partition into extenders with few supports, isolated extenders and stars.
- In the estimate for long rows, equation (9), an independent set is extended greedily column by column. The written proof samples the array at random. Rows and columns are separated by averaging over all vertex subsets.
- The step of Section 3 uses $`H=g^{48}`$, $`B=g`$ and scales $`\lambda=2^{6j}`$, so that all exponents are integers.
- The iteration of Section 4 is replaced by choosing, among all selections, one that minimizes the number of deletions minus $`5nq^{11}H^{-1/48}`$. The improvement step shows that $`H`$ is bounded there.

## Coverage of the numbered estimates

Sums in Lean run over ordered pairs and are not divided by $`n`$.

| Written estimate | Lean |
| --- | --- |
| (1), (8) | `Good.edge_count` |
| (2), (11) | `Good.short_rows` with `Good.tips_two`. The case $`k=3`$ of (2) is not stated, since the weighted proof does not use it. |
| (3), (9) | `Good.long_rows` |
| (10) | `Good.pairs_bound` |
| (12) | `Good.edges_among`, with degree bound $`A`$ |
| (13) | `Good.improve_TT`, `Good.improve_MM`, in the parameters above and with the weaker power $`g^{47}`$ in both bounds. This is enough for the iteration. |
| (14) | `Good.scale_edges`, with the power of $`g`$ rounded up to $`g^{82}`$ |

## What is not covered

- Estimates (4) to (7) and the iteration in Sections 4 and 5 of the two-threshold note are not formalized. That argument gives the exponents $`18/13`$ and $`13/31`$, which Lean deduces from the stronger weighted bound.
- The upper bound $`h(n)\le n^{1/2-10^{-14}}`$ quoted in [the overview](README.md) is due to others and is not part of this development. The earlier lower bounds of Bucić–Sudakov and Demin are not formalized either. `exponent_gain` only checks the difference of the two exponents.
- The constants are explicit inside the proof but very large. No attempt was made to reduce them.
