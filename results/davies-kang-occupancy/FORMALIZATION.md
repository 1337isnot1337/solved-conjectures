# Lean formalization of the Davies–Kang occupancy inequality

The module `Conjectures.DaviesKangOccupancy` checks the complete theorem of this result in Lean 4 with Mathlib. It covers both the inequality and the equality case. There is no `sorry`, no custom axiom and no `native_decide`. Both main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Main statements

`DaviesKangOccupancy.davies_kang_occupancy` covers a finite simple graph $G$ and a common activity $\lambda>0$. It says that

```math
\sum_{v}\frac{\lambda}{1+(d(v)+1)\lambda}\le
\frac{\sum_{I\text{ independent}}|I|\,\lambda^{|I|}}{\sum_{I\text{ independent}}\lambda^{|I|}},
```

with equality if and only if any two distinct vertices joined by a walk are adjacent, that is, if and only if $G$ is a disjoint union of cliques.

**Lean excerpt**

```lean
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem davies_kang_occupancy (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ}
    (hlam : 0 < lam) :
    ∑ v, lam / (1 + ((G.degree v : ℝ) + 1) * lam) ≤
        (∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
            (I.card : ℝ) * lam ^ I.card) /
          ∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)), lam ^ I.card ∧
      ((∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
            (I.card : ℝ) * lam ^ I.card) /
          ∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)), lam ^ I.card =
        ∑ v, lam / (1 + ((G.degree v : ℝ) + 1) * lam) ↔
        ∀ u v, G.Reachable u v → u ≠ v → G.Adj u v)
```

`DaviesKangOccupancy.davies_kang_weighted` is the weighted form proved in [PROOF.md](PROOF.md). It allows arbitrary activities $`x_v\ge0`$. The bound becomes $`\sum_v x_v/(1+x_v+\sum_{u\sim v}x_u)`$. Equality holds if and only if the subgraph induced on the vertices with $`x_v>0`$ is a disjoint union of cliques.

The occupancy is written out as the ratio of the two finite sums over `G.IsIndepSet`. Degrees and neighbourhoods are Mathlib's `SimpleGraph.degree` and `SimpleGraph.neighborFinset`. The clique condition uses `SimpleGraph.Reachable`, and in the weighted form also `SimpleGraph.induce`. No definition of this development appears in either statement.

The top-level file does not open `Classical`. The filter over independent sets uses Mathlib's decidability instance for `IsIndepSet`, built from the supplied `[DecidableEq V]` and `[DecidableRel G.Adj]`. A client can therefore apply both theorems with `exact`, with or without `open scoped Classical` in its own context.

## Structure of the proof

| File | Content |
| --- | --- |
| [Scalar.lean](../../lean/Conjectures/DaviesKangOccupancy/Scalar.lean) | the scalar lemma of [SCALAR.md](SCALAR.md) (`scalar_estimate`) |
| [Basic.lean](../../lean/Conjectures/DaviesKangOccupancy/Basic.lean) | weighted sums over independent sets, vacancy probabilities, insertion, clusters, transport along embeddings |
| [Perturb.lean](../../lean/Conjectures/DaviesKangOccupancy/Perturb.lean), [Variance.lean](../../lean/Conjectures/DaviesKangOccupancy/Variance.lean) | first and second variations and the variance lower bound |
| [SqLocal.lean](../../lean/Conjectures/DaviesKangOccupancy/SqLocal.lean) | section 3 of [SQUARES.md](SQUARES.md), the local Jensen estimate (`local_bound`) |
| [SqEntropy.lean](../../lean/Conjectures/DaviesKangOccupancy/SqEntropy.lean) | section 2, the entropy bound with the layer-cake step (`entropy_general`) |
| [SqFKG.lean](../../lean/Conjectures/DaviesKangOccupancy/SqFKG.lean) | section 1, the identity and correlation bound (`sec1`), via Mathlib's four functions theorem in place of the coupling argument |
| [SqGraph.lean](../../lean/Conjectures/DaviesKangOccupancy/SqGraph.lean), [Squares.lean](../../lean/Conjectures/DaviesKangOccupancy/Squares.lean) | the hard-core laws of $I\cap U$ and $I\cap N(j)$, and the comparison of squares (`squares_comparison`) |
| [Extremal.lean](../../lean/Conjectures/DaviesKangOccupancy/Extremal.lean) | the extremal analysis: no minimal non-cluster extremal configuration (`no_extremal`) |
| [Final.lean](../../lean/Conjectures/DaviesKangOccupancy/Final.lean) | compactness and minimal counterexample, `occ_ge_bnd_pos` and `occ_ge_bnd` |
| [DaviesKangOccupancy.lean](../../lean/Conjectures/DaviesKangOccupancy.lean) | translation to Mathlib notions and the two main theorems |

Section 1 of [SQUARES.md](SQUARES.md) justifies the positive correlation with a monotone Markov chain coupling. The Lean proof gets the same correlation inequality from the Fortuin–Kasteleyn–Ginibre inequality (`fkg` in Mathlib) on the bipartite order, which flips membership on the first part. The proved statement is the same.

## Coverage

This is the complete theorem: the inequality for every finite simple graph and every $\lambda>0$, and the characterization of the equality case. The weighted generalization, with arbitrary nonnegative activities, is proved as well.

## Checking

Run this from `lean/`:

```
lake build Conjectures.DaviesKangOccupancy
```

The build prints the axiom report from the `#print axioms` lines at the end of the top-level file. Every file also compiles with `-DwarningAsError=true`.

[Lean source](../../lean/Conjectures/DaviesKangOccupancy.lean)
