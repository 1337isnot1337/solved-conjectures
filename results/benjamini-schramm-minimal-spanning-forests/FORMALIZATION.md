# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof in [#4012](https://github.com/1337isnot1337/solved-conjectures/pull/4012) with Claude Opus 5.6. Claude and Cinna Davis wrote the [original argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/benjamini-schramm-minimal-spanning-forests/PROOF.md).

The theorem of the [written proof](PROOF.md) is proved in Lean, together with all lemmas that its proof uses. No theorem from the literature is assumed. The main file is [MinimalSpanningForests.lean](../../lean/Conjectures/MinimalSpanningForests.lean). It imports the files in the folder [MinimalSpanningForests](../../lean/Conjectures/MinimalSpanningForests).

## Main theorems

All names are in the namespace `MinimalSpanningForests`.

- `exists_cayley_graph`: there is an infinite group $`\Gamma`$ with a finite symmetric generating set $`S`$ such that the Cayley graph has a positive Cheeger constant and $`1/2\le p_u\lt3/5`$. It has exactly one infinite cluster at $`p_u`$ almost surely, it has no random spanning tree with a law invariant under $`\Gamma`$, and its free minimal spanning forest is almost surely not connected.
- `gr_counterexample`: the graph of the written proof has these properties for every finite group $`B`$ with at least 200 elements. The written proof only says that $`B`$ has to be large.
- `not_benjaminiSchrammConjecture`: Conjecture 11.18 in the book of Lyons and Peres is false.
- `uic_iff`: for these graphs and every real $`p`$, uniqueness holds at $`p`$ if and only if $`p_u\le p`$. So the definition of $`p_u`$ as an infimum in the proof and the definition in the README give the same number. `isLeast_pu` states this directly.
- `exists_no_tree_and_unique`: the consequence for Question 11.31 in the book. The absence of an invariant random spanning tree does not imply that there is more than one infinite cluster at $`p_u`$.
- `gr_no_matching`: almost surely there is no bijection between the trees of the free minimal spanning forest and the infinite clusters at $`p_u`$. So the stronger versions of the conjecture fail as well.
- `no_invariant_spanning_tree`: let a countable group $`\Gamma`$ contain a copy of $`F_2\times\mathbb Z`$. Then no locally finite graph with vertex set $`\Gamma`$ that is invariant under left translations has a random spanning tree with an invariant law.
- `ofAmalgam_bijective`: the group in the formalization is the amalgam of the written proof.

**Lean excerpt**

```lean
theorem not_benjaminiSchrammConjecture : ¬ BenjaminiSchrammConjecture
```

## Definitions

- `Labels G` and `law G` are the labels of the edges and the law of independent uniform labels. `openGraph U p` is $`G[p]`$.
- `UniqueAt G p` says that almost surely exactly one connected component of $`G[p]`$ is infinite. `pu G` is the infimum of the $`p\in[0,1]`$ with this property. By `uniqueAt_one` this set is not empty for an infinite connected graph.
- `fmsf G U` is the free minimal spanning forest. An edge is deleted if it has the largest label in some cycle.
- `cheeger G` is the infimum of $`|\partial W|/|W|`$ over the finite nonempty sets $`W`$ of vertices. Nonamenable means that it is positive.
- `QuasiTransitive G` says that the automorphism group has finitely many orbits of vertices.
- `BenjaminiSchrammConjecture` is the conjecture for infinite, connected, locally finite, quasi-transitive, nonamenable graphs with $`p_u\lt1`$.
- `HasInvariantSpanningTree S` says that there is a probability measure on the sets of edges of the Cayley graph that is invariant under all left translations and gives a spanning tree almost surely.
- `Gam B` is the group and `Gr B` is its Cayley graph with the generators `gens B`. The group is defined as a semidirect product of a free product of copies of $`F_2\times B`$ with $`\mathrm{PSL}_2(\mathbb Z)`$.

## Where the steps of the written proof are

| Step | Lean theorem | File |
| --- | --- | --- |
| Remark on cuts in Section 2 | `IsPathZ.exists_cut` | [Cut](../../lean/Conjectures/MinimalSpanningForests/Cut.lean) |
| Isoperimetric inequality in Section 3 | `two_mul_le_card_abd` | [Isoperimetry](../../lean/Conjectures/MinimalSpanningForests/Isoperimetry.lean) |
| Lemma 1, parts (a), (b) and existence in (c); Lemma 2; Lemma 3 | `law_bad_le`, `ae_Bl`, `ae_Ex`; `Stable.law_UB_le`, `Stable.law_bad_le`; `stable_sep` | [Stable](../../lean/Conjectures/MinimalSpanningForests/Stable.lean) |
| Lemma 1, uniqueness in a face | `ae_Un` | [FaceUnique](../../lean/Conjectures/MinimalSpanningForests/FaceUnique.lean) |
| Lemma 4, parts (a), (b) and (c) | `sig_children`, `oneInfinite_iff_sig`, `UIC.mono` | [Uniqueness](../../lean/Conjectures/MinimalSpanningForests/Uniqueness.lean) |
| Lemma 4, zero-one law | `law_zero_or_one`, `not_UIC` | [Ergodic](../../lean/Conjectures/MinimalSpanningForests/Ergodic.lean) |
| Lemma 4, upper bound in (d) | `UIC_of_ge` | [UpperBound](../../lean/Conjectures/MinimalSpanningForests/UpperBound.lean) |
| Lemma 4, lower bound in (d) | `not_UIC_of_lt` | [LowerBound](../../lean/Conjectures/MinimalSpanningForests/LowerBound.lean) |
| Proposition 5 | `exists_not_UIC_gt` | [PropFive](../../lean/Conjectures/MinimalSpanningForests/PropFive.lean) |
| Lemmas 6 and 7 | `law_inter_II_le`, `SS_moment_le`, `law_three_II_le` | [SeveralBarriers](../../lean/Conjectures/MinimalSpanningForests/SeveralBarriers.lean) |
| Lemma 8 | `law_Cr_le` | [CrossingSum](../../lean/Conjectures/MinimalSpanningForests/CrossingSum.lean) |
| Lemma 9 | `law_T3_ge` | [BranchPoints](../../lean/Conjectures/MinimalSpanningForests/BranchPoints.lean) |
| Lemma 10 | `exits_Fresh` | [Polygon](../../lean/Conjectures/MinimalSpanningForests/Polygon.lean) |
| Lemma 11 | `law_InDang_le` | [Dangerous](../../lean/Conjectures/MinimalSpanningForests/Dangerous.lean) |
| Proposition 5, Step 2 | `not_oneInfinite_of_path` | [Separation](../../lean/Conjectures/MinimalSpanningForests/Separation.lean) |
| Section 10 | `no_invariant_spanning_tree` | [NoTree](../../lean/Conjectures/MinimalSpanningForests/NoTree.lean) |

## Differences from the written proof

- **Section 10.** The written proof cites theorems on treeable equivalence relations. The Lean proof is direct. It takes the uniform measure on the tree path from $`1`$ to $`z^n`$. For large $`n`$ the averages of these measures are almost invariant under $`F_2`$, which contradicts the paradoxical decomposition of $`F_2`$.
- **Step 1 of Proposition 5.** The written proof uses the mass transport principle and the structure of trees with one end. The Lean proof directs each edge of the forest to the side with the longer paths. If there is no two-sided infinite path, then at most one edge leaves each triangle, and the bound for the average degree follows.
- **Lemma 4 (d).** The lower bound is proved directly for every $`p\lt1/2`$, with a path of closed bridges in the dual tree.

## What is not covered

The README and the proof mention two results of others that the argument does not use. They are not formalized:

- the theorem of Lyons, Peres and Schramm that the cluster at $`p_u`$ is unique if the forest is a tree,
- the earlier counterexample of Hutchcroft and Pan with $`p_u=1`$.

The program `check.py` is not formalized either. The proof does not depend on it.
