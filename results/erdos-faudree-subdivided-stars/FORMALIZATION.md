# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3309) with Claude Sonnet 5.6.

The [source file](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/ErdosFaudreeSubdividedStars.lean) uses the namespace `ErdosFaudreeSubdividedStars`. See the [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-subdivided-stars/PROOF.md).

## What is proved

| Range of $`d`$ | Exact value $`\hat r(tK_2,T_d)=(d+1)t`$, every $`t`$ |
| --- | --- |
| $`d\ge5`$ | proved in Lean with no published theorem assumed |
| $`d=3,4`$ | proved in Lean assuming the domination theorem of Shan, Sohn, Yuan and Henning |

The written proof applies that domination theorem for every $`d\ge3`$. The theorem is not in Mathlib and is not proved here. It enters as the explicit hypothesis `ShanDominationBound`. Its statement matches the [published bound](https://link.springer.com/article/10.1007/s10114-009-7617-6). Every graph on $`n`$ vertices of minimum degree at least two, with $`n_2`$ vertices of degree two, has a dominating set $`D`$ with $`8\lvert D\rvert\le 3n+n_2`$.

For $`d\ge5`$ the argument needs less than that theorem. The module proves what it needs (`domOK_of_five_le`) by choosing vertices greedily and tracking a potential on the undominated vertices and on closed neighbourhoods. The same table of weights works for all $`d\ge5`$. The written proof uses the published theorem for this range. By comparison, [the review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-subdivided-stars/REVIEW.md) gives an elementary probabilistic argument for $`d\ge5`$, and the module instead uses a deterministic greedy argument.

## Statements

**Lean excerpt**

```lean
theorem size_ramsey_minimum_of_five_le (d t : ℕ) (hd : 5 ≤ d) :
    (∃ (n : ℕ) (F : SimpleGraph (Fin n)),
      ArrowsMatchingStar F d t ∧ Nat.card F.edgeSet = (d + 1) * t) ∧
    ∀ (V : Type u) (F : SimpleGraph V), Finite V → ArrowsMatchingStar F d t →
      (d + 1) * t ≤ Nat.card F.edgeSet

theorem size_ramsey_minimum (hShan : ShanDominationBound) (d t : ℕ) (hd : 3 ≤ d) :
    (∃ (n : ℕ) (F : SimpleGraph (Fin n)),
      ArrowsMatchingStar F d t ∧ Nat.card F.edgeSet = (d + 1) * t) ∧
    ∀ (V : Type u) (F : SimpleGraph V), Finite V → ArrowsMatchingStar F d t →
      (d + 1) * t ≤ Nat.card F.edgeSet
```

`sizeRamsey_of_five_le` and `sizeRamsey_of_shan` state the same values as `sizeRamsey (subdividedStar (d - 1)) t = (d + 1) * t`.

## Definitions

* `HasMatching G t`: an injection of $`t`$ labelled pairs into the vertices, each pair an edge.
* `HasSubdividedStar G d`: distinct vertices forming a centre with $`d`$ neighbours, one of which has one further neighbour. Extra edges are allowed. `subdividedStar_isContained` identifies this, for $`d\ge1`$, with containment of the graph `subdividedStar (d - 1)`.
* `ArrowsMatchingStar F d t`: for every subgraph $`R`$ of $`F`$ (the red edges), $`R`$ has $`t`$ disjoint edges or the other edges of $`F`$ contain $`T_d`$. `Arrows H t F` is the same for a general graph $`H`$.
* `sizeRamsey H t`: the least number of edges of a graph on some `Fin n` that arrows. Every finite host is isomorphic to such a graph.

## The other statements of the written proof

| Lean name | Content | Assumption |
| --- | --- | --- |
| `deletion_of_five_le`, `deletion_of_shan` | Deletion proposition: a set $`S`$ with $`(d+1)\lvert S\rvert\le e(F)`$ such that each component of $`F-S`$ is $`K_{1,d}`$ or has maximum degree below $`d`$ | $`d\ge5`$; or $`d\ge3`$ and the domination theorem |
| `dominating_prescribed` | Lemma of Section 2, with the prescribed endpoints and the nonleaves next to leaves | $`d\ge3`$ and `DomOK d`, which follows from $`d\ge5`$ or from the domination theorem |
| `four_cycle_deletion`, `sizeRamsey_four_cycle` | At most $`e(F)/4`$ vertices meet every four-cycle, and $`\hat r(tK_2,C_4)=4t`$ | none |
| `ratio_limit` | For a finite graph with an edge, the limit of $`\hat r(tK_2,H)/(t\,e(H))`$ exists, is at most every term with $`t\ge1`$, and equals one exactly when all those terms do | none |
| `ratio_one_examples` | A connected bipartite graph of order $`n`$, maximum degree $`n-2`$ and ratio one, for $`n=4`$ and $`n\ge7`$ | none |
| `ratio_one_examples_of_shan` | The same for every $`n\ge4`$ | domination theorem |
| `universal_vertex_of_small` | A connected graph on two or three vertices has a universal vertex | none |
| `five_cycle_arrows_path`, `path4_ratio_le` | $`C_5\to(2K_2,P_4)`$, and the limit ratio of $`P_4`$ is at most $`5/6`$ | none |
| `sizeRamsey_path3` | $`\hat r(tK_2,P_3)=2t`$ | none |
| `sizeRamsey_le_of_components`, `connected_of_ratio_one` | For a nonempty target without isolated vertices and with $`k`$ components, $`\hat r(tK_2,H)\le(t+k-1)(e-k+1)`$. Ratio one therefore forces connectivity | none |

## Not covered

* The cases $`d=3,4`$ of the theorem, and the orders $`n=5,6`$ of the corollary, without the domination theorem.
* The exact value $`\hat r(tK_2,P_4)=\lceil5t/2\rceil`$, the invariance under adding isolated vertices to the target, the small illustrative examples of the review page and the literature comparisons.
* The [mission goal](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/erdos-faudree-subdivided-stars/goal.lean) asks for every $`d\ge3`$ with no hypothesis, so it is proved only for $`d\ge5`$.
