# Lean formalization of the strong path-partition statement for directed cographs

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean proof with Claude Opus 5.6 in [#4032](https://github.com/1337isnot1337/solved-conjectures/pull/4032).

The [written proof](PROOF.md) is formalized completely, without assuming any published theorem. The main theorem is `BergeStrongDirectedCographs.berge_strong_directed_cograph`.

**Lean excerpt**

```lean
theorem berge_strong_directed_cograph (hG : IsDirectedCograph G) (k : ℕ) (P : Finset (List V))
    (hP : IsOptimal G k P) :
    ∃ c : V → Option (Fin k), IsPartialColoring G c ∧ IsOrthogonal c P
```

Let $`G`$ be a directed cograph on a finite vertex type and let $`k`$ be a natural number. For each specified $`k`$-optimal directed path partition $`P`$ there is a partial proper $`k`$-coloring such that each path $`p`$ of $`P`$ meets exactly $`\min(k,\lvert p\rvert)`$ color classes. The coloring may depend on $`P`$. The value $`k=0`$ is allowed and trivial.

## Definitions

- `IsDirectedCograph` uses Mathlib's `Digraph`. The inductive predicate `CographOn G S` builds the vertex set $`S`$ from single loopless vertices by disjoint unions, ordered joins (all arcs from $`A`$ to $`B`$ and none back) and bidirected joins (all arcs in both directions) of disjoint vertex sets. As in the usual definition, the digraph with no vertices is not a directed cograph.
- `IsPathPartition G P` says that $`P`$ is a finite set of nonempty directed simple paths, written as vertex lists, and that each vertex lies on exactly one of them.
- `pathCost k P` is $`\sum_{p\in P}\min(k,\lvert p\rvert)`$. `IsOptimal G k P` says that no path partition has smaller cost.
- `IsPartialColoring` says that two vertices with the same color are never joined by an arc. The color classes are therefore $`k`$ pairwise disjoint stable sets, some possibly empty.
- `IsOrthogonal c P` is the exact count of color classes met by each path.

The internal modules work with lists of disjoint paths inside a vertex set $`S`$, where empty lists serve as padding. There `lam G S t` is the packing number $`\lambda_t`$, and `piCost G S k` is the minimum cost $`\pi_k`$.

## Coverage of the written proof

| Written statement | Lean theorem |
| --- | --- |
| Main theorem for all directed cographs | `berge_strong_directed_cograph` |
| Section 1, nested optima inside every maximum pack | `CographOn.nested` |
| Section 2, truncated-cost identity for ordered joins | `OrdJoin.piCost_eq` |
| Section 2, disjoint unions and ordered joins | `DisjUnion.strong`, `OrdJoin.strong` |
| Section 3, bidirected joins | `BiJoin.strong` |
| Cost formula used in Section 3, for every finite digraph | `cost_transform` |
| Packing formulas of the three operations | `lam_disj_le`, `exists_lam_disj`, `OrdJoin.lam_eq`, `BiJoin.lam_eq` |
| Existence of an optimal partition, for every finite digraph | `exists_isOptimal` |
| All-short case, for every finite loopless digraph | `berge_strong_of_all_short` |

The bidirected packing formula is stated for budgets $`t\ge1`$ and $`\lvert B\rvert\le\lvert A\rvert+1`$, as in the written proof.

## Differences from the written proof

- The cited all-short case is proved by the Gallai–Roy argument on a maximal acyclic subdigraph that contains the arcs of the given paths.
- The cited theorem of Aharoni and Hartman for partitions with only long paths is not used. For directed cographs the argument of Section 3 covers that case too. The general theorem is not formalized.
- Universal length profiles are not used or formalized. The proof needs only that the gains $`\lambda_{t+1}-\lambda_t`$ do not increase, which is `CographOn.concave`. The identity `OrdJoin.piCost_eq` is accordingly stated under concavity of both factors, which holds for all directed cographs. `CographOn.piCost_ordJoin` is the same identity for directed cographs without this hypothesis.
- For exactly one long path the Lean proof applies the strong statement on $`A`$ at the parameter $`d=\lambda_{r+1}(A)-\lambda_r(A)`$ with $`r=1+\lvert B\rvert`$, and then gives $`k-d`$ fresh colors to vertices of the long path. This step does not need Section 1, which is proved separately.

## Scope

The formalization does not prove Berge's conjecture for all digraphs, and it does not claim one coloring for all optimal partitions. The literature and priority remarks of the written proof are not mathematical statements covered here.

The theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

Source files:

- [Main theorems and public definitions](../../lean/Conjectures/BergeStrongDirectedCographs.lean)
- [Packs, packing numbers and costs](../../lean/Conjectures/BergeStrongDirectedCographs/Basic.lean)
- [The three operations](../../lean/Conjectures/BergeStrongDirectedCographs/Joins.lean)
- [Directed cographs and nested optima](../../lean/Conjectures/BergeStrongDirectedCographs/Nested.lean)
- [Colorings and the all-short case](../../lean/Conjectures/BergeStrongDirectedCographs/Coloring.lean)
- [Preservation of the strong statement](../../lean/Conjectures/BergeStrongDirectedCographs/Strong.lean)
