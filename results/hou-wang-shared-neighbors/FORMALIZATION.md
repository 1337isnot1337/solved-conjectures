# Lean formalization of the shared-neighbor theorem

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3804) contributed the Lean formalization with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

The Lean module proves the full written theorem: the exact Turán number of the expansion $`T^{(r)}`$ and every extremal family, for each fixed $`r\ge4`$ and all sufficiently large $`n`$. No published theorem is assumed. The main statements are `HouWangSharedNeighbors.extremizers` and `HouWangSharedNeighbors.turan_number`.

[Lean source](../../lean/Conjectures/HouWangSharedNeighbors.lean) · [Definitions](../../lean/Conjectures/HouWangSharedNeighbors/Defs.lean)

## Setting

The tree is a `SimpleGraph (Fin m)` satisfying `IsTree`, with a decidable adjacency relation. The set `A` is one color class: each edge has exactly one endpoint in `A`. The hypotheses say that the minimum degree over `A` is the odd number $`k\ge3`$, and that $`b+2`$ is the least degree of a vertex outside `A` with at least two neighbors in `A` of degree $`k`$. In particular such a vertex exists. The statements include the written assumption that `A` is the smaller class, as `2 * A.card ≤ m`, but the proof does not use it.

* `Free T r F` says that `F` is an $`r`$-uniform family on $`n`$ points without a copy of the expansion. A copy is given by an injective placement of the tree vertices and an injective placement of $`r-2`$ private vertices for each edge, with disjoint ranges.
* `Core k second` is adjacency in the two core graphs. For `second = true` it is two disjoint copies of $`K_k`$. For `second = false` it is $`K_{d,d}`$ with $`d=k-1`$, less a matching of size $`l=d/2`$ whose endpoints are joined to one new vertex.
* `Construction r q k b second F` says that `F` is a copy of Family 1 (`second = false`) or Family 2 (`second = true`), for some set `W` of $`q`$ points, some placement of the core graph off `W` and, in Family 2, some graph `J` on `W` with $`\lfloor q(b-1)/2\rfloor`$ edges and maximum degree at most $`b-1`$.
* `offSize r k second N` is the number $`f_H(N)`$ of the written theorem. It is the sum of $`\binom{N-|S|}{r-|I|}`$ over the nonempty sets $`I`$ of at most $`r`$ core vertices that induce a graph without isolated vertices, where $`S`$ is the vertex set of the core graph.

## Theorems

**Lean excerpt**

```lean
theorem extremizers (r m k b : ℕ) (hr : 4 ≤ r) (hk : 3 ≤ k) (ho : Odd k)
    (T : SimpleGraph (Fin m)) [DecidableRel T.Adj] (A : Finset (Fin m))
    (ht : T.IsTree) (_ha : 2 * A.card ≤ m)
    (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (hd : IsLeast {u : ℕ | ∃ x ∈ A, T.degree x = u} k)
    (hb : IsLeast {u : ℕ | ∃ y, Shared T A k y ∧ T.degree y = u} (b + 2)) :
    let q := A.card - 1
    let c := q.choose 2 - q * (b - 1) / 2
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ F : Family n,
      (Free T r F ∧ ∀ G : Family n, Free T r G → G.card ≤ F.card) ↔
        Construction r q k b (decide (1 ≤ b ∧ c < (k - 1) / 2)) F
```

The largest families are exactly the copies of Family 2 if $`b\ge1`$ and $`c\lt l`$, and exactly the copies of Family 1 otherwise. For $`b=0`$ the value of $`c`$ in Lean plays no role.

`turan_number` has the same hypotheses. For all large $`n`$ the greatest size of a family satisfying `Free T r` is

```math
\binom nr-\binom{n-q}r+
\begin{cases}
f_{H_2}(n-q)-c\binom{n-q-2k}{r-2} & b\ge1\text{ and }c\lt l,
\\ f_{H_1}(n-q) & \text{otherwise.}
\end{cases}
```

`classification` combines both statements and shows that the winning construction exists for all large $`n`$. `parameter_bound` proves $`b\le q-1`$. `excluded_pairs` proves $`c=\lceil q(q-b)/2\rceil`$ for $`1\le b\le q`$.

## Proof

The formal proof follows the written one, with these published inputs replaced by direct proofs.

* Stability of the set `W` is `stability` in [Stability.lean](../../lean/Conjectures/HouWangSharedNeighbors/Stability.lean). It counts members by spanning stars of rich pairs instead of citing Füredi and Jiang.
* The edge bound for graphs with bounded degree and matching number, with the structure near equality, is in [GraphBound.lean](../../lean/Conjectures/HouWangSharedNeighbors/GraphBound.lean). It uses the Tutte–Berge barrier already in the shared package.
* The minimum number of triangles in a $`2l`$-regular graph on $`4l+1`$ vertices and the uniqueness of the first core graph are proved in [Triangles.lean](../../lean/Conjectures/HouWangSharedNeighbors/Triangles.lean) and [Uniqueness.lean](../../lean/Conjectures/HouWangSharedNeighbors/Uniqueness.lean).

The pair counting lemma of the written proof corresponds to `counting_lemma` in [CountingLemma.lean](../../lean/Conjectures/HouWangSharedNeighbors/CountingLemma.lean). There a pair or triple $`P`$ is rich if no set of at most $`L`$ points meets $`E\setminus P`$ for every member $`E`$ containing $`P`$. The text asks instead for a large matching in the link, which is the same condition up to constant factors in the threshold. The Lean lemma does not need the upper bound $`U\le M`$, and its bounded constants are existential. The graphs `J` come from sum classes modulo an odd number in [InnerGraph.lean](../../lean/Conjectures/HouWangSharedNeighbors/InnerGraph.lean), which replaces the cyclic construction of the text. The case comparison of Section 7, including the pair-count tie $`c=l`$ that favors Family 1, is `compare` in [Cores.lean](../../lean/Conjectures/HouWangSharedNeighbors/Cores.lean).

## Scope

The threshold for $`n`$ is existential, as in the written theorem. The lower bound of Hou and Wang that the written result improves is not stated separately. The theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
