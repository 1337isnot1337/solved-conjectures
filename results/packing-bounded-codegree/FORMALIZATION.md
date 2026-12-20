# Lean formalization of the bounded-codegree packing theorems

Lean proves both theorems of the [written proof](PROOF.md). The two simple graphs $`F,H`$ may use different finite vertex types, even in different universes. Both have $`n`$ vertices. The positive integers $`D,d`$ are upper bounds on their respective maximum degrees. In each theorem the choice of constant depends only on the positive integer $`t`$.

## Theorem 1. Triple codegrees

[`PackingBoundedCodegree.theorem1`](../../lean/Conjectures/TripleResult.lean) gives a positive real number $`C_t`$ such that if every three distinct vertices of $`F`$ have at most $`t`$ common neighbors, the graphs pack whenever

```math
n\ge D+1+C_t\,\frac{Dd}{\log(D+2)}.
```

The [case split](../../lean/Conjectures/TripleCombine.lean) first handles bounded maximum degree of $`F`$ by switching. For larger degrees it distinguishes two ranges of $`n`$.

* For $`n\lt D^{1.45}`$ the [placement of high-degree centers](../../lean/Conjectures/TripleDenseFinal.lean) sends them to vertices at pairwise distance at least three in $`H`$.
* For $`n\ge D^{1.45}`$ the [grouped argument](../../lean/Conjectures/TripleLarge.lean) uses a generalization of the [triangle-free packing proof](../abss-triangle-free-packing/AUDIT.md#lean-proof).

Adjacent vertices $`x,y`$ of $`F`$ can now have a common neighbor whose proposal excludes an assignment at each vertex. Set $`a_y=|N_F(x)\cap N_F(y)|`$. [Double counting](../../lean/Conjectures/TripleOverlapCount.lean) gives $`\sum_{y\in N_F(x)}a_y^2\le (t+1)|N_F(x)|^2`$. For $`\Delta(F)\ge (t+1)^2`$ this [implies](../../lean/Conjectures/TripleOverlapSparse.lean) $`\sum_{y\in N_F(x)}a_y\le D^{7/4}`$. The proof uses this inequality to [bound the total cost of simultaneous exclusions](../../lean/Conjectures/TripleOverlapTotal.lean).

These ranges cover the orders for which the written proof uses a [random partial bijection](BIJECTION.md). Lean thus proves the bound without that intermediate argument. The earlier [pair-codegree module](../../lean/Conjectures/PackingBoundedCodegree.lean) supplies the definitions and switching criterion used here.

## Theorem 2. Pair codegrees

[`PackingBoundedCodegree.theorem2`](../../lean/Conjectures/PackingBoundedCodegree.lean) gives a natural number $`C`$ such that if every two distinct vertices of $`F`$ have at most $`t`$ common neighbors, the graphs pack whenever $`D+Cd^2\le n`$. The proof uses $`C=30000\,t`$.

**Lean excerpt**

```lean
theorem PackingBoundedCodegree.theorem2 (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℕ, ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (F : SimpleGraph V) (H : SimpleGraph W) [DecidableRel F.Adj] [DecidableRel H.Adj]
      (n D d : ℕ), Fintype.card V = n → Fintype.card W = n → 1 ≤ D → 1 ≤ d →
      (∀ v, F.degree v ≤ D) → (∀ w, H.degree w ≤ d) → PairCodegreeLE F t →
      D + C * d ^ 2 ≤ n → Packs F H
```

The explicit version is `PackingBoundedCodegree.packs_of_pairCodegree_explicit`. It assumes `D + 30000 * t * d ^ 2 ≤ Fintype.card V` and does not need $`D\ge1`$.

## Definitions

- `Packs F H` holds when there is some `σ : V ≃ W` with `∀ u v, F.Adj u v → ¬ H.Adj (σ u) (σ v)`. This is the standard notion of packing two graphs with the same number of vertices.
- `PairCodegreeLE F t` says `(F.neighborFinset u ∩ F.neighborFinset v).card ≤ t` for all `u ≠ v`. Degrees are Mathlib's `SimpleGraph.degree`.
- In `theorem2` the hypothesis $`D\ge1`$ is kept only to match the written statement ($`D,d\ge1`$). The proof does not use it, and `packs_of_pairCodegree_explicit` omits it.
- `TripleCodegreeLE F t` bounds the size of the intersection of the three neighbor sets by $`t`$ for each triple of distinct vertices. This is the hypothesis of `theorem1`.

## Proof of Theorem 2

The Lean proof follows the structure of the written proof of Theorem 2, with the three changes listed after the steps below.

1. `card_centers_lt` and `sum_centers_le` give the center bounds. Fewer than $`200d`$ vertices satisfy $`100\,d\deg v>n`$, and their degrees sum to at most $`2n`$. Both follow from the double count `sum_degree_le`, which gives $`\sum_{c\in C}\deg c\le n+t\binom{|C|}2`$.
2. A vertex $`g`$ of maximum degree is sent to an arbitrary label $`z_0`$. Its neighborhood in $`H`$ is filled by an independent set of non-neighbors of $`g`$ that are not centers. `exists_indep` builds the independent set by repeatedly removing a vertex of small degree. Under the codegree bound every set of at least $`4tk^2+4k`$ vertices contains $`k`$ independent ones.
3. `greedy` places the other centers one at a time. Each image lies outside the ball of radius two about $`z_0`$, the images form an independent set of $`H`$, and every label $`w`$ keeps $`5\cdot\mathop{\mathrm{load}}(w)\le4n`$. Here $`\mathop{\mathrm{load}}(w)`$ is the total degree of the centers whose images are adjacent to $`w`$.
4. `packs_of_fixed` is the switching argument relative to the pinned vertices. A conflict-minimal bijection that agrees with the placement on the pinned set has no conflict. Otherwise swapping a free endpoint of a conflict with a suitable free vertex strictly shrinks the set of conflicts.

**Changes from the written proof.** The written proof places the small centers of Case 1 at random and controls an exponential moment. In Lean they are placed greedily, with the load bound kept by exact counting. Labels whose neighborhoods are overloaded number at most $`10d`$. The written proof splits into $`D\le n/2`$ and $`D>n/2`$. Lean always uses the Case 2 construction around a vertex of maximum degree, which removes the case split. The completion step replaces Hall's theorem plus switching by switching inside the class of bijections that extend the pinned placement. The constant $`30000\,t`$ is not optimized.

## Also checked

`PackingBoundedCodegree.packs_of_two_mul_lt` is the switching criterion that the written proof uses for bounded first degree. Graphs on $`n`$ vertices with maximum degrees at most $`D`$ and $`d\ge1`$ pack when $`2Dd+2\lt n`$. This is the form used in the written proof. It is slightly weaker than the classical Sauer–Spencer bound $`2Dd\lt n`$.

## Scope

The formalization covers the two sufficient conditions. The [sharpness examples](PROOF.md) remain unformalized. They are the star against a perfect matching, two stars against the rook's graph, and the random graph against a clique.

## Checks

The [verification report](https://github.com/1337isnot1337/solved-conjectures/issues/1791#issuecomment-7882897652) records strict incremental Lean checks with warnings as errors for 245 packing modules. The source hashes of all 301 project files in the combined import closure matched the research commit. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for `theorem1` and `theorem2`.

The original pair-codegree module compiles under the repository's pinned toolchain with `lake build Conjectures.PackingBoundedCodegree`. Its earlier `#print axioms` checks also reported only the same three axioms for `packs_of_pairCodegree_explicit`, `packs_of_two_mul_lt` and `packs_of_fixed`.
