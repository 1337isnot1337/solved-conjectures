# Lean formalization of the pair-codegree packing bound

**Coverage.** Theorem 2 of the [written proof](PROOF.md) is fully formalized with the explicit constant $`C_t=30000\,t`$. Theorem 1, the bound $`n\ge D+1+C_t\,Dd/\log(D+2)`$ under bounded triple codegrees, is **not** formalized. Of Theorem 1 only its bounded-degree switching criterion is checked.

[Lean source](../../lean/Conjectures/PackingBoundedCodegree.lean)

## Main statement

`PackingBoundedCodegree.theorem2` says the following. Fix an integer $`t\ge1`$. Then there is a natural number $`C`$ with this property. Let $`F`$ and $`H`$ be simple graphs on finite vertex types, each with $`n`$ vertices. Let $`D,d\ge1`$ be upper bounds on their maximum degrees, and suppose every two distinct vertices of $`F`$ have at most $`t`$ common neighbors. If $`D+Cd^2\le n`$, then there is a bijection taking no edge of $`F`$ to an edge of $`H`$. The proof uses $`C=30000\,t`$.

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
- `TripleCodegreeLE` gives the Theorem 1 hypothesis for reference. No theorem uses it.

## Proof structure

The Lean proof follows the structure of the written proof of Theorem 2, with the three changes listed after the steps below.

1. `card_centers_lt` and `sum_centers_le` give the center bounds. Fewer than $`200d`$ vertices satisfy $`100\,d\deg v>n`$, and their degrees sum to at most $`2n`$. Both follow from the double count `sum_degree_le`, which gives $`\sum_{c\in C}\deg c\le n+t\binom{|C|}2`$.
2. A vertex $`g`$ of maximum degree is sent to an arbitrary label $`z_0`$. Its neighborhood in $`H`$ is filled by an independent set of non-neighbors of $`g`$ that are not centers. `exists_indep` builds the independent set by repeatedly removing a vertex of small degree. Under the codegree bound every set of at least $`4tk^2+4k`$ vertices contains $`k`$ independent ones.
3. `greedy` places the other centers one at a time. Each image lies outside the ball of radius two about $`z_0`$, the images form an independent set of $`H`$, and every label $`w`$ keeps $`5\cdot\mathop{\mathrm{load}}(w)\le4n`$. Here $`\mathop{\mathrm{load}}(w)`$ is the total degree of the centers whose images are adjacent to $`w`$.
4. `packs_of_fixed` is the switching argument relative to the pinned vertices. A conflict-minimal bijection that agrees with the placement on the pinned set has no conflict. Otherwise swapping a free endpoint of a conflict with a suitable free vertex strictly shrinks the set of conflicts.

**Changes from the written proof.** The written proof places the small centers of Case 1 at random and controls an exponential moment. In Lean they are placed greedily, with the load bound kept by exact counting. Labels whose neighborhoods are overloaded number at most $`10d`$. The written proof splits into $`D\le n/2`$ and $`D>n/2`$. Lean always uses the Case 2 construction around a vertex of maximum degree, which removes the case split. The completion step replaces Hall's theorem plus switching by switching inside the class of bijections that extend the pinned placement. The constant $`30000\,t`$ is not optimized.

## Also checked

`PackingBoundedCodegree.packs_of_two_mul_lt` is the switching criterion that the written proof uses for bounded first degree. Graphs on $`n`$ vertices with maximum degrees at most $`D`$ and $`d\ge1`$ pack when $`2Dd+2\lt n`$. This is the form used in the written proof. It is slightly weaker than the classical Sauer–Spencer bound $`2Dd\lt n`$.

## Not covered

- Theorem 1 in all three ranges is not formalized. These are the very large first degree range, the random partial bijection of [BIJECTION.md](BIJECTION.md) and the grouped argument of [GROUPS.md](GROUPS.md), which depends on an external triangle-free packing proof.
- The sharpness examples in [PROOF.md](PROOF.md) are not formalized. They are the star against a perfect matching, two stars against the rook's graph, and the random graph against a clique.

## Checks

The module compiles under the repository's pinned toolchain with `lake build Conjectures.PackingBoundedCodegree`. It has no `sorry`, no custom axioms and no `native_decide`. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for `theorem2`, `packs_of_pairCodegree_explicit`, `packs_of_two_mul_lt` and `packs_of_fixed`.
