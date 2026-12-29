# Lean formalization of the even linear star theorem

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed [the Lean proofs](https://github.com/1337isnot1337/solved-conjectures/pull/3877) with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

For each even $`k\ge4`$, each fixed $`r\ge4`$ and all sufficiently large $`n`$, the Lean module proves the exact maximum and classifies all extremal families in the two star problems and in the problem for expanded trees. The proofs include the combinatorial bounds needed for the classification.

[Lean source](../../lean/Conjectures/HouWangEvenLinearStars.lean) · [Definitions](../../lean/Conjectures/HouWangEvenLinearStars/Defs.lean) · [Written proof](PROOF.md)

## Setting

A `Family n` is a finite set of finite subsets of `Fin n`.

* `HasLinStar F j` says that `F` has $`j`$ members through one point `c`, any two of which meet exactly in `c`. `HasTwoLinStars F j` says that `F` has two such stars, each with $`j`$ petals, on disjoint point sets.
* `StarFree r k F` says that `F` is $`r`$-uniform without a linear star with $`k`$ petals. `StarPairFree r k F` also excludes two disjoint linear stars with $`k-1`$ petals.
* `Free T r F` says that `F` is $`r`$-uniform and contains no copy of the expansion of the tree `T`, in which each edge receives $`r-2`$ private vertices. It comes from the [definitions of the shared-neighbor theorem](../../lean/Conjectures/HouWangSharedNeighbors/Defs.lean), as does the core graph `Core k false` on the $`2k-1`$ vertices $`0,\ldots,2k-2`$.
* `Allowed k Q` is membership in the family $`\mathcal R`$ of permitted traces, with both rules of the written construction. With $`d=k-1`$ and $`l=k/2-1`$ the sides of the core graph are $`U=\{0,\ldots,d-1\}`$ and $`V=\{d,\ldots,2d-1\}`$, the remaining vertex is $`x=2d`$, and $`v_*=2d-1`$.
* `coreSize r k N` is the number $`c_r(N)`$, the sum of $`\binom{N-2k+1}{r-|Q|}`$ over the permitted traces with $`|Q|\le r`$.
* `StarFamily r k F` says that `F` is a copy of $`\mathcal C_r(n)`$: for some injective placement of the core, its members are exactly the $`r`$-sets with a permitted trace.
* `TreeFamily r q k F` says that, for some $`q`$-set `W` and some placement of the core off `W`, the members of `F` are exactly the $`r`$-sets that meet `W` or have a permitted trace.

## Theorems

**Lean excerpt**

```lean
theorem star_extremizers (r k : ℕ) (hr : 4 ≤ r) (hk : 4 ≤ k) (he : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ F : Family n,
      (StarFree r k F ∧ ∀ G : Family n, StarFree r k G → G.card ≤ F.card) ↔ StarFamily r k F

theorem star_turan_number (r k : ℕ) (hr : 4 ≤ r) (hk : 4 ≤ k) (he : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      IsGreatest {s : ℕ | ∃ F : Family n, StarFree r k F ∧ F.card = s} (coreSize r k n)
```

`star_pair_extremizers` and `star_pair_turan_number` are the same statements with `StarPairFree` in place of `StarFree`. So both star problems have maximum $`c_r(n)`$, and in both the largest families are exactly the copies of $`\mathcal C_r(n)`$.

**Lean excerpt**

```lean
theorem tree_extremizers (r m k : ℕ) (hr : 4 ≤ r) (hk : 4 ≤ k) (he : Even k)
    (T : SimpleGraph (Fin m)) [DecidableRel T.Adj] (A : Finset (Fin m)) (ht : T.IsTree)
    (_ha : 2 * A.card ≤ m) (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (hd : IsLeast {u : ℕ | ∃ x ∈ A, T.degree x = u} k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ F : Family n,
      (Free T r F ∧ ∀ G : Family n, Free T r G → G.card ≤ F.card) ↔
        TreeFamily r (A.card - 1) k F
```

Here `A` is one color class of the tree, not larger than the other, and $`k`$ is the minimum degree over `A`. The proof does not use the comparison of the class sizes. `tree_turan_number` has the same hypotheses. With $`a=|A|`$ it says that for all large $`n`$ the greatest size of a family satisfying `Free T r` is

```math
\binom nr-\binom{n-a+1}r+c_r(n-a+1).
```

The remarks on the construction are also proved.

* `core_graph`: the core graph has $`k^2-3k/2`$ edges, degree $`k-2`$ at $`x`$ and degree $`k-1`$ at every other vertex.
* `extra_trace_card`: a permitted trace that violates the first rule and omits $`v_*`$ has at least $`k/2+2`$ points.
* `extra_trace_four`: for $`k=4`$ the only such trace is $`\{x,u_2,u_3,v_2\}`$, which is `{6, 1, 2, 4}` in Lean.
* `star_turan_number_four`: for $`k=r=4`$ and large $`n`$ the maximum in both star problems is $`10\binom{n-7}2+21(n-7)+31`$. The coefficients count the permitted traces with 2, 3 and 4 points (`allowed_four_counts`).

## Proof

The outline is that of the written proof: pairs with many extensions, one graph of $`k^2-3k/2`$ pairs that almost every point sees, comparison of the triples, and then the larger traces. These published inputs are replaced by direct proofs.

* The Abbott–Hanson–Sauer bound for odd maximum degree, in a weighted form, is in [Matching.lean](../../lean/Conjectures/HouWangEvenLinearStars/Matching.lean).
* The Chung–Frankl theorem on triple systems is not formalized as a statement about all triple systems. Its role is taken by a bound on the triples inside the support of the graph of pairs, with the structure in the case of equality. A support of more than $`2k-1`$ points is excluded in [Spread.lean](../../lean/Conjectures/HouWangEvenLinearStars/Spread.lean). A support of $`2k-1`$ points is treated by a triangle count in [AlmostRegular.lean](../../lean/Conjectures/HouWangEvenLinearStars/AlmostRegular.lean) and [Core.lean](../../lean/Conjectures/HouWangEvenLinearStars/Core.lean).
* The Füredi–Jiang stability theorem is replaced by `stability` in [Stability.lean](../../lean/Conjectures/HouWangSharedNeighbors/Stability.lean), from the formalization of the shared-neighbor theorem. The count that rules out exceptional points for trees is `balance` in [Balance.lean](../../lean/Conjectures/HouWangSharedNeighbors/Balance.lean).

## Scope

The threshold `N` is existential, as in the written theorem. The case of three-uniform families is not covered, and neither is odd $`k`$. The numerical checks of small cases in `check.py` are not part of the formalization. The theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
