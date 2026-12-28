# Lean formalization: families with no intersection of size one

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3734) with Claude Opus 5.6.

The Lean development proves every theorem of the written result, with no unproved hypothesis. This includes the size bound, uniqueness, the chromatic number bound and the classification in the excluded case. The published facts that the written proof quotes about the Johnson scheme and about 2-intersecting families are proved or replaced, not assumed.

## Definitions

- `KSet α k` is the type of $`k`$-element subsets of a finite type $`\alpha`$.
- `oneGraph α k` is the graph on `KSet α k` in which two different sets are adjacent when they have exactly one common element. For $`k\ne1`$ the condition that they are different is automatic (`oneGraph_adj`).
- `twoStar k a b` is the family of all $`k`$-sets that contain $`a`$ and $`b`$.
- `quadFamily Q` consists of the triples of a 7-set that lie in $`Q`$ or equal the complement of $`Q`$. It is used for 4-sets $`Q`$.

Cocliques, their largest size and the chromatic number are Mathlib's `IsIndepSet`, `IsMaximumIndepSet`, `indepNum` and `chromaticNumber`.

## Main theorems

`one_intersection_cocliques` is the theorem of the written proof. Let $`k\ge4`$ and let $`\alpha`$ have $`n=k^2-k+1`$ elements. The largest cocliques have $`\binom{n-2}{k-2}`$ members, and $`n\binom{n-2}{k-2}=\binom nk`$. A family is a coclique of largest size if and only if it is a 2-star. The chromatic number is at least $`n+1`$.

**Lean excerpt**

```lean
theorem one_intersection_cocliques {k : ℕ} (hk : 4 ≤ k) (hn : Fintype.card α = k ^ 2 - k + 1) :
    (oneGraph α k).indepNum = (Fintype.card α - 2).choose (k - 2) ∧
    Fintype.card α * (Fintype.card α - 2).choose (k - 2) = (Fintype.card α).choose k ∧
    (∀ I : Finset (KSet α k), (oneGraph α k).IsMaximumIndepSet I ↔
      ∃ a b : α, a ≠ b ∧ I = twoStar k a b) ∧
    ((Fintype.card α + 1 : ℕ) : ℕ∞) ≤ (oneGraph α k).chromaticNumber
```

`aljohani_bamberg_cameron` restates uniqueness and the colouring bound in the form of Conjecture 6.1, for the $`(q+1)`$-subsets of a set of $`q^2+q+1`$ points and every integer $`q\gt2`$. `two_le_card_inter` is the form of Cameron's Problem 17: any two members of a coclique $`I`$ with $`n|I|=\binom nk`$ have at least two common points.

For the excluded case $`k=3`$, $`n=7`$:

- `seven_three_indepNum`: the largest cocliques have five members.
- `isMaximumIndepSet_seven_three_iff`: they are exactly the 2-stars and the families `quadFamily Q` with $`|Q|=4`$.
- `ncard_twoStars`, `ncard_quadFamilies` and `ncard_maximum_seven_three`: there are 21 of the first kind, 35 of the second kind and 56 in total.

## How the proof runs

**Ratio bound.** `adjOp_step` shows that the adjacency operator acts on the span of the functions $`K\mapsto[J\subseteq K]`$ with $`|J|=j`$ as the scalar `eig q j`, up to functions from the previous span. `adjOp_eigenspace` states that it is exactly this scalar on the orthogonal complement of the previous span. `chain_ratio` turns this into the bound and its equality case. The formula for the eigenvalues in the written proof is `eig_eq` for $`j\le q`$ and `eig_last` for $`j=q+1`$. `eig_zero` gives the degree, which is positive. With `eig_one`, `eig_two` and `least_lt_eig` this shows that the least value occurs at $`j=1,2`$ and at no other $`j\le q+1`$. The result is `ratio_bound`, which holds for $`k\ge3`$.

**Uniqueness.** This part differs from the written proof. Instead of averages over all $`k`$-sets in $`A\cup B`$, `cube_of_mem_U` uses the sets obtained from $`A`$ by exchanging some of its points along a fixed injection into the complement of $`A`$. The indicator function is quadratic on this cube. `not_disjoint` excludes two disjoint members for $`k\ge4`$. Wilson's theorem is not used. `contains_star` applies the same exchange to show directly that the family contains a whole 2-star, and equal sizes finish the proof.

**Excluded case.** `search_true` is a finite search over chains of five triples coded as 7-bit masks. The Lean kernel evaluates it, without native computation.

## Not covered

The Lean files do not check the claims about earlier literature, and they do not transcribe Wilson's theorem or the script `check_exact.py`.

## Sources

- [Main theorems](../../lean/Conjectures/OneIntersectionCocliques.lean)
- [Ratio bound along a chain of subspaces](../../lean/Conjectures/OneIntersectionCocliques/Chain.lean)
- [Eigenvalue formulas](../../lean/Conjectures/OneIntersectionCocliques/Numbers.lean)
- [The operator on functions of sets](../../lean/Conjectures/OneIntersectionCocliques/Scheme.lean)
- [Exchange argument](../../lean/Conjectures/OneIntersectionCocliques/Cube.lean)
- [Graph, size, uniqueness and colourings](../../lean/Conjectures/OneIntersectionCocliques/Graph.lean)
- [The excluded case](../../lean/Conjectures/OneIntersectionCocliques/Fano.lean)

The axioms used are `propext`, `Classical.choice` and `Quot.sound`.
