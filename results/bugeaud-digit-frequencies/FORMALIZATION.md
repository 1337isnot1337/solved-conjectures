# Lean formalization of Theorem 1

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3795) contributed the Lean formalization with Claude Opus 5.6. The written proofs are by OpenAI Codex and Cinna Davis.

The Lean development proves all of Theorem 1 of the [written proof](PROOF.md), which answers Bugeaud's Problem 10.41. It also proves convergence along the constants $`1/(n+1)`$. The sharp rate of convergence, Theorems 2 to 4 and Corollary 5 remain outside the formalization.

## Definitions

All names are in the namespace `BugeaudDigitFrequencies`.

- `Bad c x` says that $`q\lvert qx-a\rvert\ge c`$ for every integer $`a`$ and every integer $`q\ge1`$. The set `badSet` contains the numbers for which some positive `c` works.
- Digits are Mathlib's `Real.digits x b`, computed from floors. A number with two expansions therefore gets the one that does not end in an infinite string of the digit $`b-1`$. Lean indexes the positions from zero.
- `digitCount b x i n` is the number of occurrences of the digit `i` among the first `n` digits.
- `freqSet b p` is the set of points of $`[0,1)`$ whose digit frequencies converge to `p`. `clusterSet b p` only asks that `p` be an accumulation point of the frequency vectors.
- `entropy p` is the sum of `Real.negMulLog (p i)`, with natural logarithms.
- `constrainedSet b p` is the set of badly approximable points of $`[0,1)`$ whose count errors $`\lvert A_i(n,x)-np_i\rvert`$ are bounded over all $`i`$ and $`n`$, and in which no digit of weight zero appears.

The dimension is Mathlib's `dimH`.

## The dimension formula

**Lean excerpt**

```lean
theorem dimH_bad_freq (hb : 2 ≤ b) (p : Fin b → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    dimH (badSet ∩ freqSet b p) = ENNReal.ofReal (entropy p / Real.log b)
```

This is the boxed formula of Theorem 1, for every base $`b\ge2`$ and every probability vector.

- `dimH_bad_freq_real` gives the same value for all real numbers, with the frequencies taken from the fractional part.
- `dim_clusterSet_le` proves the upper bound for `clusterSet b p`, without any condition on approximation.
- `dimH_constrained` gives the same dimension for `constrainedSet b p` when at least two digits have positive weight.
- `compact_subset_of_two_digits` is the quantitative form under the same assumption. There are numbers $`C`$ and $`k_0`$, depending on $`b`$ and $`p`$ only, such that every integer $`k\ge k_0`$ has a compact set with the following properties. It lies in $`[0,1)`$ and its points satisfy `Bad` with the constant $`b^{-2k}/4`$. All count errors are at most $`k+b`$, and digits of weight zero never appear. Its dimension is at least

```math
\frac{H(p)}{\log b}-C\,\frac{\log k}{k}.
```

- `dimH_freqSet` and `dimH_bad_clusterSet` give the same dimension for `freqSet b p` without a condition on approximation, and for badly approximable points with accumulation point `p`. `dimH_bad_simply_normal` is the case of equal frequencies, where the dimension is one.
- `tendsto_dimH_bad_const` states that the dimension for the constant $`1/(n+1)`$ of bad approximation tends to $`H(p)/\log b`$. It gives no rate.

## A distribution on one digit

- `dimH_point_mass` states that the dimension is zero when a digit $`d`$ has frequency one.
- `exceptions_lower` takes a badly approximable $`x`$ in $`[0,1)`$. It gives a number $`C`$, depending on $`x`$ and $`b`$, such that $`n-A_d(n,x)\ge\log_2n-C`$ for every digit $`d`$ and every $`n\ge1`$.
- `point_mass_examples` states that, for each digit $`d`$, uncountably many badly approximable numbers with frequency one for $`d`$ satisfy $`\lvert n-A_d(n,x)-\log_2n\rvert\le2`$ for all $`n\ge1`$.
- `uncountable_examples` adds that these numbers can share the constant of bad approximation $`1/(16b^2(b-1)^2)`$.

## Differences from the written argument

- **Upper bound.** The blocks are weighted by a strictly positive product law close to `p`. This replaces the count of types and the continuity of entropy.
- **Mass distribution.** Lebesgue measure on $`[0,1)`$ is carried to the compact set through base-$`M`$ digits, where $`M`$ is the number of children kept at each node. The mass distribution principle is proved for this measure.
- **Folding.** The examples come from the recursion $`P/Q\mapsto P/Q\pm1/(tQ^2)`$ of the written proof, with the same sign at every step. An invariant on residues modulo $`Q`$ is preserved by each step and replaces the continued fraction expansions. No theorem on partial quotients is needed.

## What is not covered

The Lean development does not contain the block estimate (3) or Theorem 2 on self-similar sets in the [fractal theorem](LAW.md). It does not contain Theorems 3 and 4 in the [joint dimension law](DIMENSIONS.md), or Corollary 5 on [local covers](LOCAL.md). Those proofs use published results on effective equidistribution in the space of lattices, which are not in Mathlib. They are not assumed anywhere in this development.

## Source

- [Main statements](../../lean/Conjectures/BugeaudDigitFrequencies.lean)
- [Digits and prefixes](../../lean/Conjectures/BugeaudDigitFrequencies/Basic.lean)
- [Upper bound](../../lean/Conjectures/BugeaudDigitFrequencies/Upper.lean)
- [Orderings of a block and the four deletions](../../lean/Conjectures/BugeaudDigitFrequencies/Counting.lean)
- [Dimension of the tree](../../lean/Conjectures/BugeaudDigitFrequencies/Tree.lean)
- [Lower bound](../../lean/Conjectures/BugeaudDigitFrequencies/Lower.lean)
- [Folding invariant](../../lean/Conjectures/BugeaudDigitFrequencies/Folding.lean)
- [One digit](../../lean/Conjectures/BugeaudDigitFrequencies/OneDigit.lean)
