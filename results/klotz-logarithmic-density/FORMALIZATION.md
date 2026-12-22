# Lean formalization of the three logarithmic densities

The module proves the complete theorem of the [written proof](proof.md): the range for every homogeneous system, and the realization of every triple in that range. The main statement is `KlotzLogarithmicDensity.klotz_exact_range`.

[Lean source](../../lean/Conjectures/KlotzLogarithmicDensity.lean)

## Definitions

* `HomogeneousSystem` is a nonempty set of nonempty finite sets of positive integers, closed under multiplication of every member by any positive integer.
* `HomogeneousSystem.Free` says that a set consists of positive integers and contains no forbidden set.
* `KlotzLinearEquation.H A N` is $`H_A(N)`$, the sum of $`1/n`$ over $`n\in A`$, $`1\le n\le N`$. Densities use real cutoffs $`x`$, with $`N=\lfloor x\rfloor`$ and divisor $`\log x`$.
* `HomogeneousSystem.maxWeight` is $`L(x)`$. The theorem `isGreatest_maxWeight` shows that this supremum is an attained maximum.
* `HomogeneousSystem.bestLower` and `HomogeneousSystem.bestUpper` are $`a`$ and $`b`$, the suprema over all free sets, finite or infinite, of the lower and upper logarithmic densities.
* `HomogeneousSystem.HasFiniteCoefficient c` says that $`L(x)/\log x`$ tends to $`c`$.

## Theorems

`klotz_range` proves that for every homogeneous system the limit $`c`$ exists and

```math
0\le a\le b\le c\lt 1 .
```

`klotz_realization` proves that every real triple in this range is attained by a system in which every forbidden set is a pair $`\{x,rx\}`$ for some integers $`x\ge1`$ and $`r\ge2`$. It also gives a free set with logarithmic density exactly $`a`$, as a limit, and a free set with upper logarithmic density exactly $`b`$.

`klotz_exact_range` combines the two.

**Lean excerpt**

```lean
theorem klotz_exact_range (a b c : ℝ) :
    (∃ σ : HomogeneousSystem,
      σ.bestLower = a ∧ σ.bestUpper = b ∧ σ.HasFiniteCoefficient c) ↔
      0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c < 1
```

## Differences from the written argument

The theorem is the same, but some steps have different proofs.

* The convergence proof generalizes [the module for one linear equation](../../lean/Conjectures/KlotzLinearEquation.lean) to every hereditary dilation-invariant family, and reuses its lemmas on smooth numbers and its Mertens-type bound.
* The $`o(\log x)`$ bound for primitive sets multiplies an integer by random primes instead of using Sperner's theorem.
* The set of permanently forbidden ratios counts distinct prime divisors rather than prime factors with multiplicity. Its complement is shown to have logarithmic density zero. The written claim of natural density one for the set of ratios is not needed and is not formalized.
* The continuous family of divisor-closed sets uses the weight $`2^{-p}`$ at the prime $`p`$ instead of $`2^{-i}`$ at the $`i`$-th prime. Its logarithmic densities are used; natural densities are not formalized.
* The cutoffs in the intermittent construction are $`\tau_0=2`$ and $`\tau_{i+1}=\tau_i^{i+2}`$ for $`i\ge0`$, with ratios kept in the intervals $`[\tau_{2k},\tau_{2k+1}]`$. The written proof indexes from one, starts at any $`T_1\ge2`$ and sets $`T_{i+1}=T_i^{i+2}`$ for $`i\ge1`$. Both choices satisfy $`\log T_i=o(\log T_{i+1})`$, which is the property used.

## Scope

No part of the stated theorem is left as a hypothesis. The separate question about a single linear equation is not covered here. The three theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
