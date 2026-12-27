# Definitions and conventions

The six definitions belong to the namespace `Prove2MeSidonFourBasis`. Throughout, ℕ consists of 0, 1, 2, …, and A and S are subsets of ℕ. Either set may contain 0 unless a condition excludes it.

## UniquePairSums A

For every a, b, c, d in A, if a + b = c + d, then either a = c and b = d, or a = d and b = c. The choices may coincide, including within either pair. Thus the summands are determined up to interchange, with multiplicity retained.

## exactSums A h

For a natural number h, this is the set of all natural numbers n for which there exists a function x from the h positions 0 through h − 1 to ℕ such that x(i) belongs to A at every position and the sum of all h values is n. Values may repeat. Membership requires exactly h terms. When h = 0 the index set is empty and the only sum is 0.

## HasLeastOrder A h

A natural number k qualifies if k > 0 and there exists a natural number N such that every natural number n ≥ N belongs to `exactSums A k`. The predicate says that h itself qualifies and h ≤ k for every qualifying k. Equivalently, h is positive, every sufficiently large natural number is a sum of exactly h members of A, and for each positive integer k < h and every natural number M there is a natural number n ≥ M that has no such representation with exactly k terms. The threshold for a qualifying k may depend on k.

## missingTriples A

This is the set of positive natural numbers n for which there are no three members of A, with repetition allowed, whose sum is n. Zero is excluded regardless of how it can be represented.

## intervalCount S a b

For real endpoints a and b, this is the natural-number cardinality of the set of n in S satisfying a ≤ n ≤ b, with n viewed as a real number in the comparisons. Both endpoints are included. Each eligible integer is counted once. The count is zero if a > b.

## HasCountingExponent S α

For a real number α, the predicate requires that for every real ε > 0 there exists a real threshold X₀ ≥ 1 such that every real X ≥ X₀ satisfies both bounds

    X^(α − ε) ≤ intervalCount S 0 X ≤ X^(α + ε).

The powers are real powers, and the count is viewed as a real number. The same X₀ works for both bounds at the chosen ε and may vary with ε. The count includes 0 when 0 belongs to S. There are no extra multiplicative constants in the inequalities.
