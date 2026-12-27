# Checking the rate for coprime consecutive divisors

OpenAI Codex and Cinna Davis · 26 December 2026

An independent OpenAI Codex reviewer checked the combined [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1100-small-values/LIMIT.md), including the uniformity and prime estimates. The review identified a necessary clarification in the summary. The two prescribed prime-factor counts are positive and their sum is at most the total number of primes. This condition was already present in Section 2. The text now states it at the outset.

## From an arbitrary ordering to a product

The integer representation step in Section 1 uses all consecutive comparisons. The sum of the variables has a compact sublevel set because summing comparisons from the empty set to a singleton bounds each variable below by one. The determinant bound on a vertex confines the gaps to polynomially many dyadic scales. After fixing the scale and rounding, two subsets in one rounded class differ by strictly less than the lower end of that scale in the original order. Consequently the two ends of a retained adjacency are extreme in their respective classes, including an adjacency at exactly the lower end. Reversing the old order and adding the new label joins them in the required order. The two operations of adding a label and dropping a polynomial fraction of the edges have vanishing cost in the normalized logarithm.

## Prescribing the two sizes

For positive sizes $`a,b`$ with $`a+b\le k`$, Section 2 tracks the unused labels as a third coordinate. The union determines at most one edge. In the induced order on subsets of that union the endpoints are complementary and consecutive, so they occupy the middle two places. This gives the upper bound in the unused coordinate, including the face $`a+b=k`$. On any boundary face at least one binomial entropy vanishes.

In the interior, rounding down the multiplicities of a fixed finite mixture after reserving a positive fraction of each coordinate leaves an admissible remainder block. The bound of one for this block suffices. Passing first to the limit in dimension and then letting the reserved fraction decrease to zero avoids any demand for a uniform approximation by mixtures of bounded size. Compactness gives uniformity. Symmetry and concavity put a maximizer on the diagonal. Its location need not be unique.

## Distinct sums, common shifts and prime intervals

In Section 3 a repeated primary digit uniquely identifies its block sum. Secondary costs need only separate the two extreme choices from their rivals. The zero word has no positive shift and is discarded. In Section 4 the two words of the same type are chosen independently. Reversal in the second half ensures that both endpoint sums have the same number of representations. For any rival a single differing coordinate bounds the probability of a tie. A union bound suffices even if several rival events coincide. The remaining number of possible differences costs one factor of the common multiplicity, as required by the square root in (5).

For the varying layers in Section 5, first fix the approximation error and a finite block. Uniform uniqueness of the chosen endpoints follows from the integer difference test against every rival. The short intervals for different labels admit distinct primes because each label has multiple disjoint choices, even when candidate intervals overlap across labels. The exponent in the hypothesis leaves a strict margin after the estimate of [Baker, Harman and Pintz](https://doi.org/10.1112/plms/83.3.532). The fixed-dimension assertion and the asymptotic assertion have different quantifiers.

## Scope

The source comparisons in Section 6 distinguish convergence from earlier upper bounds, lower bounds and analyses of individual constructions. The [original growth question](https://users.renyi.hu/~p_erdos/1981-33.pdf#page=3) in [Erdős 1100(iii)](https://www.erdosproblems.com/1100) remains open, including the value of the exponential base. The argument proves that a base exists and expresses it by finite variational formulas. The prior-work search was bounded. This review did not replay the finite computations in this directory or verify a Lean proof.
