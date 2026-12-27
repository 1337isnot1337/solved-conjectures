# Statement of the assertion

The theorem `Prove2MeErdosKleitmanMaximalUnions.sharp_logarithmic_asymptotic` asserts the following limit. Write M(n) for `maximalUnionCount n` as specified below.

```math
\lim_{\substack{n\to\infty\\ n\in\mathbb N}}
\frac{\log_2 M(n)}{\binom{n}{\lfloor n/2\rfloor}}=\frac12.
```

Explicitly, for every real number ε > 0 there exists a natural number N such that for every natural number n with n ≥ N,

```math
\left|\frac{\log_2 M(n)}{\binom{n}{\lfloor n/2\rfloor}}-\frac12\right|<\varepsilon.
```

The index runs through all natural numbers, including both parities. In the binomial coefficient, n divided by 2 uses natural-number division. The count and the binomial coefficient are each cast to real numbers. The logarithm acts on the count alone. It is Lean's real base-two logarithm, with value zero at input zero. The quotient and the target one half use real division.

## What M(n) counts

For each natural n, let X be the set of natural numbers less than n. All families below are sets of subsets of this same X.

1. A family F is intersecting if for every A ∈ F and every B ∈ F, including A = B, there exists x ∈ X with x ∈ A and x ∈ B.
2. F is maximal intersecting if it is intersecting and for every family H, if H is intersecting and F ⊆ H, then H = F.
3. A family U is a two-union if there exist families F and G with F ≠ G, both maximal intersecting, such that for every subset A of X, A ∈ U if and only if A ∈ F or A ∈ G, allowing both.
4. M(n) counts exactly those families U that are two-unions and satisfy the following condition. For every family V, if V is a two-union and U ⊆ V, then V = U. Each V may have its own witnessing pair. Each U is counted once, irrespective of how many pairs represent it.
