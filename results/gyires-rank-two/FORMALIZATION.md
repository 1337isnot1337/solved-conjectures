# Lean verification of the rank-two case

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this formalization with Claude Sonnet 5.6 in [#3981](https://github.com/1337isnot1337/solved-conjectures/pull/3981). The sources are in [`lean/Conjectures/GyiresRankTwo`](../../lean/Conjectures/GyiresRankTwo/).

## Statement checked

**Lean excerpt**

```lean
theorem gyires_rank_two (cut : CutBound n) (n16 : 16 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) (rk : A.rank ≤ 2)
    (ne : A ≠ Matrix.of fun _ _ => (1 : ℝ) / n) :
    (A * Aᵀ).permanent * (n ! / (n : ℝ) ^ n) < A.permanent ^ 2
```

`gyires_rank_two_transpose` gives the same inequality for `Aᵀ * A`.

## Assumption

`CutBound n` is the cut estimate (4) of [the cut page](cut.md), due to L. Eriksson, Theorem 4(a). It is a hypothesis of both theorems and is not proved in Lean. The entropy derivation on that page, which uses a theorem of Sra, is not formalized either.

## What Lean proves

The analytic, Bernoulli, Gram, central and peak estimates use no cut estimate.

- [`Analytic.lean`](../../lean/Conjectures/GyiresRankTwo/Analytic.lean): the Stirling remainder bounds used and `√(2πs) e^{-s} I₀(s) < 59/50`.
- [`Bernoulli.lean`](../../lean/Conjectures/GyiresRankTwo/Bernoulli.lean): the Fourier estimate for two independent Bernoulli sums.
- [`Gram.lean`](../../lean/Conjectures/GyiresRankTwo/Gram.lean): the [Gram bound](gram.md) for centred vectors of squared norm equal to the order, in orders at least 16, with the Gram parameter in [0, 1) (`gram_bound`).
- [`Counts.lean`](../../lean/Conjectures/GyiresRankTwo/Counts.lean) and [`Peak.lean`](../../lean/Conjectures/GyiresRankTwo/Peak.lean): the [central probability and binomial peak bounds](counts.md).
- [`Main.lean`](../../lean/Conjectures/GyiresRankTwo/Main.lean): the coordinates, the reduction to vectors with equal interior entries, the entropy bound on such vectors from `CutBound`, the range comparisons and the theorem.

Some steps differ from the written proof. The reduction to two values in the Gram bound compares two perturbed root lists directly. The bound `N ≤ Σ P_x²/B` uses a symmetrised sum over column choices and Cauchy–Schwarz.

## Not covered

- Orders at most 15, for which the written proof cites Goyal's theorem.
- The unrestricted conjecture, and the moment and spectral theorems on the [result page](README.md).
- The three-term form of Gyires's inequality, which also needs `per(A²)² ≤ per(AAᵀ) per(AᵀA)`.
- The equality case at the flat matrix is not stated as a theorem.
