# The simplex minimises the augmented Chow γ-coefficients of polytopes

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

For the partial Lean proof, please credit [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) with Claude Opus 5.6 ([#4030](https://github.com/1337isnot1337/solved-conjectures/pull/4030)).

The faces of a convex polytope $`P`$ determine two symmetric polynomials, its right and left augmented Chow polynomials. Written as $`\sum_q\gamma_q\,t^q(1+t)^{n+1-2q}`$, where $`n`$ is the dimension, they have nonnegative coefficients $`\gamma_q`$. [Faustini, Ferroni and Piazza](https://arxiv.org/abs/2609.22078) proved this in September 2026 and conjectured that, among polytopes of a fixed dimension, the simplex makes all of these coefficients as small as possible.

**The conjecture is true in every dimension.** For the $`n`$-simplex the coefficients are

| $`n`$ | $`\gamma_0`$ | $`\gamma_1`$ | $`\gamma_2`$ | $`\gamma_3`$ |
|---|---|---|---|---|
| 2 | 1 | 4 | | |
| 3 | 1 | 11 | 5 | |
| 4 | 1 | 26 | 43 | |
| 5 | 1 | 57 | 230 | 61 |

and every $`n`$-polytope has at least these values.

## A stronger statement

The proof gives lower bounds for many more numbers. Let $`g_m^k`$ be the functional that sends the $`\mathbf{cd}`$-index of a $`k`$-polytope to its $`m`$-th toric $`g`$-number. For every $`\mathbf{cd}`$-word $`w`$ of degree $`n-k`$, every $`n`$-polytope $`P`$ and every vertex $`V`$ of $`P`$

```math
\langle g_m^k\,w,\Phi_P\rangle\ \ge\ \langle g_m^k\,w,\Phi_{\mathrm{Pyr}(P/V)}\rangle\ \ge\ \langle g_m^k\,w,\Phi_{\Delta^n}\rangle .
```

For $`m=0`$ this is the theorem of [Billera and Ehrenborg](https://doi.org/10.1007/s002090050480) that the simplex minimises the $`\mathbf{cd}`$-index. In general [Ehrenborg](https://doi.org/10.1016/j.aim.2004.05.005) had proved in 2005 that these numbers are nonnegative. He conjectured lower bounds of this type for Gorenstein\* lattices. The result here covers part of the polytope case of his Conjecture 6.1.

## Idea of the proof

Compare $`P`$ with the pyramid over the vertex figure at $`V`$. The difference is a sum over the faces containing $`V`$. Each such face has a local $`h`$-polynomial, and Karu's relative hard Lefschetz theorem says that its coefficients rise to the middle and then fall. Two identities for $`\mathbf{cd}`$-words turn this into the statement that every contribution is nonnegative. An induction on the dimension then replaces the vertex figure by a simplex.

## Earlier work

[Zixuan He, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P008914/v/1/paper.pdf#page=2) gives the comparison for $`\gamma_q`$ with $`q\le3`$ in every dimension. [Theorem 2](https://worldresearchstate.com/research/papers/WRS-P008914/v/1/paper.pdf#page=4) covers all admissible indices up to dimension ten. The [13 December registration](https://api.datacite.org/dois/10.5281/zenodo.25146847) survives [removal of the deposit](https://zenodo.org/records/25146848). The all-dimensional proof here does not use this paper.

## Verification

The [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/augmented-chow-simplex-minimum/PROOF.md) is complete and relies on published theorems of Karu, Ehrenborg, Billera and Readdy, which it lists. A [program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/augmented-chow-simplex-minimum/check_simplex.py) tests every identity on all short words and the whole argument on 160 polytopes of dimension 3 to 6. It also computes the augmented Chow polynomials from their definition. It supports the proof and does not replace it. It needs Python 3.8 or later and no other packages, and takes about 20 seconds.

```sh
cd results/augmented-chow-simplex-minimum
python3 -I -B check_simplex.py
```

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the conjecture from one published theorem, Karu's relative hard Lefschetz theorem for fans, which is an explicit hypothesis. The result is not externally refereed. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/augmented-chow-simplex-minimum/AUDIT.md) records the readings and the search for earlier work.
