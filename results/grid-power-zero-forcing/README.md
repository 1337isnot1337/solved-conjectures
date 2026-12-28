# Zero forcing in powers of grids

Gemini, Claude and Cinna Davis · 27 December 2026

Colour some vertices of a graph black. A black vertex with exactly one white neighbour may turn that neighbour black. The zero forcing number $`Z(G)`$ is the least number of starting vertices that eventually turns the whole graph black. It is an upper bound for the maximum nullity $`M(G)`$, the largest nullity of a real symmetric matrix whose nonzero entries off the diagonal are exactly at the edges of $`G`$.

The power $`G^k`$ joins vertices at distance at most $`k`$. In the $`b\times\ell`$ grid $`P_b\mathbin{\square}P_\ell`$, the first $`k`$ columns force everything in the $`k`$-th power, so $`bk`$ vertices are enough. [Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker conjectured](https://arxiv.org/pdf/2610.03892v1#page=7) (Conjecture 12, October 2026) that fewer never suffice.

**This is true for all $`b\le\ell`$ and $`k\lt\ell`$.** The maximum nullity has the same value:

```math
Z\big((P_b\mathbin{\square}P_\ell)^k\big)=M\big((P_b\mathbin{\square}P_\ell)^k\big)=k\min(b,\ell)\qquad\text{whenever }\max(b,\ell)>k.
```

The conjecture is printed without the condition $`b\le\ell`$. Without it the formula $`bk`$ is wrong, because the first $`k`$ rows are then a smaller forcing set. The [Omega Institute](https://github.com/the-omega-institute/trureturing/blob/8ad6bb3e94bb5eb7db407d39bcaff411e14bf398/Problems/abiad-flagg-ghasemi-nezhad-zeijlemaker-2026-grid-power-zero-forcing.md) had already recorded the counterexample $`(b,\ell,k)=(3,2,1)`$ in Lean and left the case $`b\le\ell`$ open.

## Idea

It is enough to find one matrix with the right zero pattern and nullity $`bk`$. Take a tridiagonal matrix for each side of the grid. Every polynomial of total degree $`k`$ in the two matrices vanishes at pairs of vertices more than $`k`$ apart. Its eigenvalues are the values of the polynomial at pairs of eigenvalues.

- If the eigenvalues are the numbers $`\cos\big((2r-1)\pi/(2\ell)\big)`$, an explicit product of ellipses of total degree $`k`$ passes through exactly $`k`$ of the $`\ell`$ points in every row. This gives nullity $`bk`$.
- The entries at the edges must not vanish. Many tridiagonal matrices have the same eigenvalues. Near a diagonal matrix, each entry is governed by a divided difference of the polynomial, which can be chosen nonzero because all its top coefficients are nonzero.
- Analytic dependence on the matrices then gives one choice that works for all edges at once.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/grid-power-zero-forcing/PROOF.md). It uses no computation.
- [Review, sources and search for earlier work](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/grid-power-zero-forcing/REVIEW.md).
- [Exact checks of small cases](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/grid-power-zero-forcing/check_exact.py).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3355) with Claude Sonnet 5.6.

**Lean status:** full. The written results are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3202).
