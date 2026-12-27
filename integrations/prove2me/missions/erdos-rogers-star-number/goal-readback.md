# `Prove2MeErdosRogersStarNumber.tiling_star_bounds`

Both of the following assertions hold. All variables range over the natural numbers, including zero, and $`\mathrm{HasTilingWithStarAtMost}`$ denotes the imported predicate.

**1.** For every $`n`$ with $`6\le n`$,
```math
   \mathrm{HasTilingWithStarAtMost}\bigl(n,124\cdot 2^{n-6}-1\bigr)
```
holds.

**2.** For every pair $`r,t`$ with $`1\le r`$ and $`t<8`$, there exists a natural number $`k`$ such that
```math
   \mathrm{HasTilingWithStarAtMost}(8r+t,k)
   \quad\text{and}\quad
   12(k+1)\le 169\cdot 2^t\cdot 204^r.
```
