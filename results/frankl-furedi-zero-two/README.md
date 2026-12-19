# Frankl–Füredi's zero-or-two problem

[Proof](PROOF.md) · [Finite checks](verify.py) · [Sources and audit](REVIEW.md) · [Issue 1421](https://github.com/1337isnot1337/solved-conjectures/issues/1421)

How many $`r`$-sets can one select if every $`r+1`$ points contain
exactly zero or two selected sets? [Frankl and Füredi](https://users.renyi.hu/~furedi/PUBS3/furedi_028_frankl_exact-3-graphs.pdf#page=6)
asked for the maximum in 1984.

The new construction gives density at least

```math
\left(\frac{3}{2e}-o(1)\right)r^{-2}.
```

It improves the [previous lower bound](https://arxiv.org/abs/2606.20367v1)
by a factor of order $`r`$. The upper bound on limiting density is
$`1/r`$, so a factor of order $`r`$ remains. For the allowed counts
$`0,2,\ldots,2k`$ with $`k`$ fixed, the same construction gives
density at least of order $`r^{-1-1/k}`$.

The idea is to let two vertices share a label. When a third one
arrives, the three possible pairs have tests that sum to zero modulo
two. This local parity check works simultaneously across any number
of doubled labels.

**Scope.** This is a partial result. It reaches the quadratic scale
asked about in [Jain, Luo and Mubayi, §4](https://arxiv.org/pdf/2606.20367v1#page=11)
for the smallest positive even allowance. The separate Turán problem
that permits a single edge in a parent has different bounds.

**Lean status:** partial. [`FranklFurediZeroTwo.lean`](../../lean/Conjectures/FranklFurediZeroTwo.lean) proves the explicit bound $`\binom nr/(800r^2)`$ for all $`n\ge r+1`$ and an explicit even-cap bound of order $`r^{-1-1/k}`$. The asymptotic constant $`3/(2e)`$ is not formalized. See the [formalization scope](FORMALIZATION.md). Written proof and supplementary finite checks.
No independent mathematical review is claimed. Run
`python3 -I -B verify.py` in this directory with Python 3.12 or later.
