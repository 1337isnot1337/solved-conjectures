# Five rays for the exterior after index 96

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. In the pure-three branch at quotient 2-part 128, index 96 is mandatory and the remaining joint exterior has index 96 and projected 2-part four. The positive 96-times-five ray is absent. In either remaining odd-radical quotient of order 384 or 1152, every positive 192-times-five row, if present, has odd true exterior projected index. In particular the 192 ray is absent if 192 itself is present.

Let the whole-exterior normalization be $`r=d/96`$ for a global index $`d`$, or $`r=d/48`$ for a bridge. The base envelope is $`D_2`$ for normalized wholly exterior indices, and $`3D_2`$ for normalized bridges (the true quotient factor has a three from the interior 9 slice). A putative $`96\cdot5^j`$ part for $`j\ge1`$ is wholly exterior and has pure-five relative factors. All visitors to the exterior must then have a factor of five, so their total normalized mass is at most $`(4/3)W_5(D_2)<1`$. Thus F96 is absent.

## Exclude any pure-five projected half

Suppose a putative part supplies a pure-five quotient/simple pair on a projected half of the joint exterior. Every visitor to the half needs a factor of five. For rows with even normalized index, the [half capacity calculation at exterior index 48](a5-seventh-factor-of-two-no96-no192-no384-single-closure.md#a-pure-five-half-is-impossible-without-an-even-exterior-assumption) scales to the envelopes $`192D_1`$ and $`288D_1`$. The contribution bounds are $`192/d`$ and $`96/d`$ after half-normalization: loss of one power of two from the previous envelope reflects the present projected 2-part four. These bounds apply even if a row's true quotient factor is odd and the even factor of its normalization comes from the simple monoid. The overlap $`576D_0`$ is only counted at the larger weight.

An odd-normalized whole row $`d=96s`$, $`s`$ odd, has odd true projected index and crosses the half, so contributes at most $`96/d`$ after normalization. Since its global index is five-divisible and F96 is absent, $`3\mid s`$; its contribution is already bounded by the bridge envelope at that same global index. Only odd-normalized bridges are extra: $`d=144s`$, $`s`$ odd and five-divisible, with contribution at most $`48/d=1/(3s)`$ because they cross the projected half. Their total is at most $`1/8`$. The combined bound is therefore
```math
\frac43W_5(D_1)-\frac16W_5(D_0)+\frac18
=0.9712918660\ldots<1.
```

In the finite quotients of order 384 or 1152, the exterior odd-radical quotient has no five-part. A member of F192 is wholly exterior with normalized index $`2\cdot5^j`$. If its true quotient factor is even it projects at index two in this finite quotient and supplies exactly the forbidden pure-five half (its remaining odd and simple factors are powers of five). If 192 occurs itself, it is universal with true normalized exterior index two, so every exterior visitor has even true quotient factor; thus the entire positive F192 ray is absent. If the finite exterior quotient has order 12 (the $`A_4`$ case), there is no index-two subgroup, so 192 itself cannot occur.
