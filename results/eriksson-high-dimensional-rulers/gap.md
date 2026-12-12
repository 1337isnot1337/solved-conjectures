# A lower bound on the gap

Write $`\alpha_d=c_d/2^{d/2}`$. The [discrete proof](PROOF.md) gives the limit and an exponential upper bound on the gap. In the other direction, we can improve the face-corner bound by a definite amount for **every** finite dimension. This supplementary conclusion for discrete rulers uses [Eriksson, Theorem 2.4](https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/ARR-2026-4XQ0BJWKA39NQRY9-v1.pdf). Specifically, we use the direction $`c_d\le M_d`$ of that preprint, with $`M_d`$ the infimum of the masses of nonnegative measures on $`[0,1]^d`$ whose difference measures dominate Lebesgue measure on $`[-1,1]^d`$.

We obtain

```math
\sqrt 2\,2^{-d-3}\ \le\ \sqrt 2-\alpha_d
\ \le\ \sqrt 2\,e^{-d/7682400}.
```

Thus the logarithm of the reciprocal gap has order $`d`$. We do not determine its leading coefficient.

## Construction

Let $`B`$ be the uniform probability measure on the $`2^d`$ corners, and let $`G`$ be the measure with density on the unit cube given by

```math
g(x)=1-\tfrac14 h(x),\qquad
h(x)=\prod_{j=1}^d 2\min(x_j,1-x_j).
```

Take $`\mu=2^{(d-1)/2}(B+G)`$. Write $`\widetilde\nu`$ for reflection of a measure through the origin. We check $`\mu*\widetilde\mu`$ at almost every $`t\in[-1,1]^d`$, so assume all $`0\lt |t_j|\lt1`$.

In $`G*\widetilde B`$ there is exactly one corner $`b`$ for which $`b+t`$ lies in the cube. The density there is $`2^{-d}g(b+t)`$. Similarly the other cross term has the same density by reflection. The function $`g`$ is invariant under reflections of any subcollection of coordinates about $`1/2`$. Thus after scaling by $`2^{d-1}`$ the two terms together give $`g(|t_1|,\ldots,|t_d|)`$. Their deficit from one is at most

```math
\tfrac14\,2^d\prod_j(1-|t_j|).
```

As $`g\ge3/4`$, the scaled $`G*\widetilde G`$ term gives at least $`(9/16)2^{d-1}\prod_j(1-|t_j|)`$ by the volume of overlap of two cubes. This covers the deficit. The remaining atomic term is nonnegative, so the claimed measure domination holds.

Each tent factor in $`h`$ has integral $`1/2`$. It follows that

```math
M_d\le \|\mu\|=2^{(d-1)/2}(2-2^{-d-2})
=2^{d/2}\sqrt 2\,(1-2^{-d-3}).
```

This last inequality for the continuous problem is unconditional. Neither this construction nor the preprint's transfer is used in the proof of Conjecture 4.3.
