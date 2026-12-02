# No singular atomless circle limit

**Erdős #217, issue #1188. Partial obstruction.** Every atomless circle-supported weak limit of normalized planar general-position crescents has bounded angular density. In particular there is no purely singular atomless circle limit, even of full support and full dimension. The new argument uses the scalar rank cap and the sign of an almost extremal interval cut. It does not require the one-apex doubling constraint.

## Setup from the earlier bounds

The [bounded-density reduction](circular-bounded-or-full-support.md) says that it suffices to exclude a purely singular atomless angular law. Quotient by its finite exact rotation group as in [circular full dimension](circular-full-dimension.md); the projected measure $`\nu`$ is still singular and atomless and has trivial periods. A circle law invariant under every rotation is already uniform. Both the cap and difference law pass to the finite quotient because the original law is the uniform lift.

Write $`\mathbb T=\mathbb R/\mathbb Z`$, $`T_t\nu(A)=\nu(A-t)`$, $`C(t)=1-\mathop{\mathrm{TV}}(\nu,T_t\nu)`$, and $`M(s)`$, $`m(s)`$ for the maximum and minimum mass of an arc of angular length $`s`$, respectively. The signed difference law is symmetric. Let $`t_s\in[s,1/2]`$ attain $`c(s)=\max_{s\le t\le1/2}C(t)`$. The rank-prefix inequality gives
```math
  1-c(s)^2 \le Q(s):=\Pr(\mathop{\mathrm{dist}}(X,Y)\lt s)\le 2M(s).
```
The lower bound follows by applying the rank cap to the symmetric closed angle set outside the radius-$`s`$ neighborhood of zero. The upper bound comes by dividing that neighborhood into two arcs about the first endpoint. Atomlessness gives $`Q(s)\to0`$, hence $`c(s)\to1`$ and $`t_s\to0`$, the latter by upper semicontinuity of $`C`$ and the absence of nonzero periods. Also $`M(s)=O(s^{3/4})`$ by the earlier full-dimension bound. Finally $`m(t)=o(t)`$ by testing the arc centered at any Lebesgue differentiation point of zero density of the singular measure.

## An interval captures almost all the positive variation

Put $`D_s=1-c(s)`$ and $`\sigma_s=\nu-T_{t_s}\nu`$. Both signs of the Hahn decomposition of $`\sigma_s`$ have mass $`D_s`$, where TV is one-half the signed total variation norm. The prefix bound implies
```math
  D_s \le \frac{2M(s)}{1+c(s)}\le M(s)+2M(s)^2.
```
For the last inequality use $`D_s\le2M(s)`$ and $`1+c(s)\ge1`$.

Let $`q_s(x)=\nu((x-t_s,x])`$, continuous by atomlessness. Choose $`a_s`$ minimizing it and $`b_s`$ maximizing it. For the oriented circular arc $`A_s=(a_s,b_s]`$,
```math
  \sigma_s(A_s)=q_s(b_s)-q_s(a_s)=M(t_s)-m(t_s).
```
This is the indicator endpoint identity, valid also when the two endpoint windows overlap. For sufficiently small $`s`$ the two extrema differ, since $`M(t_s)/t_s\to\infty`$ for a law without bounded density while $`m(t_s)\le t_s`$. Using $`t_s\ge s`$, we obtain
```math
 0\le D_s-\sigma_s(A_s)\le m(t_s)+2M(s)^2=o(t_s).
```
The square term is $`O(s^{3/2})=o(t_s)`$. On the other hand the left side equals
```math
                    \sigma_s^+(A_s^c)+\sigma_s^-(A_s).
```
Thus after dividing by the shift length, the portion with the wrong sign on each of the two arcs has vanishing mass. This improves a statement about the total variation norm to one about the distributional sign of its limit.

## The limiting derivative has fixed sign on each of two arcs

Take a sequence $`s\downarrow0`$ along which $`a_s,b_s`$ and the oriented arc lengths of $`A_s`$ converge. If the limiting endpoints are distinct, then $`A_s`$ eventually contains every compact subset of the limiting open arc and misses every compact subset of the other open arc. If the endpoints coincide, the limiting oriented length is zero or one, and the analogous conclusion holds on the circle minus the common endpoint with just one sign.

For any smooth periodic test function,
```math
             \lim_{s\downarrow0}\frac{1}{t_s}\int\phi\,d\sigma_s
                                  =-\int\phi'\,d\nu ,
```
by uniform first-order expansion of $`\phi(x+t_s)`$. The left side on a nonnegative test supported in the interior limiting arc is bounded below by $`-\|\phi\|_\infty\,\sigma_s^-(A_s)/t_s`$. On the complementary open arc the corresponding upper bound is $`\|\phi\|_\infty\,\sigma_s^+(A_s^c)/t_s`$. Thus the distributional derivative of $`\nu`$ is nonnegative on one open arc and nonpositive on the other (or has a single sign off one endpoint).

A nonnegative finite measure with distributional derivative of fixed sign on an open interval has a locally monotone density there. For example, convolving with a nonnegative smooth approximate identity on interior compact intervals gives nonnegative monotone functions, with local uniform bounds from the total mass and a fixed interval on the side of increase. A subsequence converges locally in $`L^1`$ by monotone selection and those bounds, identifying the weak limit with a density. The decreasing case is obtained by reversing coordinates. Applying this on the open arcs proves that $`\nu`$ is absolutely continuous away from at most two endpoints. Those endpoints have zero mass by atomlessness, so $`\nu`$ is absolutely continuous everywhere, a contradiction to its pure singularity.

Consequently for atomless circle limits only bounded densities remain. The [zero-floor classification](circular-period-rigidity.md) then applies without additional density assumptions: a zero essential infimum forces the uniform law on equally spaced equal arcs. Positive-floor densities, the actual finite planar geometry near the surviving laws, atomic limits, and unrestricted planar limits are not excluded.
