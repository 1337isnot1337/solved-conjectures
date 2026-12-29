# The finite-time Hilbert–Schmidt pressure of the biased affine walk

On $`\mathbb F_p`$ choose one of $`u\mapsto xu+b`$ or its inverse, with a fair bit $`b`$ and forward probability $`e^s/(2\cosh s)`$. Let $`P_s`$ be the transition operator, $`q`$ the order of $`x`$, and $`D_t=(\|P_s^t\|_{\mathrm{HS}}^2-1)/(p-1)`$ the average squared singular value on mean-zero functions. Replacing $`x`$ by an indeterminate $`T`$ gives the formal affine walk. Write $`G_t^*(s)`$ for the probability that two independent formal walks produce the same affine map, and $`\gamma=1/\cosh s`$.

The limit $`I(s)=-\lim_{t\to\infty}t^{-1}\log G_t^*(s)`$ exists at every bias. Below we compute it by finite integrals with an explicit approximation in the spatial width. There is a critical $`s_{\mathrm{tr}}`$ such that

```math
 \begin{aligned}
 I(s)&=2\log\cosh s && (|s|\le s_{\mathrm{tr}}),
 \\ I(s)&\lt 2\log\cosh s && (|s|>s_{\mathrm{tr}}),
 \\ \tfrac12\log(25/(2\sqrt{10}))&\le s_{\mathrm{tr}}\le
                  \tfrac12\log(81/(8\sqrt6)).
 \end{aligned}                                                          \tag{1}
```

The endpoints are approximately $`0.68722`$ and $`0.70956`$. For fixed bias and $`t\to\infty`$ with $`t=O(\log p)`$, almost all generators of **each** order $`q>2t`$ satisfy $`-\log D_t/t=I(s)+o(1)`$ whenever $`\liminf(\log\varphi(q))/t>I(s)`$. At any fixed $`|s|>s_{\mathrm{tr}}`$ and $`2t\log\cosh s\le\log p`$, **every** multiplier satisfies $`D_t\ge\gamma^{2t}e^{c_st}`$ for large $`t`$. Thus even a spectral radius bounded by $`\gamma`$ would give a wrong exponential prediction for the squared trace at these times.

## Two paths with a common final height

A formal word gives $`u\mapsto T^H u+F(T)`$. Its height is a nearest-neighbor walk on $`\mathbb Z`$. At a forward crossing of the edge $`(j,j+1)`$ the intercept gains $`bT^j`$; at a backward crossing it gains $`-bT^j`$. For each edge choose independent $`U_j`$ uniform on $`[0,1]`$, put $`m_j=|\cos(\pi U_j)|`$, and let $`J`$ be the symmetric nearest-neighbor matrix with edge entries $`m_j/2`$. Orthogonality on the torus of the Laurent coefficients gives the exact formula

```math
 \gamma^{-2t}G_t^*(s)=\sum_{|h|\le t}e^{2sh}\,\mathbb E[J^t(0,h)^2].    \tag{2}
```

Indeed an unbiased direction path contributes its probability times the product of the moduli $`m_j`$ over its crossings. Its phase depends only on its endpoint, since opposite crossings on each edge have conjugate phases and net crossing counts are fixed by $`h`$. At equal final height the phases cancel. Changing the direction bias multiplies each path weight by $`\gamma^t e^{sh}`$. The formal group collision is supermultiplicative in $`t`$, by requiring equality separately in two successive blocks. Hence the logarithmic limit exists.

For $`0<z\le1`$ let $`B_l(z)`$ be the expected weight of an unbiased walk from zero up to its first hit of $`l`$, killed if it reaches $`-1`$. Each step on edge $`j`$ contributes the additional factor $`zm_j`$. Define $`b_l(z)=\mathbb E B_l(z)^2`$ and $`b(z)=\sup_{l\ge1} b_l(z)^{1/l}`$. Concatenation of these killed walks uses independent sets of edge weights, so the supremum is also the limit. In fact

```math
 b_l(z)^{1/l}\le b(z)\le(l+1)^{2/l}b_l(z)^{1/l}.                      \tag{3}
```

To remove killing at $`-1`$, sum the left excursions from zero, each of total weight at most $`1/2`$, including its first step. The Green function for visits to zero before hitting either $`-1`$ or $`l`$ is at most $`2l/(l+1)`$. Without any discount or edge weights this follows from the probability $`1/(2l)`$ to exit right before returning and $`1/2`$ to exit left. Thus the weight of first hitting $`-1`$ and returning before hitting $`l`$ is at most $`l/(l+1)`$. Restarting at each return bounds the unrestricted first-hit weight $`A_l(z)`$ by $`(l+1)B_l(z)`$. First passage across $`k`$ consecutive $`l`$-blocks factors in a fixed environment. Replacing each unrestricted block by its killed upper bound gives $`b_{kl}(z)\le[(l+1)^2 b_l(z)]^k`$, proving (3).

## Recovering the temporal exponent

Set
```math
 z_c=\inf\big(\{z\in(0,1]:e^{2|s|}b(z)>1\}\cup\{1\}\big).
 \qquad I(s)=2\log(z_c\cosh s),\qquad s_{\mathrm{tr}}=-\tfrac12\log b(1).    \tag{4}
```

To prove the formula, note that $`b(z')\ge(z'/z)^2 b(z)`$ for $`z'\ge z`$, since a passage across $`l`$ sites takes at least $`l`$ steps. Also $`b(z)\le z^2`$ and $`b(z)\uparrow b(1)`$ as $`z\uparrow1`$ by monotone convergence in each finite block and then the supremum. If $`z<1`$ and $`e^{2|s|}b(z)<1`$, the fixed-time weight $`z^t J^t(0,h)`$ is bounded by the unrestricted first-hit weight: sum over first-hit times and use that the remaining fixed-time survival probability is at most one. Reflection treats $`h<0`$. Equations (2) and (3) now bound $`z^{2t}\gamma^{-2t}G_t^*(s)`$ by a convergent sum of $`O((1+|h|)^2(e^{2|s|}b(z))^{|h|})`$.

Conversely, if $`e^{2|s|}b(z)>1`$, some width $`l`$ and finite time bound $`T_0`$ still have $`e^{2|s|l}\mathbb E[B_{l,\le T_0}(z)^2]>1`$. Concatenate $`k`$ such passages in the direction of $`s`$. The product of their weights is bounded by $`\sum_{t\le kT_0}z^t J^t(0,\pm kl)`$, taking the sign of $`s`$. Cauchy–Schwarz over times and independence in the disjoint blocks show that $`\sum_{t\le kT_0} z^{2t}\gamma^{-2t}G_t^*(s)`$ is at least the $`k`$th power of that number greater than one divided by $`kT_0+1`$. The limiting exponential rate of this sequence of summands is therefore positive.

Finally, under unbiased directions the probability to stay inside $`[-L,L]`$ for $`t`$ steps and end with $`sH\ge0`$ is at least $`\frac12\cos(\pi/(2L+2))^t`$, by the first Dirichlet eigenfunction and reflection. After tilting, the retained mass is at least $`\gamma^t e^{-O(t/L^2)}/2`$ and takes at most $`(2L+1)(2t+1)^{2L}`$ affine-map values. Cauchy–Schwarz with $`L=\lceil(t/\log(2t))^{1/3}\rceil`$ gives the lower bound below for every bias. At $`|s|\le s_{\mathrm{tr}}`$ the preceding upper first-hit estimate applies at $`z=1`$ when the sum is truncated at $`|h|\le t`$ in (2). Consequently

```math
 \gamma^{2t}\exp[-O(t^{1/3}\log^{2/3}(2t))]
 \le G_t^*(s)\le O((t+1)^3)\gamma^{2t}
 \qquad (|s|\le s_{\mathrm{tr}}).                                           \tag{5}
```

The confinement bound supplies the endpoint $`z_c=1`$ in (4). The strict increase and the two estimates for $`z<1`$ give (4) in every other case. [Direction paths and the confinement bound](forward-bias-and-collisions-on-the-four-edge-affine-graph.md#conditioning-on-the-directions)

## An explicit critical drift from one variable

At discount $`z=1`$ the killed first-hit ratios can be computed from the preceding edge. Start with $`y=0`$; on an edge of modulus $`m`$, multiply by $`m/(2(1-y))`$ and update $`y\mapsto m^2/(4(1-y))`$. Indeed each failed left excursion contributes the preceding edge's down-step weight times its first-hit weight back to the current site; their product is $`y`$. Summing repeated excursions before the successful up-step gives the ratio. The state stays in $`[0,1/2]`$. Consequently $`b_l(1)=(\mathcal T^l1)(0)`$, where

```math
 (\mathcal Tf)(y)=\mathbb E\!\left[
    \frac{m^2}{4(1-y)^2}\,
    f\!\left(\frac{m^2}{4(1-y)}\right)\right].
```

Replacing $`m`$ by $`zm`$ computes the other $`b_l(z)`$ in (3). Use the positive bounded function $`f(y)=(1-3y/2)^{-2}`$. The integral $`\mathbb E[(1-a m^2)^{-1}]=(1-a)^{-1/2}`$ for $`a<1`$ follows by substituting the tangent on a quadrant. Differentiate to obtain

```math
 \frac{\mathcal Tf(y)}{f(y)}
   =\frac{(1-3y/2)^2}{8\sqrt{1-y}\,(5/8-y)^{3/2}} .
```

The only interior critical point is $`y=2/5`$. Its value is $`8\sqrt6/81`$, and the values at zero and $`1/2`$ are $`2\sqrt{10}/25`$ and $`1/4`$, respectively. Iteration between the minimum and maximum, using $`1\le f\le16`$, bounds $`b(1)`$ between those two extrema. This proves the explicit bracket in (1).

In fact $`I(s)<\log2`$ at every fixed finite bias. For $`\cosh s\le\sqrt2`$ use (1), with strictness at equality since $`s_{\mathrm{tr}}<0.71`$. Otherwise tilt each independent edge modulus by density $`2m^2`$ and put $`y_0=0`$, $`y_{i+1}=z^2m_i^2/(4(1-y_i))`$. The recurrence gives $`b_l(z)=(z^2/8)^l\mathbb E_{\mathrm{tilt}}\prod_{i<l}(1-y_i)^{-2}`$. Now $`\mathbb E_{\mathrm{tilt}}m^2=3/4`$. By independence and convexity, the means of $`y_i`$ dominate the iterates from zero of $`y\mapsto3z^2/(16(1-y))`$, which tend to the smaller fixed point. Jensen's inequality for the exponential of the sum and for $`-\log(1-y_i)`$ gives

```math
 b(z)\ge\frac{z^2}{2(1+\sqrt{1-3z^2/4})^2}.
```

Put $`w=e^{-2|s|}`$ and $`z=2\sqrt{2w}/(1+3w/2)<1`$. The last bound equals $`w`$ there, so $`z_c\le z`$ by strict increase and (4). It follows that $`I(s)\le\log2+2\log((1+w)/(1+3w/2))<\log2`$. In particular the generator conclusion applies at the full width $`t=\lceil\log_2p\rceil`$ to every order with $`\varphi(q)=p^{1-o(1)}`$, including primitive roots at every prime.

## How many generators realize the formal exponent?

Let $`G_t(s;x)`$ be the probability that the two resulting affine maps on the prime field coincide. Averaging their agreement over the input gives the finite identity

```math
 D_t=\frac{pG_t(s;x)-\Pr(x^H=x^{H'})}{p-1}.                            \tag{6}
```

Two maps with different slopes agree at exactly one input. For $`p>2t`$ there is also an every-prime estimate, uniform over orders greater than $`2t`$:

```math
 0\le G_t(s;x)-G_t^*(s),\qquad
 \sum_{\mathop{\mathrm{ord}}(x)>2t}(G_t(s;x)-G_t^*(s))
       \ll_s 1+|\tanh s|\sqrt t.                                       \tag{7}
```

On this range equality of slopes requires the same integer height. A formally distinct pair at equal height has a nonzero Laurent intercept difference modulo $`p`$, because all its integer coefficients are at most $`2t`$ in magnitude. Its number of nonzero roots is at most the length of the interval spanning both height walks. This length is bounded by twice the sum of their maximum absolute displacements. The expected maximum for one path is at most $`|\tanh s|t+2\sqrt t`$ by centering its increments and the maximal $`L^2`$ inequality. Conditional on that path, the probability of reunion at its final height is $`O_s(t^{-1/2})`$ by the binomial point-mass bound for the independent second path. Summing the root count proves (7).

In particular at most $`O_s((1+|\tanh s|\sqrt t)/G_t^*(s))`$ multipliers in (7) more than double the formal collision. If $`\liminf(\log\varphi(q))/t>I(s)`$, these are a vanishing fraction of the generators, and $`1/p=o(G_t^*(s))`$. Equation (6) proves the stated exponent. On the plateau (5) bounds the exception count by $`\gamma^{-2t}\exp(O_s(t^{1/3}\log^{2/3}(2t)))`$. Above the plateau the strict inequality in (1) gives $`G_t^*(s)\ge\gamma^{2t}e^{2c_s t}`$ for all sufficiently large $`t`$ and some $`c_s>0`$. Every formal equality specializes, at any order. Under $`2t\log\cosh s\le\log p`$ the subtraction in (6) therefore still leaves $`D_t\ge\gamma^{2t}e^{c_st}`$. This lower bound applies to each multiplier separately, including the generators excluded by the counting estimate.
