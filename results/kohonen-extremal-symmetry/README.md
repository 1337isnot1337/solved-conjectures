# Extremal two-stamp bases are eventually asymmetric

[Kohonen, Section 1, Question 3](https://www.maths.tcd.ie/EMIS/journals/JIS/VOL17/Kohonen2/kohonen5.pdf#page=2) asks whether for every $`k\ge15`$ there is a symmetric extremal additive 2-basis of length $`k`$. The answer is **no for every sufficiently large length**. In fact the counts of stamps at the two ends must differ by a positive fraction of the size on some pair of intervals of equal length.

## Statement

Take $`A=\{0=a_0\lt a_1\lt\cdots\lt a_k=m\}`$ in the integers, with $`K=k+1`$. The range $`N`$ is the greatest integer for which $`[0,N]\cap\mathbb Z\subseteq A+A`$. Summands may coincide. An extremal basis maximizes this range at its length. A basis is admissible if $`N\ge m`$, restricted if $`N=2m`$, and symmetric if $`A=m-A`$.

Define the **discrepancy** of the two ends by

```math
 d=\frac1K\max_{0\le j\le m}
 \left|\#(A\cap[0,j])-\#(A\cap[m-j,m])\right|.
```

**Finite upper bound.** Every admissible basis with $`K\ge100000`$ satisfies

```math
 d\le10^{-6}\quad\Longrightarrow\quad
 N\lt0.402995\,K^2 .
```

**Consequence.** The [ordinary two-stamp limit and construction](https://github.com/1337isnot1337/solved-conjectures/tree/25a329bbc126b2b5b9ad210ad30cc033fa3ab6f4/research/rohrbach-finite-bases) and its [648-cell certificate](https://github.com/1337isnot1337/solved-conjectures/blob/25a329bbc126b2b5b9ad210ad30cc033fa3ab6f4/research/rohrbach-finite-bases/witness.md) give

```math
 \lim_{K\to\infty}\frac{\max_{|A|=K}\mathop{\mathrm{range}}(A)}{K^2}
 \ge\frac{35999939169432}{89293673918089}\gt0.40316 .
```

Here the maximum is over nonnegative bases containing zero. Every extremizer is admissible. Otherwise its largest element exceeds $`N`$, cannot be $`N+1`$ since zero is present, and can be replaced by $`N+1`$ to improve the range. Hence for every sufficiently large $`k`$, **every** extremizer has $`d\gt10^{-6}`$. Symmetry would give $`d=0`$.

**Stronger separation without symmetry.** We also prove that any basis with $`K\ge100000`$ and $`N\ge0.403K^2`$ has more than $`0.000004K`$ elements above $`0.500001N`$. Consequently at every sufficiently large length **no ordinary extremizer is restricted**. The [proof for asymmetric bases](restricted.md) introduces a way to control the imaginary part of a convolution square and then uses the sign argument below.

The threshold 100,000 concerns the upper bounds alone. We give no numerical threshold for the ordinary lower construction. The proof of the upper bound below is independent of that construction, which is a separate written result without independent review.

## The finite comparison

Suppose to the contrary that $`K\ge100000`$, $`d\le10^{-6}`$ and $`N\ge b_0K^2`$, where

```math
 b_0=0.402995,\qquad b=0.403,\qquad \epsilon=0.00008 .
```

Since $`N\le2m`$, we have $`m\ge b_0K^2/2\ge2\cdot10^9`$. Let $`\mu`$ be the empirical probability measure on $`a/m-1/2`$ for $`a\in A`$. Let $`\widetilde\mu`$ be its reflection about zero and $`\rho=(\mu+\widetilde\mu)/2`$. Then $`\rho`$ is symmetric and supported on $`[-1/2,1/2]`$.

**Claim.** For every even function $`g`$ on $`[-1,1]`$ with $`g(0)=0`$, $`0\le g\le2`$ and Lipschitz constant at most 9, we have

```math
 \int g\,d(\rho*\rho)\ \ge b\int_{-1}^1g(x)\,dx-\epsilon .
```

The distribution functions of $`\mu`$ and $`\widetilde\mu`$ differ by at most $`d`$ by the definition on the common grid. Those of $`\mu`$ and $`\rho`$ therefore differ by at most $`d/2`$. Convolution with a probability averages translates of distribution functions. Changing one factor at a time shows that the distribution functions of $`\mu*\mu`$ and $`\rho*\rho`$ differ by at most $`d`$.

By symmetry the integral on the left of the claim equals twice the integral on $`[-1,0]`$, since $`g(0)=0`$. On this half, replacing $`\rho*\rho`$ by $`\mu*\mu`$ costs at most $`9d`$ before doubling. Indeed write $`g(x)=-\int_x^0g'(u)\,du`$ and integrate the difference of the distribution functions against $`-g'(u)`$.

Admissibility covers every $`j=0,\ldots,m-1`$. Each gives at least two ordered representations except possibly the at most $`K`$ diagonal sums. Consequently

```math
 \int_{[-1,0]}g\,d(\mu*\mu)
 \ge\frac{2}{K^2}\sum_{j=0}^{m-1}g(j/m-1)-\frac2K
 \ge b_0\left(\int_{-1}^0g(x)\,dx-\frac{9}{2m}\right)-\frac2K .
```

Here $`2m/K^2\ge b_0`$, and the left endpoint Riemann sum after division by $`m`$ has error at most $`9/(2m)`$. After doubling, the total cost including the change from $`b_0`$ to $`b`$ is at most

```math
 18d+4/K+9b_0/m+4(b-b_0)\lt\epsilon .
```

This proves the claim.

## A sign that cannot change

Put $`g_t(x)=1-\cos(tx)`$ and define

```math
 \phi(t)=\int\cos(tx)\,d\rho(x),\qquad
 R(t)=1-2b+2b\,\frac{\sin t}{t}\qquad(t\gt0).
```

The symmetry of $`\rho`$ makes its Fourier transform real. Thus the integral of $`g_t`$ against $`\rho*\rho`$ equals $`1-\phi(t)^2`$, while $`b\int_{-1}^1g_t=1-R(t)`$. For $`t=3,9`$ the claim gives

```math
 \phi(3)^2\le R(3)+\epsilon\lt1/4,\qquad
 \phi(9)^2\le R(9)+\epsilon\lt0.481^2 .
```

The numerical estimates here and below are proved in the [elementary bounds](bounds.md). On the support of $`\rho`$ the number $`\cos(3x)`$ is between zero and one, so $`\cos(6x)=2\cos^2(3x)-1\le2\cos(3x)-1`$. Hence $`\phi(6)\lt0`$.

We now force this sign to persist. Write $`a=4.5`$. For $`6\le t\le13.5`$ apply the claim to

```math
 H_t=g_a-(a/t)^2g_t .
```

This is nonnegative on $`[-1,1]`$. Indeed for $`0\lt u\le9/4`$ and $`v\ge u`$ we have $`|\sin v|/v\le\sin u/u`$. The sinc function decreases up to $`\pi`$ by differentiation. Beyond $`\pi`$ the absolute ratio is at most $`1/\pi\lt1/3\lt\sin(9/4)/(9/4)`$. Use $`u=a|x|/2`$, $`v=t|x|/2`$ and $`g_t(x)=2\sin^2(tx/2)`$. Also $`H_t(0)=0`$, $`H_t\le2`$ and $`|H_t'|\le a+a^2/t\lt9`$.

Subtracting the two integral expressions in the claim gives

```math
 \phi(t)^2\ge R(t)+(t/a)^2\big(\phi(a)^2-R(a)-\epsilon\big)
 \ge F(t),\qquad
 F(t)=R(t)-0.019(t/a)^2 ,
```

since $`R(a)+\epsilon\lt0.019`$. The [bounds](bounds.md) give $`F(t)\gt0`$ on the entire interval, $`F(6)\gt0.350^2`$ and $`F(13.5)\gt0.266^2`$. By continuity the sign cannot change, so

```math
 \phi(6)\lt-0.350,\qquad
 \phi(13.5)\lt-0.266,\qquad
 \phi(9)\gt-0.481 .
```

## The support contradicts this sign

On $`[-1/2,1/2]`$ the final [trigonometric bound](bounds.md) is

```math
 G(x)=\cos(13.5x)+\frac{22}{15}\cos(6x)-\frac34\cos(9x)\gt-0.41.
```

But its integral against the probability $`\rho`$ is strictly below

```math
 -0.266-\frac{22}{15}\cdot0.350+\frac34\cdot0.481
 =-\frac{5023}{12000}\lt -0.41 .
```

This contradiction proves the finite upper bound and the conclusion about extremizers.

## Status

Cinna Davis directed this written proof with OpenAI Codex. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1667) records the claim and calculation. The [audit](REVIEW.md) discusses the source, prior work, exact checks and scope. No independent mathematical review has taken place.

**Lean status:** partial. [`KohonenExtremalSymmetry.lean`](../../lean/Conjectures/KohonenExtremalSymmetry.lean) proves the finite upper bound and its symmetric case, using only the standard axioms. The consequence for extremizers is proved with the ordinary lower construction as an explicit hypothesis. [@Nickrobbins95](https://prove2.me/submissions/b85119d8-92c9-40f3-9301-b7fb91e1d0be) formalized the [upper-tail theorem for restricted bases](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kohonen-extremal-symmetry/restricted.md) and its [three supporting lemmas](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/SUPPORT.md#restricted-two-stamp-bases). Prove2Me accepted all four proofs on 27 December 2026. See the [formalization scope](FORMALIZATION.md).
