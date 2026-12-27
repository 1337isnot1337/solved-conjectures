# Smoothing the width in products of Euclidean nets

Research by OpenAI Codex for Cinna Davis on https://github.com/1337isnot1337/solved-conjectures/issues/3040. Naor asks for the order of the extension cost from arbitrary subsets of Euclidean space to arbitrary Banach targets in https://arxiv.org/pdf/2112.11523v5#page=11. The known general bounds are a fourth root and a square root of the dimension. The result below concerns a restricted family. It does not improve either general bound.

**Theorem.** Let $`A_i`$ be a nonempty $`r_i`$-separated subset of a closed convex set $`K_i\subseteq\mathbb R^{n_i}`$, where $`r_i>0`$ and $`n_i\ge1`$. Suppose every point of $`K_i`$ is within $`\Lambda r_i`$ of $`A_i`$. Put

```math
 A=\prod_{i=1}^m A_i,\qquad
 d=\sum_{i=1}^m n_i,\qquad k=\max_i n_i,\qquad
 1\le\Lambda\le\sqrt d .
```

There are linear Lipschitz extension operators from $`A`$ to $`\mathbb R^d`$ for every Banach target with loss at most

```math
 C L,\qquad
 B=\max(\Lambda,\sqrt{\Lambda}\, k^{1/4}),\qquad
 L=(\Lambda B\sqrt d)^{1/3}. \qquad (1)
```

They integrate the data against probability measures on $`A`$. In particular, for bounded $`\Lambda`$ the upper bound is $`C_\Lambda d^{1/6} k^{1/12}`$. This interpolates between the sixth-root order for the integer grid reported at https://arxiv.org/pdf/2112.11523v5#page=141 and the fourth-root order for single nets. For the latter compare Y. Ma's convex net estimate at https://doi.org/10.5281/zenodo.24771428. The factor spacings may have arbitrarily large ratios. No optimality is claimed here for intermediate block sizes.

The proof smooths the center and the width of a rounding distribution in separate variables. A changing center always uses a large width. A changing width is implemented by interpolating between discrete steps. The marginal cost of one step is then bounded in terms of the covering radius, even when many steps are needed.

## 1. A family of rounding laws in one block

Omit the index, writing $`n,r,K`$ for its dimension, separation and convex set. Let $`P`$ denote metric projection onto $`K`$ and $`q`$ a Borel nearest-anchor choice on $`K`$. Such a choice exists by countability and closedness of the separated set. Put

```math
 \ell=r\min(\Lambda/\sqrt n,1),\qquad
 J=\left\lceil n^{1/4}/\sqrt{\Lambda}\right\rceil,\qquad h=J\ell .
```

These parameters satisfy

```math
 \ell\sqrt n\le\Lambda r,\quad
 J\Lambda\le 2B,\quad h\le2r,\quad
 h\sqrt n\le2Br,\quad \Lambda^2 r^2/h\le\Lambda B r .
 \qquad (2)
```

Indeed, if $`n\le\Lambda^2`$ then $`J=1`$ and $`h=r`$. Otherwise $`n^{1/4}/\sqrt\Lambda\le J\le2 n^{1/4}/\sqrt\Lambda`$.

For a center $`z\in\mathbb R^n`$ and scalar $`t`$ let $`\alpha(t)`$ be zero up to $`r/4`$, one from $`3r/4`$ onward and linear between. Take an independent uniform $`U`$ on $`[0,1)`$ and standard Gaussian $`G`$ in $`\mathbb R^n`$. Use the law of

```math
 R(z,t)=q\big(P(z+\ell N(t)G)\big),\qquad
 N(t)=\lfloor J\alpha(t)+U\rfloor .
```

At the largest width, for $`t,t'\ge3r/4`$, there is a coupling with

```math
 \mathbb E|R(z,t)-R(z',t')|^2
 \le C\big(|z-z'|^2+\Lambda B r|z-z'|\big). \qquad (3)
```

To see this write $`a=|z-z'|`$. Couple the Gaussians of width $`h`$ by using identical orthogonal components and matching their one-dimensional laws in the displacement direction on the common mass. For $`a\le h`$ the unmatched probability is at most $`Ca/h`$ and the contribution of the unmatched parts to the squared distance at the input is at most $`Cah`$. Indeed for the one-dimensional Gaussian density $`p_h`$,

```math
 \int (1+u^2/h^2)|p_h(u)-p_h(u-a)|\,du
 \le \int_0^a\int (1+u^2/h^2)|p_h'(u-v)|\,du\,dv
 \le Ca/h .
```

This controls the second moments of both unmatched measures about the same origin, so any coupling of the remaining mass works. After nonexpansive projection and nearest rounding there is at most an additional $`2\Lambda r`$ of displacement on mismatches only. For $`a>h`$ simply translate the same Gaussian sample, using $`1\le a/h`$ for the mismatch probability. Thus the cost is at most $`C(a^2+ah+\Lambda^2r^2a/h)`$. Apply (2).

For a fixed center and arbitrary widths, common $`U,G`$ give

```math
 \mathbb E|R(z,t)-R(z,t')|^2
 \le C\big(B^2|t-t'|^2+\Lambda B r|t-t'|\big). \qquad (4)
```

Indeed, writing $`v=J|\alpha(t)-\alpha(t')|`$, the integer difference has absolute value one of the two nearest bracketing integers to $`v`$ and mean absolute value $`v`$. Its second moment is at most $`v^2+v`$ and its nonzero probability at most $`v`$. Thus the cost is bounded by $`C(n\ell^2(v^2+v)+\Lambda^2r^2 v)`$. Now $`v\le2J|t-t'|/r`$ and (2) proves (4).

## 2. Preparing the two variables

For each block choose a smooth map $`b(x)`$ equal to the nearest anchor $`a`$ in the ball of radius $`r/8`$ about $`a`$, and equal to $`x`$ outside the balls of radius $`r/4`$. In between use $`a+\chi(|x-a|/r)(x-a)`$, with a fixed smooth cutoff in $`[0,1]`$. Choose a smooth scalar $`\tau(x)`$ equal to zero on the balls of radius $`r/32`$, and $`r`$ outside the balls of radius $`r/16`$, using a similar radial cutoff. The balls within each collection are disjoint and both derivatives have absolute bounds.

Fix a scale $`s>0`$. In blocks with $`s\ge r/8`$ replace $`\tau`$ by the constant $`r`$ and use the maximal width for all $`t`$, regardless of its value. In other blocks retain both definitions. Restore indices and put

```math
 c_s(x)=(b_i(x_i),\tau_i(x_i))_{i=1}^m,\qquad
 \delta_i=\mathop{\mathrm{dist}}(x_i,A_i),\qquad
 \delta=\mathop{\mathrm{dist}}(x,A) .
```

The derivative of $`c_s`$ has bounded norm. A changing variable in a block requires $`\delta_i\ge r_i/32`$. In a block where the center has a nonzero derivative the scalar derivative vanishes, and all width arguments within distance $`s`$ of the prepared scalar yield maximal width. In a block where the scalar derivative is nonzero the center derivative vanishes. These two assertions hold also for the blocks modified at this scale.

Let $`f`$ be real 1-Lipschitz data on $`A`$ and $`g_s`$ its average under the independent rounding laws in the blocks. This is a function of $`y=(z_i,t_i)_i`$. Let $`Z`$ have $`d+m`$ independent coordinates of density $`p(u)=\cos^2(\pi u/2)`$ on $`[-1,1]`$, zero elsewhere. Put

```math
 F_s(x)=\mathbb E g_s(c_s(x)+sZ).
```

For a nearest anchor $`a`$ to $`x`$,

```math
 |F_s(x)-f(a)|\le C(B\delta+s\sqrt d). \qquad (5)
```

Indeed $`|q(P(y))-a_i|\le2|y-a_i|`$ in each block for any input $`y`$. The prepared center differs from $`a_i`$ by at most $`C\delta_i`$. The outer noise costs at most $`s\sqrt{n_i}`$. The inner Gaussian has root mean squared displacement at most $`h\sqrt{n_i}`$. If $`s\ge r_i/8`$ this is at most $`16s\sqrt{n_i}`$. Otherwise it is zero for $`\delta_i\le r_i/32`$, and at most $`64 B\delta_i`$ in the remaining case by (2). Summing second moments proves (5).

## 3. The derivative at a fixed scale

For fixed $`x`$ call the coordinates in the nonzero derivative blocks active as follows. In a changing center use all $`n_i`$ center coordinates and in a changing scalar use its single coordinate. Do not include any other coordinates. For any $`y,y'`$ in the cube of coordinate radius $`s`$ about $`c_s(x)`$ differing only on active coordinates,

```math
 |g_s(y)-g_s(y')|^2
 \le C\big(B^2|y-y'|^2+\Lambda B\,\delta |y-y'|\big).
 \qquad (6)
```

Couple each block separately using (3) for moving centers and (4) for moving scalars, matching unchanged blocks identically. The total cost is the sum of the block costs. In the linear terms apply Cauchy–Schwarz and $`\sum_{\mathrm{active\ blocks}}r_i^2\le32^2\delta^2`$. The Lipschitz property and Jensen give (6).

Condition on all inactive noise coordinates. Write $`M^2=B^2+\Lambda B\,\delta/s`$. By (6) the restriction of $`g_s`$ to the remaining cube satisfies

```math
 |g_s(y)-g_s(y')|\le C M (|y-y'|+s).
```

It differs by at most $`CMs`$ from a $`CM`$-Lipschitz scalar function, by taking the infimum of $`g_s(y')+CM|y-y'|`$ over the cube. The conditional variance of $`g_s`$ is therefore bounded by $`CM^2s^2`$. Indeed the product of the scaled densities satisfies a Poincaré inequality with constant $`s^2`$. In one unscaled coordinate bound the variance by the second moment around the value at zero. Use $`|u(t)-u(0)|^2\le |t|\int_{[0,t]}|u'|^2`$ with unordered endpoints and the monotonicity of $`p`$ away from zero, then integrate by Fubini. The product bound follows by successive conditioning, or by bounding variance by the sum of expected conditional variances in individual coordinates using the martingale differences.

Differentiating the outer convolution in an active unit direction $`v`$ pairs $`g_s`$ with the score

```math
 -s^{-1}\sum_j v_j p'(Z_j)/p(Z_j).
```

This has conditional mean zero and second moment $`\pi^2/s^2`$. The kernel is continuously differentiable with compact support and $`g_s`$ is locally bounded and measurable, so this differentiation is valid. The variance bound and Cauchy–Schwarz give a derivative at most $`CM`$ after averaging the other coordinates. The range of $`Dc_s(x)`$ is contained in the active space. Hence

```math
 \|D F_s(x)\|^2\le C(B^2+\Lambda B\,\delta/s). \qquad (7)
```

## 4. Interpolation

For $`\delta>0`$ take a power of two $`u`$ with $`u\le\delta\le2u`$, and set

```math
 s=Lu/\sqrt d,\qquad \theta=\delta/u-1,\qquad
 F=(1-\theta)F_s+\theta F_{2s}.
```

Set $`F=f`$ on $`A`$. Since $`B^2\le\Lambda\sqrt d`$, (1) implies $`B\le L`$. On the layer, (7) gives a derivative bound $`CL`$ for each term before interpolation, and the same holds wherever $`\delta\le4u`$. The difference of the two fixed-scale values is at most $`CLu`$ by (5), while $`\theta`$ has Lipschitz constant $`1/u`$ on the layer.

For a local bound away from $`A`$ take a ball on which the distance varies by a factor less than two. On a chord joining points in the same layer the fixed-scale derivative bound just obtained applies throughout. For adjacent layers split the chord where the distance takes the common endpoint value. The two formulas there agree. This proves local Lipschitz control by $`CL`$. The trace follows from (5) by continuity. Subdivide a segment away from $`A`$ using compactness, or use its first and last contacts with $`A`$ and continuity to get the global bound.

All choices of laws and coefficients are independent of the scalar data. Each output is integration against a Borel probability measure of finite first moment on the countable product set $`A`$, using point masses at anchors. Integrating Banach-valued data and testing against real continuous linear functionals of norm one proves the operator statement.

## Verification

An independent OpenAI Codex session checked the written proof on 27 December 2026. The scope included both couplings, the sets of coordinates on which the two variables change, the conditional variance and score bounds, and the interpolation. The reviewed text before this note had SHA256 49a0b25cc246117ad5211770bc446e568ec57114226c5d06c49efffcf5b458d0. The check did not assess priority or formalize the proof.
