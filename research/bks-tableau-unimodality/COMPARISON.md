# Estimates for arbitrary hook multisets

These estimates are for the gap left in [the initial comparison result](EARLY.md). They apply to every straight diagram. They bound individual terms in the Fourier argument, leaving an integral inequality to establish for general shapes.

## Comparing to a filled set of rows

Let $`\lambda\vdash n`$ have at most $`A`$ rows and at most $`A`$ columns. Write $`n=pA+b`$ with $`0\le b\lt A`$. For **every decreasing convex function** $`f`$ on $`[1,\infty)`$,

```math
 \sum_{h\in\lambda} f(h)\ge
 \sum_{i=0}^{p-1}\sum_{j=1}^{A} f(i+j)
       +\sum_{j=1}^{b}f(p+j).
 \tag{H1}
```

The left side counts all hooks with multiplicity. The right side sums over the cells of $`(A^p,b)`$ using the anti-hooks, where the anti-hook at $`(i,j)`$ means $`i+j-1`$. For $`A\ge n/2`$ and $`A\le n`$ this is simply the sum on the two intervals $`[1,A]`$ and $`[2,n-A+1]`$, including overlaps. In particular (H1) supplies lower bounds for the sum of exponentials of negative multiples of the hooks.

First, by [Pak, Petrov and Sokolov, *Hook inequalities*, Theorem 3.3](https://arxiv.org/pdf/1903.11828#page=6), the hooks majorize the anti-hooks of the same shape. Thus convexity allows us to replace each shape's sum over hooks by the lower bound using its own anti-hooks.

To compare anti-hooks, let $`c_j`$ count cells of anti-hook $`j`$. The sequence starts with $`1,2,\ldots`$ up to the first deficiency. For $`j\lt A`$, if $`c_j\lt j`$, then $`c_{j+1}\le c_j`$. Indeed, mark the occupied positions on the diagonal of length $`j`$. Every interior occupied position on the next diagonal needs an adjacent pair of marks. Each run of marks gives its length minus one such pairs. The two endpoint positions can occur only at marked ends. Since the marks do not fill the diagonal, these ends use distinct runs when both occur. This proves the inequality. From $`j=A`$ onwards, every position on the next diagonal needs an adjacent pair, giving $`c_{j+1}\le\max(c_j-1,0)`$.

For the diagram $`(A^p,b)`$, through $`j=A`$ the counts are
$`\min(j,p)+\mathbf 1_{\{p\lt j\le p+b\}}`$. Thereafter the positive counts decrease by one at each step until zero, with one possible extra loss of one. Indeed the first $`p`$ rows give $`\max(p-(j-A),0)`$ for $`j\gt A`$. If $`p+b\gt A`$ the last row contributes an additional mark up through $`j=p+b`$. If at some index the counts of $`\lambda`$ first fall below this comparison sequence, they can never subsequently be larger. Indeed for $`j\le A`$ such a deficiency leaves at most $`p`$ marks and fewer than $`j`$. They can only decrease weakly up to $`A`$, while the comparison stays at least $`p`$ once it has reached $`p`$. From $`A`$ on, as long as both counts are positive the comparison count usually drops by exactly one while the other drops by at least one. The only possible faster drop of the comparison count costs one extra at $`p+b+1`$ when $`b\gt0`$ and $`p+b\ge A`$. If the deficiency started by $`A`$ in that case it is still strict at $`A`$, since the comparison there has $`p+1`$ marks. A deficiency starting later is also strict when it first occurs. Thus the extra drop can at most restore equality. If the comparison reaches zero, the other count must also be zero by the same argument or the strict decrease. Both totals are $`n`$, so every cumulative count of $`\lambda`$ is at least the comparison count. This proves (H1) by monotonicity.

The use of convexity for hooks is important. In $`(4,2,2)`$ only six hooks have length at most four. The two comparison intervals for $`A=4`$ have seven entries up to four.

## A bound for each harmonic

Write $`H(z)=\sum_{h\in\lambda}z^h`$ and let $`s\gt0`$. For $`z=e^{-s+\mathrm i\theta}`$, use

```math
 r=e^{-s},\qquad a=\sinh^2(s/2),\quad
 u=\sin^2(\theta/2),\qquad c=\frac{a}{a+u}.
```

Then

```math
 H(r)-\Re H(z)
 \ge (1-c)\left(H(r)-\frac{1+a}{4(a+u)}\right).
 \tag{H2}
```

Hence in the last parentheses we may substitute (H1) with $`f(x)=e^{-sx}`$. We can also always lower bound the left side by zero.

To prove (H2), use the [hook and content identity (10)](https://github.com/1337isnot1337/solved-conjectures/blob/4c73dca64b8c596456217a779c5ec05a4c0a077b/research/bks-tableau-local-limit/HOOKS.md) with $`C(w)=\sum_{(i,j)\in\lambda} w^{j-i}`$. Completing the square gives

```math
 \Re H(e^{\mathrm i x})=\Re C(e^{\mathrm i x})
   -2\sin^2(x/2)|C(e^{\mathrm i x})|^2
 \le\frac1{8\sin^2(x/2)}
```

off multiples of $`2\pi`$. Let $`P_r(x)=(1-r^2)/|1-re^{\mathrm i x}|^2`$ be the Poisson kernel and set

```math
 K(x)=\tfrac12(P_r(x+\theta)+P_r(x-\theta))-cP_r(x).
```

Then $`K\ge0`$ and $`K(0)=0`$. Indeed, writing $`v=\sin^2(x/2)`$, the ratio of the average to $`P_r(x)`$ is at least

```math
 \frac{a+v}{a+v+u-2uv}\ge \frac a{a+u}
```

by convexity of the reciprocal. The kernel is even and smooth, so $`K(x)=O(x^2)`$ near zero.

Integrate the bound for $`\Re H`$ against $`K`$ with normalized measure on $`[-\pi,\pi]`$. By the Poisson integral formula the left side becomes $`\Re H(z)-cH(r)`$. To compute the integral on the right use

```math
 \frac1{8\sin^2(x/2)}=-\frac12\lim_{\rho\uparrow1}
 \Re\frac{\rho e^{\mathrm i x}}{(1-\rho e^{\mathrm i x})^2}.
```

Passing to the limit under the integral is valid by dominated convergence since the complex fraction has modulus at most $`1/(4\sin^2(x/2))`$. Its real part has cosine coefficients $`j\rho^j`$ for $`j\ge1`$. Thus the right side integrates to

```math
 \frac12\left(\frac{cr}{(1-r)^2}-\Re\frac{z}{(1-z)^2}\right)
 =\frac{(1+a)u}{4(a+u)^2}.
```

Rearrangement gives (H2).

## Use in the tilted quotient

For the factors $`R_j=\log(|1-z^j|/(1-r^j))`$, as in [the estimates on short hooks](HOOKS.md),

```math
 \sum_{h\in\lambda}R_h=
 \sum_{\ell\ge1}\frac{H(r^\ell)-\Re H(z^\ell)}{\ell}.
```

All the terms on the right are nonnegative. We may apply (H2) at each frequency $`\ell\theta`$ with parameter $`\ell s`$ independently. Subtracting $`\sum_{j=1}^n R_j`$ gives the negative logarithm of the normalized modulus of the tableau polynomial. The comparison works even if the diagram omits entire residue classes of hooks.

## A gap bound at every angle

There is another lower bound that costs no estimates on harmonics. Write $`\Gamma=\sum_{h\in\lambda}R_h-\sum_{j=1}^n R_j`$. If $`\lambda`$ is a nonrectangle of size $`n\ge7`$ then

```math
 \Gamma\ge\max\left(0,R_1-
 \log\coth\left(\frac{(\lfloor n/2\rfloor+1)s}{2}\right)\right).
 \tag{H3}
```

Indeed,

```math
 R_j=\tfrac12\log\left(1+
 \frac{\sin^2(j\theta/2)}{\sinh^2(js/2)}\right)
 \le \log\coth(js/2).
```

For any $`y\gt0`$ the set $`G_y=\{j\ge1:R_j\gt y\}`$ is finite. Its complement in the nonnegative integers is closed under addition. For positive nongaps this follows by adding the inequalities $`|\sin(j\theta/2)|\le\sqrt{e^{2y}-1}\sinh(js/2)`$, using subadditivity on the left and superadditivity on the right. Thus we may apply [(G1) and (G2)](EARLY.md). The excess of hooks in $`G_y`$ over integers in $`G_y\cap[1,n]`$ is always nonnegative. For $`y`$ at least the logarithm in (H3) and below $`R_1`$ the set is nonempty and its maximum is at most $`\lfloor n/2\rfloor`$, so the excess is at least one. Integrating from zero to infinity gives (H3).

[Tracking issue #1709](https://github.com/1337isnot1337/solved-conjectures/issues/1709) · [General argument](PROOF.md)
