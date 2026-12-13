# Finiteness in terms of degree and girth

**Theorem.** Every connected $`(s,c,a,k)`$-graph with $`c\gt1`$ is finite if

```math
 \begin{cases}
 k\le 2s^2+1 & (s\text{ even or }s=3),
 \\ k\le 3s^2/2+1 & (s\ge5\text{ odd}).
 \end{cases}
```

For $`c=2`$, another sufficient condition, uniform in $`k`$, is $`a\le 2s-3`$ for even $`s\ge4`$ or $`11a\le8s-11`$ for odd $`s\ge5`$. In particular, at every fixed $`a`$ the conjecture holds at all sufficiently large scales, independently of the degree. For $`c=2,a=3`$ the conclusion holds at **every** scale by the [small-count argument](TWO.md).

The scale $`s`$ specifies girth $`2s-1`$ or $`2s`$. See the [definitions](HARMONIC.md) and [Terwilliger’s conjecture as stated by Chen](https://arxiv.org/pdf/2610.36620v2#page=6). Chen’s Theorem 1.10 already gives the conclusion for $`s\gt2,c\gt2`$ except $`(4,3)`$. The new work here is for $`c=2`$ and for that exception. We obtain a bound on diameter for each fixed tuple by contradiction, without an explicit formula for it. These are partial results.

## 1. A stronger criterion at two

Take $`s\ge4`$, $`c=2`$, $`a\ge4`$, $`r=k-1\gt a`$. Put

```math
 L=(2\lfloor s/2\rfloor-1)(a-1)+3,\qquad X=(11a^2-16a+9)/8,\qquad Y_0=2a^2-2a+1.
```

**Criterion.** Either one of the following comparisons in its indicated parity suffices for finiteness.

```math
 \begin{aligned}
 L&\ge\frac{a^2/2}{1+(a-2)^2/(4r)} &&(s\text{ even}),
 \\ L&\ge\min\left(X,\frac{rY_0}{r+Y_0}\right) &&(s\text{ odd}).
 \end{aligned}                                                   \qquad (1)
```

This also covers $`s=4,a=6`$ for every $`k`$. We prove the even and odd criteria using the same comparison of nonbacktracking path variances. An extra test on the middle layer in the [odd case](ODD.md) accounts for the different fraction there. The argument uses the incidence operators of [Chen, Sections 5.3–5.5](https://arxiv.org/pdf/2610.36620v2#page=40).

Use the [limit lemma](HARMONIC.md) to take a nonconstant harmonic function of bounded slope under the contrary assumption. We work at an arbitrary root, with the notation of that page. Thus $`\ell=s-1`$, $`Z`$ is the sphere at depth $`\ell`$, $`z`$ is the function there and $`v`$ its values at depth $`s`$ after subtracting the root value. Both counting inner products are divided by $`|Z|`$. Set $`q=\lfloor s/2\rfloor`$, $`p=a-c`$ and for each index $`i`$ use $`m=s-i`$. We seek coefficients for which

```math
 0=\frac cr\|v\|^2+\frac ar\|z\|^2-m_s
 \ \ge\ \sum_{i=1}^s K_i d_i .                                 \qquad (2)
```

Here $`d_i`$ is the mean square of the $`i`$th martingale difference and $`m_s`$ is the mean square value on a path of length $`s`$, allowing its last step within $`Z`$. By the sign test in [Section 3](HARMONIC.md#3-a-sign-test-for-the-variances) it suffices to have one change of sign from positive to negative and

```math
 \mathcal D=\frac{K_1}{1-r^{-2}}+\sum_{i=2}^s K_i\gt0.             \qquad (3)
```

## 2. Projection at the middle

For now take either parity and $`c=2`$ or $`3`$, $`a\gt c`$. Let $`E=E_q`$ project onto the depth-$`q`$ ancestor functions and let $`H=EFE`$ on the mean-zero part of its range. Recall $`J_i=E_i-E_{i-1}`$. By (4) of [the layer calculation](HARMONIC.md#4-operators-near-the-last-sphere), $`H`$ acts by $`e=-a/r`$ on $`J_1`$, by zero on $`J_2,\ldots,J_{q-1}`$, and preserves $`J_q`$. At odd scale it acts by zero on $`J_q`$ too if $`q\gt1`$. In general $`\|H\|\le a`$.

Write $`\zeta=(I-E)z`$. Apply $`E`$ to $`Pv+Fz=rz+\delta`$ and move $`HEz`$ to the right. We obtain a linear equation for $`v,\zeta`$. Its row Gram operator on the indicated subspace is

```math
 E[PP^\top+F(I-E)F]E
 =rI-(c-1)J_1+pH-H^2 .                                       \qquad (4)
```

For $`2q=s`$ this is immediate from the same layer calculation. For $`2q=s-1`$ use its second identity with $`i=q,j=q+1`$ and average back to depth $`q`$.

On $`J_i`$ with $`i\le q`$ the right side of the linear equation is

```math
 (r b_{m+1}I-b_m H)D_i,\qquad m=s-i,
```

since $`J_i\delta=r^{1-m}D_i`$. Here and below $`D_i`$ is the martingale difference lifted to $`Z`$ when $`i\le\ell`$, with squared norm $`d_i`$. On an eigenvector of $`H`$ of eigenvalue $`x`$ write $`r_i=k-c`$ for $`i=1`$ and $`r_i=r`$ otherwise. The corresponding scalar of (4) is $`r_i+px-x^2`$. Rows in this orthonormal basis are orthogonal, so the standard least-squares bound on $`\|v\|^2+\|\zeta\|^2`$ uses the squared coefficient divided by this scalar. If the scalar vanishes, the equation forces the corresponding component of $`D_i`$ to vanish since $`r\gt a`$. At $`i=1`$ the denominator is positive, as $`k-c+pe-e^2=(r-a)(r^2-(c-1)r+a(r+1))/r^2`$.

For $`i=q\gt1`$ at even scale we use the bound

```math
 \frac{(r b_{m+1}-x b_m)^2}{r+px-x^2}
 \ge \frac{(r b_{m+1}-p b_m/2)^2}{r+p^2/4}-b_m^2 .
```

This is Cauchy–Schwarz applied to $`r b_{m+1}-p b_m/2`$ split at $`x`$, since the two denominators differ by $`(x-p/2)^2`$. For the other modes the scalar is known exactly.

Use $`\|z\|^2=\sum b_m^2d_i`$ and $`m_s=\sum b_{m+1}^2d_i`$ in (2), subtracting $`c\|\zeta\|^2/r`$ after the least-squares estimate. The resulting coefficients are

```math
 \begin{aligned}
 K_1 &=
 \frac{c(r b_s-e b_{s-1})^2}{r(k-c+pe-e^2)}
       -b_s^2+\frac ar b_{s-1}^2,
 \\ K_i &=(c-1)b_{m+1}^2+\frac ar b_m^2 &&(2\le i\le q),
 \\ K_i &=-b_{m+1}^2+\frac pr b_m^2 &&(q\lt i\le s).
 \end{aligned}                                                  \qquad (5)
```

At **even** scale make this one adjustment at $`i=q`$,

```math
 K_q\ \longleftarrow\ K_q-\frac cr
             \frac{(b_q+p b_{q+1}/2)^2}{1+p^2/(4r)} .            \qquad (6)
```

The first coefficient is positive and those after $`q`$ are strictly negative. Thus changing the sign of $`K_q`$ cannot spoil the order required by the sign test. These formulas also apply when $`s=3`$ by using just the first and last lines of (5). We use (5)–(6) in the [checks at small scales](FOUR.md).

## 3. The even criterion

Take $`c=2`$ and $`s=2q\ge4`$. Set $`B=r/(r-1)`$, so that $`b_j=B(1-r^{-j})`$. In $`r\mathcal D/B^2`$ the cost of (6) is at most the even fraction in (1).

We estimate the contribution before that subtraction. The terms $`b_{m+1}^2`$ in the first half pay for the negative ones in the second by pairing $`i`$ with $`s+1-i`$. At $`i=1`$ the first fraction of (5) is at least $`2r b_s^2/(r-1)`$. Thus the first and last indices together leave at least four in the scaled comparison, before counting the $`a/r`$ term. Indeed

```math
 (1+1/r)^2(1+2/(r-1))=(1-r^{-2})(1+4B^2/r).
```

The remaining positive terms with multipliers $`a/r`$ or $`p/r`$ give strictly more than $`aq+p(q-1)-2`$. Replacing $`b_m^2/B^2`$ by one for $`m\ge1`$ overestimates this sum by at most

```math
 2p\sum_{m\ge1} r^{-m}+4\sum_{m\ge q} r^{-m}
 =\frac{2p}{r-1}+\frac{4r^{1-q}}{r-1}\lt2,
```

using $`p\le r-3`$. Here we have already lowered the factor $`1/(1-r^{-2})`$ to one in the positive term at index one. In total the contribution exceeds $`aq+p(q-1)+2=L`$. This proves (3) under the even comparison. See [the odd proof](ODD.md) for the other parity.

## 4. Consequences

The right side of (1) is at most $`a^2/2`$ for even scale and at most $`X`$ for odd scale. The former is at most $`L`$ on $`4\le a\le 2s-3`$ and also at $`(s,a)=(4,6)`$. The latter is at most $`L`$ if $`11a\le8s-11`$ and $`a\ge4`$. These claims follow by substitution, using concavity in $`a`$ of the differences.

Now take the degree ranges in the theorem.

For odd $`s\ge19`$, we may assume $`11a\gt8s-11`$. The fraction with $`Y_0`$ is at most $`\sqrt{3s^2Y_0/2}/2`$ by $`r\le3s^2/2`$ and the arithmetic and geometric mean inequality. It suffices to check that $`8L^2\ge3s^2Y_0`$. Put $`s=19+t`$ and $`a=(8s-11)/11+u`$. Then
```math
\begin{aligned}
 121(8L^2-3s^2Y_0)
  &=128t^4+(352u+6448)t^3
  \\ &\quad +(242u^2+12738u+109881)t^2
  \\ &\quad +(5324u^2+129756u+657286)t
  \\ &\quad +17666u^2+254210u+414569 .
\end{aligned}
```
The [exact comparisons](FOUR.md) use (2)–(3) directly at the remaining odd scales through seventeen.

For even $`s\ge6`$, use $`r=2s^2`$ since the even fraction increases in $`r`$. Write $`s=6+t`$ and consider
```math
 F=L[8s^2+(a-2)^2]-4s^2 a^2.
```
On $`a\ge 3s-1`$ put $`a=3s-1+u`$. On $`4\lt a\le3s-1`$ put $`a=4+(3s-5)/(1+u)`$ and multiply by $`(1+u)^3`$. Direct expansion in $`t,u`$ gives nonnegative coefficients in both cases. The coefficients down the $`t`$ powers from four to zero, shown as rows with increasing powers of $`u`$, are
```math
\begin{pmatrix}
15&0&0&0
\\ 245&11&0&0
\\ 1368&123&5&0
\\ 2781&375&43&1
\\ 963&159&89&5
\end{pmatrix}
\qquad
\begin{pmatrix}
15&12&24&0
\\ 245&223&488&24
\\ 1368&1380&3656&368
\\ 2781&2991&11848&1836
\\ 963&822&13796&2952
\end{pmatrix}.
```
This proves $`F\ge0`$, including $`a=4`$ by continuity.

For the degree conclusion at $`s=3,4`$ and for the exception $`(s,c)=(4,3)`$ use the [small-scale argument](FOUR.md). At $`s=2`$, $`k\le9`$ and $`a\gt c\ge2`$, the [curvature formula](https://arxiv.org/pdf/2410.21055v3#page=13) gives a lower bound $`2+a/2+[(c-2)k-a^2/2]/c`$ when the added fraction is negative and $`2+a/2`$ otherwise. If $`c\ge3`$ this is positive by $`a\le k-2\le7`$ and $`k\ge a+2`$. When $`c=2`$ we have [the small-count proof](TWO.md) for $`a\le4`$. If $`a\ge5`$, two nonadjacent points in an $`a`$-regular link on at most nine vertices have at least $`2a-(k-2)\ge3`$ common neighbors in the link, impossible. The link cannot be complete since $`a\le k-2`$.

Together with [Terwilliger’s theorem for $`a\le c`$ and Chen’s Theorem 1.10](https://arxiv.org/pdf/2610.36620v2#page=6), this proves the result stated at the start.

[Author checks and source comparison](REVIEW.md) · [Exact checks](check_scales.py)
