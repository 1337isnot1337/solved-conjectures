# The extra layer at odd scale

We prove the odd part of [the criterion in terms of the girth](SCALES.md). Keep the [harmonic notation](HARMONIC.md), take $`s=2q+1\ge5`$, $`\ell=2q`$, $`c=2`$, $`a\ge4`$ and $`r=k-1\gt a`$. Put $`p=a-2`$. We work at an arbitrary root. All norms are counting norms divided by $`\sqrt{|Z|}`$.

There are $`q`$ layers on the inside and $`q+1`$ on the outside if we split just after depth $`q`$. We need to use some of the information at depth $`q+1`$. The key is that the mixed term between that extra layer and the first $`q`$ layers is known, even though the last diagonal block is only bounded.

## 1. One more test vector

Split the last tree values orthogonally as

```math
 z=T+g+\xi,\qquad T=E_q z,\quad g=J_{q+1}z,\quad
 \xi=(I-E_{q+1})z .
```

Put $`V=J_q T`$, $`Y=FT`$, $`R=PP^\top`$ and $`e=-a/r`$. By [the layer identities](HARMONIC.md#4-operators-near-the-last-sphere),

```math
 \begin{aligned}
 E_qY&=eJ_1T, &\quad \langle Y,g\rangle&=\langle V,Fg\rangle,
 \\ \langle V,FV\rangle&=0, &
 E_{q+1}(R+F^2)T&=rT-J_1T+p E_{q+1}Y .
 \end{aligned}                                                   \qquad (1)
```

For the second equality, $`E_{q+1}FE_{q-1}`$ sees just the first level. The third uses $`q\ge2`$. Fix $`0\le u\le1`$. In the identity $`w=Pv=rz+\delta-Fz`$ test against $`j=T+ug/2`$. We have

```math
 2\|v\|^2\ge4\langle w,j\rangle-2\langle j,Rj\rangle,\qquad
 \langle g,Rg\rangle\le2(r-a)\|g\|^2
```

by expanding $`\|v-P^\top j\|^2`$ and using the norm bound on $`P`$. Inserting (1), the lower bound for $`2\|v\|^2+a\|z\|^2`$ becomes

```math
 \begin{aligned}
 &(2r+a)\|T\|^2+2(1+a^2/r)\|J_1T\|^2+4\langle T,\delta\rangle
 \\ &\quad +(2u-u^2)r\|g\|^2+2u\langle g,\delta\rangle+a\|\xi\|^2
       +\mathcal Q,\\[2pt]
 \mathcal Q={}&2\|Y\|^2-2\langle Y,[2I+u((a-1)I-F)]g+2\xi\rangle
 \\ &\quad +a(1+u^2)\|g\|^2-2u\langle Fg,g\rangle-2u\langle Fg,\xi\rangle .
 \end{aligned}                                                   \qquad (2)
```

Indeed the cross term contributed by $`R`$ is $`-2up\langle Y,g\rangle+2u\langle Y,Fg\rangle`$. The first-level term uses $`-2a\langle T,Y\rangle=-2ae\|J_1T\|^2`$.

## 2. Controlling the mixed terms

Write $`A=(a-1)I-F`$ and $`D=Y-(I+uA/2)g-\xi`$. Completing the square cancels the term with $`\langle Fg,\xi\rangle`$ and gives

```math
 \mathcal Q=2\|D\|^2-2\|\xi\|^2
   +[p(1-u)^2-2u(1-u)]\|g\|^2-\frac{u^2}{2}\|Ag\|^2.          \qquad (3)
```

We give two bounds of the form

```math
 \mathcal Q\ge -2\|\xi\|^2-M\|g\|^2-N\|V\|^2.                 \qquad (4)
```

**First bound.** Take $`M=u^2(2a^2-2a+1)`$, $`N=0`$. In (3) discard the square, use $`\|A\|\le2a-1`$ and note that $`p(1-u)^2-2u(1-u)\ge-u^2/p\ge-u^2/2`$.

**Second bound.** Put $`h=u^2(a-1)/4`$, $`J=\langle g,(aI+F)g\rangle`$ and $`w_0=\langle V,Fg\rangle`$. Project onto level $`q`$ and the direction $`g`$ at level $`q+1`$. Since $`J_qD=uJ_q Fg/2`$, bounding the second square by its tangent at $`-hg`$ gives

```math
 \begin{aligned}
 2\|D\|^2
 &\ge \frac{u^2}2\|J_q Fg\|^2-4h\langle D,g\rangle-2h^2\|g\|^2
 \\ &= \frac{u^2}2\|J_q Fg\|^2-4h w_0-2hu J
    +[4h+2hu(2a-1)-2h^2]\|g\|^2 .
 \end{aligned}
```

Because $`\|F\|\le a`$, we have $`\|Ag\|^2\le(2a-1)^2\|g\|^2-2(a-1)J`$. Also

```math
 w_0^2\le a\|V\|^2 J,\qquad
 w_0^2\le\|V\|^2\|J_q Fg\|^2 .
```

For the first use Cauchy–Schwarz with $`aI+F\succeq0`$ and (1). After inserting these estimates into (3), the coefficient $`u^2(a-1)-2hu`$ of $`J`$ is at least $`u^2(a-1)/2`$. Thus the terms involving $`J,J_qFg,w_0`$ together are at least

```math
 u^2\left[\frac{2a-1}{2a}\frac{w_0^2}{\|V\|^2}-(a-1)w_0\right]
 \ge -u^2\frac{a(a-1)^2}{2(2a-1)}\|V\|^2
 \ge -u^2\frac{a(a-1)}4\|V\|^2 .
```

The bound holds directly for $`V=0`$. It is important that $`h`$ is proportional to $`u^2`$ so that the common factor in the brackets can be extracted. This gives (4) with

```math
 \begin{aligned}
 M&=\frac{u^2(2a-1)^2}{2}-4h-2hu(2a-1)+2h^2
                     -p(1-u)^2+2u(1-u),
 \\ N&=u^2a(a-1)/4 .
 \end{aligned}                                                \qquad (5)
```

At $`u=1`$ these are positive and $`M+N=(11a^2-16a+9)/8=X`$. For general $`u`$ we use (5) only in the [finite comparisons](FOUR.md), where the coefficient signs are checked directly.

## 3. Summing the coefficients

Divide the bound (2) with (4) by $`r`$ and subtract $`m_s`$. As in [the main argument](SCALES.md#1-a-stronger-criterion-at-two), the result is $`\sum_i K_i d_i\le0`$. For $`m=s-i`$ the coefficients are

```math
 \begin{aligned}
 K_i&= b_{m+1}^2+\frac ar b_m^2-2r^{-2m} &&(1\le i\le q),
 \\ K_{q+1}&=-[(1-u)b_q+r^{-q}]^2-\frac{M}r b_q^2,
 \\ K_i&=-b_{m+1}^2+\frac pr b_m^2 &&(q+1\lt i\le s).
 \end{aligned}
```

Add $`2(1+a^2/r)b_{s-1}^2/r`$ to $`K_1`$ and subtract $`N b_{q+1}^2/r`$ from $`K_q`$. For example, $`J_i\delta=r^{1-m}D_i`$ so the contribution of the first mixed term in (2), after division by $`r`$, is $`4b_m r^{-m}`$ at $`i\le q`$. This gives the first line upon using $`b_{m+1}=b_m+r^{-m}`$. For the two analytic choices (the first bound at any $`u`$ and the second bound at $`u=1`$), only the sign at $`q`$ is undetermined. Hence the coefficients have the required order.

Let $`\mathcal D=K_1/(1-r^{-2})+\sum_{i=2}^sK_i`$ and $`B=r/(r-1)`$. In $`r\mathcal D/B^2`$ pair the terms in $`b_{m+1}^2`$ at the first $`q`$ indices with those at the last $`q`$. The first and last leave at least four, before counting the terms in $`-2r^{-2m}`$. Indeed $`b_s,b_{s-1}\ge1+1/r`$ and $`(1+a^2/r)/r\ge1/(r-1)`$, so the same identity as in [the even case](SCALES.md#3-the-even-criterion) applies. The other pairs are nonnegative.

The positive terms with multipliers $`a/r,p/r`$ contribute at least

```math
 aq+p(q-1)-\frac{2p}{r-1}-\frac{4r^{-q}}{r-1}.
```

This uses $`1-b_m^2/B^2\le2r^{-m}`$, with the extra weight $`a-p=2`$ only at $`m\ge q+1`$. The two terms in $`M,N`$ cost at most $`M+N`$ for the analytic choices. The remaining losses, apart from $`r(1-u)^2`$, are bounded above by

```math
 \frac{2r}{1-r^{-2}}\sum_{m\ge q+1}r^{-2m}
   +2r^{1-q}+r^{1-2q}
 \le 3r^{-2q-1}+2r^{1-q}+r^{1-2q}.
```

The sum of this last bound and $`4r^{-q}/(r-1)`$ is less than $`4/(r-1)`$ for $`q\ge2`$, $`r\ge5`$. Since $`p\le r-3`$, the errors taken together with $`2p/(r-1)`$ cost less than two. We have proved

```math
 \frac r{B^2}\mathcal D\gt
 aq+p(q-1)+2-r(1-u)^2-M-N
 = (s-2)(a-1)+3-r(1-u)^2-M-N .
```

In the first bound put $`Y_0=2a^2-2a+1`$ and take $`u=r/(r+Y_0)`$. The total cost is $`rY_0/(r+Y_0)`$. In the second bound take $`u=1`$ for a cost of $`X`$. The [odd comparison](SCALES.md#1-a-stronger-criterion-at-two) makes the right side nonnegative, contradicting the [sign test](HARMONIC.md#3-a-sign-test-for-the-variances).

[Main theorem](SCALES.md) · [Source comparison and checks](REVIEW.md)
