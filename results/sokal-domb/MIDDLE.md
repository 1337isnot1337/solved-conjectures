# Crossing the middle coefficient in the Domb problem

**Theorem.** In the notation of the [interior theorem](BULK.md#theorem), take $H=D$. For every sequence of minors with total degree $`N\to\infty`$ and $`k/N\to1/2`$, the coefficient of $y^k$ in the shifted minor is eventually strictly positive.

Together with the [low coefficient theorem](LOW.md) this gives the same range for **both** Domb families. For each fixed $`\epsilon\gt0`$ and sufficiently large $N$, all coefficients with $`0\le k/N\le1-\epsilon`$ are strictly positive in every minor. Indeed any countersequence there has a subsequential limiting ratio in $[0,1-\epsilon]$, which the three theorems exclude. The top range and possible finite exceptions remain open.

## What changes at the midpoint

Use $`A(y)=4^{-N}\det[D_{i+j}(1+y)]`$, $`s=\sqrt{1+r}`$, $`C(r)=(s+1)^2`$, and choose

```math
 k/N=rC'(r)/C(r)=1-1/s .
```

We have $`r\to3`$, $`s\to2`$, and $`(r\partial_r)^2\log C(r)=r/(2s^3)\to3/16`$. Write $`M=\sqrt N`$, so $`m\le M+1`$. Let $w_r$ be the density on the unit interval of [the normalized squared length](BULK.md#the-integral). The three interior critical values and their velocities with respect to $\log r$ at $r=3$ are

```math
 \begin{array}{c|c|c}
 p_j(r)&p_j(3)&3p_j'(3)\\ \hline
 1/(s+1)^2&1/9&-1/18
 \\ (s-1)^2/(s+1)^2&1/9&1/9
 \\ s^2/(s+1)^2&4/9&1/9
 \end{array}
```

When the first two coincide there is no common change of the length variable following their separate motions. We instead integrate over the real interval and three short vertical segments. Each segment comes from one of the square-root terms of the density. Their costs can be controlled separately, even when their bases approach each other.

### Density and continuation

For $r$ near 3 the density is bounded below by $`c\sqrt{1-u}`$ with $c\gt0$, and bounded above on compact subsets of $(0,1)$. On neighborhoods of the interior critical levels it is analytic plus a sum of terms

```math
 B_j(r,u)\sqrt{(\sigma_j(u-p_j(r)))_+},\qquad \sigma_j=\pm1 ,
 \tag{1}
```

with analytic coefficients. To verify this apply the [regular level and quadratic coordinate argument](DENSITY.md#regular-levels-and-the-positive-critical-values) at $s=2$. The two coincident values still have disjoint critical point neighborhoods. A quadratic form with two positive directions and one negative gives the other sign by interchanging the two squared radii. A regular configuration at each interior length exists by strict triangle inequalities with both summand lengths below their maxima. At one the density is $`\sqrt{1-u}`$ times a positive analytic function.

At zero the [elliptic coordinate formula (4)](DENSITY.md#domb-near-zero) still applies for $s$ near two. The upper limit is now always $`2+Dv`$, where $`D=(1+s)\sqrt u`$ and $v$ is the integration variable there. After splitting at one the upper piece has just one simple square-root endpoint, removed by setting $`R=2+Dv-t^2`$. Its integral is analytic in $s,D$ near $2,0$. The lower piece is analytic plus an analytic multiple of $`\log D`$, strictly negative in that coefficient by the same recurrence as there. This gives the claimed lower bound and shows that for $u$ near zero the density divided by $`1+|\log u|`$ is bounded and has uniformly bounded derivatives in $r$ on a common complex neighborhood. These arguments also justify ordinary differentiation away from the three moving levels.

For $`y=r e^{i\theta}`$, $`h=|\theta|`$ small, the normalized moments $`4^{-n}D_n(1+y)/C(y)^n`$ are the moments of a complex measure consisting of

* a density $`R_\theta(u)w_r(u)`$ on $[0,1]$, and
* densities bounded in modulus by $`C_1\sqrt h`$ on the straight segments from $`t_j=\Re p_j(y)`$ to $`p_j(y)`$, of heights $`h_j=|\Im p_j(y)|`$.

Indeed choose fixed real neighborhoods of $1/9,4/9$ small enough for the analytic representations, with all moving levels away from their boundaries. Integrate each term of (1) separately between its active endpoint and the appropriate fixed boundary of that neighborhood. The integral from $p_j(y)$ to the boundary is analytic in $y$, as seen by linear parametrization with a square-root factor at the starting point. Deform to the vertical segment followed by the real part of that path along the real axis, choosing the square root by continuation from the boundary. The triangle between the paths avoids any other branch point of this single term. The analytic remainder is integrated on the unchanged real interval. This proves the representation by analytic continuation from real $y$.

For $`d(u)=\min_j|u-p_j(r)|`$ and $`b_r(u)=r\partial_r\log w_r(u)`$ we have, off the real critical values,

```math
 \begin{aligned}
 |R_\theta(u)-1|&\le C_2 h/\sqrt{h+d(u)},\qquad
 |b_r(u)|\le C_2/\sqrt{d(u)},
 \\ R_\theta(u)&=1+i\theta b_r(u)+O(h^2 d(u)^{-3/2})
 \qquad (d(u)\ge C_3 h).
 \end{aligned} \tag{2}
```

For the latter range these follow by Taylor expansion of each analytic square root on its active side, or leaving an inactive term zero. Within $O(h)$ of a critical point the associated term is $`O(\sqrt h)`$ on either path. The endpoint estimates above control the ratios near zero and one. All statements are uniform through the collision.

## The cost of the vertical segments

Use real probability on $(\nu,u)$ proportional to $`d_\nu P_\nu(u)\prod_i w_r(u_i)\,du_i`$ as in [the alternant integral](BULK.md#the-integral). Set

```math
 G_\theta=N\log(C(y)/C(r))-ik\theta,\qquad
 e^{-ik\theta}\frac{A(y)}{A(r)}
 =e^{G_\theta}\left(\mathbb E\prod_i R_\theta(u_i)+E_\theta\right).
 \tag{3}
```

Here $E_\theta$ includes every nonempty choice of variables on the vertical segments. For $h\to0$ and $r\to3$,

```math
 \Re G_\theta=-(3/32+o(1))M^2 h^2.
```

Apply [the short-segment lemma](SWEEP.md) to each term in the expansion, choosing $`a_1=a_2=1/64`$, $`a_3=1/5`$. These numbers strictly exceed the respective squared limiting levels and are below the levels themselves. The constants $`c_j^2`$ there are $648/55,648/55,81/11$. Thus

```math
 \frac14\sum_j c_j^2(3p'_j(3))^2
 =\frac{5(648/55)+4(81/11)}{1296}
 =\frac3{44}\lt\frac3{32}.
 \tag{4}
```

Fix $`3/44\lt b\lt3/32`$. Taking the lemma's error sufficiently small, using $`h_j/h\to |3p_j'(3)|`$ and $`m\le M+1`$, we obtain

```math
 |E_\theta|
 \le e^{b M^2 h^2}\,
 \mathbb E\left[\prod_i(D_i+L_i)-\prod_i D_i\right],
 \tag{5}
```

where for a fixed sufficiently large $C_4$ we take

```math
 D_i=1+\frac{C_4 h}{\sqrt{h+d(u_i)}},\qquad
 L_i=C_4\sqrt h \sum_j \log\left(1+\frac{h_j^2}{(u_i-t_j)^2}\right).
```

Indeed $D_i$ bounds the real part's density ratio in modulus. Each marked coordinate contributes at most a fixed factor times $`\sqrt h`$ times the integral of $`v/((u_i-t_j)^2+v^2)`$ from 0 to $h_j$, giving the logarithm in $L_i$. The cost exponential in the number of marked coordinates is included in $C_4$. Expanding the difference of products sums every nonempty assignment. No separation assumption on the segments is used.

## Averaging the density factors

We give estimates uniform over the exponent lists in the real probability. The [conditional polynomial estimates (2) and counting bound (4)](LOW.md#conditional-polynomial-estimates) apply to any fixed finite number of centers near $1/9,4/9$. In fact their proof for the interior intervals uses only a uniform density lower bound on $[0,3/4]$, integral one and centers bounded away from 0 and $1/2$. For centers near $4/9$ the large-power proof there uses disks with $`|z|\le c_0\lt1/2`$ in place of $1/3$, which still gives exponential decay since $`2c_0\lt1`$. In particular, relative to Lebesgue measure the full conditional densities in these neighborhoods are bounded by $O(M)$ since $w_r$ is bounded there.

For the centers $p_j(r),t_j$ let $n(l)$ count the coordinates within $l$ of any of them. On dyadic radii from $M^{-6}$ to 2 we have, after adjusting constants and rounding radii upward,

```math
 n(l)\le C_5(Ml+\log M)+Z,\qquad
 \Pr(Z>x)\le e^{-x^2}\quad(x\ge0). \tag{6}
```

This is the maximum excess argument in [the low-coefficient proof](LOW.md#exponential-moments), with $O(\log M)$ radii. It holds for the mixture as well.

Remove from $L_i$ the terms for which $`|u_i-t_j|\lt M^{-6}`$, calling their sum $V_i$ and the rest $U_i$. For each fixed positive integer $q$,

```math
 \mathbb E\prod_i(1+V_i)^q=1+o(1). \tag{7}
```

Indeed the integral of any of the first $q$ powers of one such logarithm over this short interval is $`O_q(M^{-6}(1+\log M)^q)`$ by scaling the distance by $M^{-6}$ and using bounded $h_j$. The conditional density bound gives $`O_q(M^{-5}(1+\log M)^q)`$ for the conditional expectation of $`(1+V_i)^q-1`$, using the fixed number of centers. Iterating this uniform conditional bound proves (7).

Put $`t=Mh`$. Dyadic summation of (6) gives

```math
 \begin{aligned}
 \sum_i(D_i-1)&\le C_6\big(t+\sqrt h(\log M+Z)\big),
 \\ \sum_i U_i&\le C_6\sqrt h\log M\, (t+\log M+Z).
 \end{aligned} \tag{8}
```

For the first estimate, within $h$ the summand is $`O(\sqrt h)`$ and on a distance scale $l\ge h$ it is $`O(h/\sqrt l)`$. For the second, the truncated log is $O(\log M)$ within $O(h)$ and $`O(h^2/l^2)`$ farther out since $`h_j=O(h)`$. If $`h\lt M^{-6}`$ use the smallest available interval at the inner end of the sums and the bound $`O(\sqrt h)`$ there for $D_i-1$. This proves both estimates by geometric series.

The tail in (6) implies $`\mathbb E e^{aZ}\le\exp(C(a+a^2))`$ for $a\ge0$ by integration. Therefore, for each fixed positive integer $q$,

```math
 \begin{aligned}
 \mathbb E\Big(\prod_i D_i\Big)^q
    &\le \exp\{O_q(t)+o(1+t^2)\},
 \\ \mathbb E\Big(\prod_i (1+L_i)\Big)^q
    &\le \exp\{o(1+t^2)\}.
 \end{aligned} \tag{9}
```

For example $`\sqrt h\log M\,(t+\log M)/(1+t^2)=O(M^{-1/2}\log^2 M)`$, and $`h\log^2 M/(1+t^2)=o(1)`$. Use $`1+L_i\le(1+U_i)(1+V_i)`$, (7) and Cauchy–Schwarz. The errors are uniform for $`0\lt h\le\eta`$ with small fixed $\eta$.

In particular for bounded $t$ the second product in (9) tends to one in mean square, since it is at least one. The expectation in (5) is then $o(1)$ by comparison with $`\prod_i D_i(\prod_i(1+L_i)-1)`$ and Cauchy–Schwarz. For unrestricted $t$ and $`h\le\eta`$, choose $\eta$ small enough that the gap in (4) persists in the exponential estimates. Equations (3), (5), (9) bound the whole normalized integrand by

```math
 C_7\exp(-c_7 t^2+C_7 t),\qquad c_7\gt0 .
 \tag{10}
```

For $`\eta\le|\theta|\le\pi`$ [the complex moment bound](CUTS.md) and [the real normalization (2)](BULK.md#the-integral) give exponential decay in $N$, including at $r=3$.

## The phase on the central arc

For signed $`x=M\theta`$ in a fixed bounded interval, the first product in (3) is asymptotically a characteristic function after averaging. To avoid any differentiability issue at the critical values define the real random variable

```math
 B_M=\frac1M\sum_{d(u_i)\ge M^{-1/2}} b_r(u_i).
```

It is tight by (2) and (6). Explicitly, summing over distance scales $`l\ge M^{-1/2}`$ gives
$`|B_M|\le C_8(1+M^{-3/4}(\log M+Z))`$.
We claim

```math
 \mathbb E\prod_i R_\theta(u_i)=\mathbb E e^{i x B_M}+o(1)
 \tag{11}
```

uniformly for bounded $x$. Each factor is within $`O(\sqrt h)`$ of one. For the near points $`d(u_i)\lt M^{-1/2}`$, the first sum in (8) restricted to those scales is bounded by
$`O(t M^{-1/4}+\sqrt h(\log M+Z))`$.
Their summed log tends to zero in probability. For the other points use the second line of (2) in the log. The summed quadratic error is
$`O(m h^2 M^{3/4})=o(1)`$
since $x$ stays bounded. Thus the product differs from $`e^{i x B_M}`$ by a quantity tending to zero in probability, and (9) bounds its second moment uniformly. This proves (11).

For bounded $x$ we have $`G_\theta=-3x^2/32+o(1)`$ by Taylor expansion and the choice of $r$. Integrate (3) by Cauchy's formula using (5), (10) and (11). The error tends to zero by first restricting to bounded $x$ and then making the Gaussian tails small. It follows that

```math
 \begin{aligned}
 M\,\frac{r^k[y^k]A(y)}{A(r)}
 &=\frac1{2\pi}\int_{\mathbb R}e^{-3x^2/32}\mathbb E e^{i x B_M}\,dx+o(1)
 \\ &=\sqrt{\frac8{3\pi}}\,\mathbb E e^{-8 B_M^2/3}+o(1).
 \end{aligned}
```

Tightness bounds the last expectation away from zero. This proves positivity throughout the missing middle transition. The proof requires neither convergence to a single limiting phase nor separation of the two colliding critical values.

The author-check and source statements of the [interior result](BULK.md#dependencies-and-scope) apply here as well. The new estimates are analytic.
