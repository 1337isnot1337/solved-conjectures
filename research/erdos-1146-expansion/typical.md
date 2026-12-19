# Almost every power has many digit changes

**Theorem.** Write $T_m(n)$ for the number of changes between adjacent binary digits in the lowest $m$ positions of $n$, with one zero inserted below the units digit. For every fixed $`\epsilon\gt0`$,

```math
\sup_{\substack{a\ge1\\a\ \mathrm{odd}}}
\frac1m\#\{0\le j\lt m:T_m(a3^j)\lt m^{1-\epsilon}\}
\longrightarrow0 .
```

In particular, off a set of exponents of natural density zero, the number of changes in the binary expansion of $3^n$ is $`n^{1-o(1)}`$. The same holds for the number of ones and for the number of zeros in the ordinary expansion. This is a statement about the exponent of growth. It gives neither a positive limiting proportion nor an estimate for every $n$.

We prove more generally a result on residues. Fix coprime integers $b,c\ge2$, put $`\theta=\log_b c`$, and let $a$ be a positive integer with $`b\nmid a`$. For $0\le j\lt m$ put

```math
F_j=\#\left\{1\le h\le m:
  \left\|\frac{ac^j}{b^h}\right\|\ge\frac1{4bc}\right\},
```

where $`\|\cdot\|`$ denotes distance to the nearest integer. Then

```math
\frac1m\sum_{j=0}^{m-1}\log\frac{m}{F_j}=o(\log m)
```

uniformly in $a$. All logarithms without subscripts are natural. In particular the geometric mean of the $F_j$ is $`m^{1-o(1)}`$. This is stronger than a bound on the arithmetic mean alone.

## 1. Intervals on one row

Use the [small-residue triangles](cube-sections.md#1-a-disjoint-family-of-triangles) with $H=m$ and $M=m$. Those geometric facts require no lower bound on the aspect ratio. Thus for every grid point $`(-h,j\theta)`$ with distance strictly below $1/4$, record $`\xi=kb^h/c^j`$ with $k$ the nearest integer. Keep each distinct rational once. The triangle for $\xi$ has

```math
A=-u,\qquad B=v\theta,\qquad C=\log_b(4|a-\xi|),
\qquad r=-A-B-C\gt0 .
```

Here $u$ is the largest exponent up to $m$ for which the reduced numerator is divisible by $b^u$, and $v$ the least nonnegative exponent for which the reduced denominator divides $c^v$. For zero take $u=m$ and $v=0$. The triangles $`x\ge A,\ y\ge B,\ x+y\le-C`$ have disjoint interiors and are contained in $`-m\le x\le0`$.

Regard $y$ as time. A triangle contributes an interval

```math
[A,A+\lambda]=[A,-C-y],\qquad d=y-B,\qquad\lambda=r-d
```

when $0\le d\lt r$. We call $d$ its age. The intervals have disjoint interiors even at birth times, since a positive overlap persists for a short time. Each begins at length $r$ and shrinks at speed one at its right end. There are no intervals for $y\lt0$.

We need a strengthening of the [S-adic interval estimate](subspace.md#the-interval-bound). In this direction it is **the intersection lengths** that matter. The ages may be arbitrarily large.

**Lemma.** Fix $D,K\ge1$ and $\rho\gt0$. For all sufficiently large real $t$, uniformly in $m,a,y$, take a nonempty collection of intervals of lengths at least $t/K$ with span $W\le Dt$. Write $G=W-\sum_i\lambda_i$ for the total gaps within that span. Then

```math
\sum_i d_i-\max_i d_i\le G+\rho t .
```

**Proof.** In increasing order of $A_i$, consecutive left ends are separated by at least $t/K$. The number of intervals is at most $DK$. A violation along a sequence $t\to\infty$ would give

```math
P=-\min A_i-\min B_i-\min C_i=W+\max d_i,\qquad
P-\sum_i r_i\lt-\rho t .
```

The difference vector, the three choices of roots and the primitive rescaling in the [earlier proof](subspace.md#the-interval-bound) therefore give product below $`b^{-\rho t}`$ and height at most $`b^{\max A_i+\max B_i+\max C_i}\le b^W`$. Indeed $`\max B_i\le y`$, $`\max A_i\le\min A_i+W`$ and $`\max C_i\le-y-\min A_i`$. As before, pass to a fixed number of intervals and fixed root indices. A single interval cannot violate the conclusion, and two are excluded by the product formula.

The [S-adic Subspace Theorem, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf) with saving $\rho/D$ gives on a subsequence a fixed nontrivial relation $`\sum e_i\xi_i=0`$ with integer coefficients summing to zero. Let $l$ be the last nonzero coefficient index. Then $l\ge2$, $`u_{l-1}-u_l\ge t/K`$ and $u_l\lt m$. In particular $\xi_l\ne0$. Some prime $p$ dividing $b$ satisfies

```math
\mathop{\mathrm{ord}}_p(\xi_l)\lt(u_l+1)\mathop{\mathrm{ord}}_p(b).
```

Fix such a prime on a subsequence. All earlier nonzero terms have valuation at least $`u_{l-1}\mathop{\mathrm{ord}}_p(b)`$. The last nonzero term eventually has strictly smaller valuation, a contradiction.

## 2. A quantity that records new intervals

Write $Y=m\theta$. At a time $y$ put $g=m-\sum_i\lambda_i$. For $0\lt t\le m$ set

```math
M_y(t)=m-\sum_i(\lambda_i-t)_+=g+\sum_i\min(\lambda_i,t),
\qquad s_y(t)=\frac{t}{M_y(t)}\#\{i:\lambda_i\gt t\}.
```

Here and below the sums use intervals alive at $y$. We have $t\le M_y(t)\le m$, $0\le s_y(t)\le1$ and

```math
\log\frac{m}{M_y(1)}=\int_1^m s_y(t)\,\frac{dt}{t}.
```

This follows by differentiating $\log M_y(t)$ in the scale variable and using $M_y(m)=m$. We will show that the average of the integral in time is $o(\log m)$.

For a condition $E$ on intervals write

```math
Q_y(E)=\frac{t}{M_y(t)}\#\{i:E(i)\},\qquad
\langle f\rangle=Y^{-1}\int_0^Y f(y)\,dy .
```

The scale $t$ in $Q_y$ stays fixed throughout a time average. For $u\gt0$ and $V\ge1$ we claim

```math
\left\langle Q_y(\lambda\gt Vt,\ d\lt ut)\right\rangle
\le \frac{C_\theta u}{\log(V+1/2)}
\qquad(0\lt t\le m).
```

To prove this let $P(y)=M_y(t/2)$. Between births its derivative is the number of intervals longer than $t/2$, hence at most $2P(y)/t$. A birth of length $r$ drops $P$ by $`(r-t/2)_+`$. Thus $`e^{-2y/t}P(y)`$ is nonincreasing. If $n$ intervals are counted in the claim at time $y$, they were born in $`(y-ut,y]`$, each with length above $Vt$. Counting the drops of the weighted function gives

```math
e^{2u}P(y-ut)\ge P(y)+(V-1/2)tn .
```

Now $`P(y)\le M_y(t)`$ and $`0\le tn/M_y(t)\le1`$. After taking logarithms, concavity gives

```math
2u+\log P(y-ut)-\log P(y)
\ge \log(V+1/2)\frac{tn}{M_y(t)}.
```

The time integral of the difference of logarithms is at most $`ut\log(2m/t)`$, by cancellation and $t/2\le P\le m$. Since $`t\log(2m/t)\le 2m`$, the claim follows, for example with $`C_\theta=2+2/\theta`$.

## 3. The contribution of very long intervals

We claim that

```math
\lim_{V\to\infty}\ \sup_{m,a,\,0\lt t\le m}
\left\langle Q_y(\lambda\gt Vt)\right\rangle=0 .
```

Fix $1\le U\lt V$ and $u\gt0$. In order from left to right list all intervals of length greater than $Ut$. The gaps between them, including the two end gaps, have total length at most $`U M_y(t)`$. Indeed each omitted interval has length at most $`U\min(\lambda_i,t)`$.

Consider a listed interval longer than $Vt$ with age at least $ut$. If its successor also has age at least $ut$, the current gap is at least $ut$. At time $y-ut$ both intervals existed with the same left ends and with right ends $ut$ further right. The same argument at the fixed right boundary works for the last interval. If instead the successor is younger, charge the predecessor to that successor. Each successor is used at most once. The intervals longer than $Vt$ which are themselves younger must also be counted. Thus

```math
Q_y(\lambda\gt Vt)
\le U/u+Q_y(Ut\lt\lambda\le Vt)
      +2Q_y(\lambda\gt Vt,\ d\lt ut).
```

Given $\delta\gt0$, choose an integer $J\gt1/\delta$. Starting with $U_0=1$, make $J$ successive choices with $U=U_i$, $V=U_{i+1}$, choosing $u$ large enough that $U/u\lt\delta$, then $V$ large enough that the last term has average below $\delta$ by Section 2. The middle terms for the $J$ bands sum to at most one. For each $m,a,t$ one of them has average at most $1/J$. By monotonicity the tail at $U_J$ has average at most $3\delta$. All thresholds were fixed independently of $m,a,t$. This proves the claim.

We also have the pointwise bound

```math
\frac{t}{M_y(t)}\le Q_y(\lambda\gt Vt)+\frac{Vt}{m}.
```

If there is an interval longer than $Vt$, the first term suffices. Otherwise $m\le V M_y(t)$.

## 4. Integrating over scales

Fix $`0\lt\eta\lt1`$. By Section 3 take a fixed $V\ge2$ such that

```math
\langle Q_y(\lambda\gt Vt)\rangle\le\eta^2
```

at every scale. Choose $D\gt V$ with $`V/(D-V)\le\eta^2`$ and an integer $K\ge2$. We will eventually take $K$ very large as a function of $\eta$. Apply the lemma in Section 1 with these $D,K$ and $\rho=1$, so $t$ must exceed a fixed threshold $t_0\ge1$.

Remove the interiors of all intervals longer than $Vt$. Their number is $N$. The remaining length is at most $V M_y(t)$, with at most $N+1$ components of positive length. In each component group the intervals with

```math
t/K\le\lambda\le Vt
```

in increasing order, ending a group when adding the next would take its span above $Dt$. Consecutive group starts in one component are separated by more than $`(D-V)t`$. The number of groups is at most

```math
\frac{V M_y(t)}{(D-V)t}+N+1.
```

In each group count intervals with $`\lambda\gt t`$ and $`d\ge\eta t`$. The lemma bounds their number times $\eta t$ by the group's internal gaps plus $2t$. Indeed, omit one interval of maximum age, apply the lemma, and put back at most $\eta t$ for the omitted interval. The gaps over all groups have total length at most $M_y(t/K)$, since they consist only of uncovered length and intervals shorter than $t/K$. Counting the young and the very long intervals separately gives

```math
\begin{aligned}
s_y(t)\le{}&
 Q_y(\lambda\gt t,\ d\lt\eta t)+Q_y(\lambda\gt Vt)
\\ &+\frac1\eta\left(\frac{M_y(t/K)}{M_y(t)}
       +2\eta^2+2Q_y(\lambda\gt Vt)+\frac{2t}{M_y(t)}\right).
\end{aligned}
```

To use this estimate, call a scale good at time $y$ when $`M_y(t/K)\le\eta^2 M_y(t)`$. On good scales with $t\ge t_0$, Sections 2 and 3 give

```math
\left\langle s_y(t)\,1_{\{\text{good at }y\}}\right\rangle
\le C'_\theta\eta+\frac{2Vt}{\eta m}
```

for a constant depending only on $\theta$.

For a fixed $y$, divide $[1,m]$ into multiplicative blocks $`[K^i,K^{i+1}]`$, truncating the last at $m$. If $t$ in a block is not good, monotonicity gives

```math
\log M_y(t)-\log M_y(K^i)\lt 2\log(1/\eta).
```

As the derivative of $\log M_y(t)$ with respect to $\log t$ is $s_y(t)$ almost everywhere, the integral of $s_y(t)$ over the scales that are not good in that block is at most $2\log(1/\eta)$ with respect to $dt/t$.

The part below $t_0$ costs at most $\log t_0$ since $s_y(t)\le1$. Combining all three bounds, dividing by $\log m$ and letting $m\to\infty$ gives

```math
\limsup_{m\to\infty}\ \sup_a
\frac{\langle\log(m/M_y(1))\rangle}{\log m}
\le C'_\theta\eta+\frac{2\log(1/\eta)}{\log K}.
```

Here the integral of the term $`2Vt/(\eta m)`$ is at most $2V/\eta$. First choose $K$ large enough that the second term on the right is at most $\eta$, then let $\eta$ tend to zero. The threshold $t_0$ can depend on all these fixed choices. No effective estimate of it is needed.

## 5. Returning to the integer exponents

For $`j\theta\le y\lt(j+1)\theta`$ we have $`M_y(1)\le3F_j+1`$. To see this, every grid point outside $F_j$ covers its whole unit-width cell throughout the strip, so $g\le F_j$. Every interval alive at $y$ was already alive at $j\theta$ because all birth times are multiples of $\theta$. At its integer left end $A$ in that row the error is strictly below $1/4$, and the point recovers the interval's rational center. Of the $m$ grid points, those counted by $F_j$ can yield at most $F_j$ centers. The rest form at most $F_j+1$ consecutive runs. Two consecutive points outside $F_j$ have the same center, since multiplying the error by $b$ still leaves it below $1/4$. This proves the bound on $M_y(1)$.

The pair $`h=1`$ always contributes to $F_j$ since $`b\nmid ac^j`$. Hence $1\le F_j$ and $`M_y(1)\le4F_j`$. Integrating over the strips gives the claimed bound for the mean of $`\log(m/F_j)`$.

For $`(b,c)=(2,3)`$ the [digit assignment](cube-sections.md#digit-changes) works separately in each row and gives $`F_j\le4T_m(a3^j)`$. A row with $`T_m(a3^j)\lt m^{1-\epsilon}`$ contributes at least $`\epsilon\log m-\log4`$ to the sum of logarithmic losses. The fraction of those rows tends to zero uniformly in $a$.

For $a=1$, the ordinary expansion of $3^n$ has length $O(n)$, and the optional padding changes the count by at most two. Each zero or one can participate in at most two changes. Thus for every fixed $\epsilon\gt0$ the proportion of exponents $n\le m$ for which any of the three counts is below $`n^{1-\epsilon}`$ tends to zero, by applying the theorem with $\epsilon/2$. To get a single exceptional set of density zero, take increasing cutoffs $m_l$ beyond which the exceptional fraction for $\epsilon=1/l$ is below $1/l$. Use that test on $`[m_l,m_{l+1})`$. The tests are nested, so up to any endpoint in that block the accumulated exceptions are contained in those for $1/l$. This gives the asserted density-one interpretation.
