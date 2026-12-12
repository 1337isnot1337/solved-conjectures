# Digit changes for multiplicatively independent bases

**Theorem.** Let $b,c\ge2$ be integers with $`\log_b c`$ irrational. For a positive integer $N$, let $D_b(N)$ count changes between adjacent digits in its ordinary base-$`b`$ expansion. Then for every $\epsilon\gt0$,

```math
\#\{1\le n\le m:D_b(c^n)\lt n^{1-\epsilon}\}=o(m).
```

Consequently the number of nonzero digits and the digit sum of $c^n$ are also $`n^{1-o(1)}`$ on a set of exponents of natural density one. This includes the decimal digits of $2^n$. There is no effective bound on the exceptional set here. For comparison, [Radcliffe, Corollary 2](https://aixiv.online/pdf/2612.02954) gives an effective lower bound of logarithmic order times a slowly growing factor for the number of nonzero digits for **every** sufficiently large exponent when the valuation ratios on primes dividing the base are not all equal.

The [coprime case](typical.md) used intervals with a fixed left end that could only shrink. With common primes an interval can lengthen and then shrink. We use a coordinate in which the right end stays fixed and estimate the total contribution of intervals observed near a change in the speed of their left end.

## 1. Reduction to a residue count

First assume that at least one prime $p_0$ dividing $b$ does not divide $c$. Allow a positive multiplier $a$ with $`b\nmid ac^j`$ for all $j\ge0$. Set $`\theta=\log_b c`$, $\kappa=4bc$, and

```math
F_j=\#\left\{1\le h\le m:
\left\|\frac{ac^j}{b^h}\right\|\ge\frac1{\kappa bc}\right\},
\qquad 0\le j\lt m .
```

We prove, uniformly over these multipliers,

```math
\frac1m\sum_{j=0}^{m-1}\log(m/F_j)=o(\log m).
```

The term $h=1$ always contributes. The proof uses the [S-adic Subspace Theorem, Schlickewei, as stated by Evertse in Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf).

## 2. Constructing the intervals

Use the primes $p$ dividing $bc$. Write $\nu_p$ for the valuation at $p$, with $`\nu_p(0)=+\infty`$, and set

```math
w_p=\nu_p(b)\log_b p,\qquad q_p=\nu_p(c)\log_c p .
```

Both sets of weights sum to one. At each grid point $`(x,y)=(-h,j\theta)`$ where the distance in the definition of $F_j$ is strictly below $1/\kappa$, take the nearest integer $k$ and record $`\xi=kb^h/c^j`$. Retain each rational only once. For this record set

```math
\alpha_p=\max\{-\nu_p(\xi)\log_b p,-mw_p\},
\qquad C=\log_b(\kappa|a-\xi|).
```

The hypothesis on $a$ ensures $\xi\ne a$. Associate the region

```math
y\ge0,\qquad w_p x+q_p y\ge\alpha_p\quad(p\mid bc),
\qquad x+y\le-C .
```

At a grid point with $x\ge-m$ the prime inequalities express exactly the integrality of $`\xi c^j/b^h`$. Indeed they impose all the required valuations, and the cutoff $-mw_p$ holds automatically on this domain. No other primes appear in the denominator.

At a fixed time $y$ a record may contribute an interval only after

```math
\beta=\max\left(\{0\}\cup\{\alpha_p/q_p:w_p=0\}\right).
```

For $y\ge\beta$ put

```math
L(y)=\max_{w_p\gt0}\frac{\alpha_p-q_p y}{w_p},\qquad
R(y)=-C-y,\qquad \lambda(y)=R(y)-L(y).
```

Use $[L,R]$ only when $\lambda\gt0$. The missing prime $p_0$ gives $L\ge-m$. In fact $R\le-\log_b\kappa$ whenever the interval is used. To check this, the reduced denominator of $\xi$ is $`b^{\sum_p(\alpha_p)_+}`$, so $`C\ge\log_b\kappa-\sum_p(\alpha_p)_+`$. If $L\ge0$ then $`\sum_p(\alpha_p)_+\le L+y`$ and $R\lt L$, impossible. For $L\lt0$ we have $`\sum_p(\alpha_p)_+\le y`$, as required.

Two such intervals have disjoint interiors. Otherwise take a common interior point and round $x$ up to an integer and $y$ up to a multiple of $\theta$. All prime inequalities persist and the two errors after rounding are each at most $bc/\kappa=1/4$. This would yield two different nearest integers at the same point. This argument also applies beyond the original grid in the $y$ direction.

In the moving coordinate $X=x+y$ the right endpoint $-C$ is fixed. The left endpoint is

```math
L(y)+y=\max_{w_p\gt0}
\left(\frac{\alpha_p}{w_p}+\left(1-\frac{q_p}{w_p}\right)y\right).
```

No slope vanishes, since $\theta$ is irrational. Let $\sigma\gt0$ be the minimum absolute slope and $B\ge1$ an upper bound on all absolute slopes. For each record let $E$ consist of $\beta$ and all intersection times of two of these lines with distinct slopes. Its size is bounded solely in terms of the bases.

## 3. An interval estimate at a fixed time

For each interval define

```math
d_p=w_p L+q_p y-\alpha_p\ge0,\qquad d=\sum_p d_p .
```

Small $d$ forces $y$ close to $E$. If some $w_p=0$, then $`q_p(y-\beta)\le d_p`$. Otherwise at least two slopes differ, since one equals one at $p_0$ and some $q_p\gt0$. The corresponding two lines both have values within $`d/\min_{w_p\gt0}w_p`$ of the maximum. Thus in all cases

```math
\mathop{\mathrm{dist}}(y,E)\le C_0 d
```

with a fixed $C_0$.

**Lemma.** Fix $D,K\ge1$. For all sufficiently large $t$, any nonempty collection of intervals at the same time with lengths at least $t/K$ and span $W\le Dt$ satisfies

```math
\sum_i d_i-\sum_p\max_i d_{i,p}\le W-\sum_i\lambda_i+t .
```

**Proof.** Put the intervals in order by increasing $L_i$. Their number is at most $DK$, and successive left endpoints differ by at least $t/K$. We have

```math
-C_i-\sum_p\alpha_{i,p}=\lambda_i+d_i,\qquad
-\min_i C_i-\sum_p\min_i\alpha_{i,p}
\le W+\sum_p\max_i d_{i,p}.
```

For the second inequality use $`\alpha_{i,p}\ge w_p\min L_i+q_p y-\max_i d_{i,p}`$ and $`-\min C_i=\max R_i+y`$.

Suppose the lemma fails along a sequence $t\to\infty$. Pass to a fixed number $l$ of intervals and fixed indices attaining the minima of $C$ and each $\alpha_p$. Use the vector $`(\xi_i-\xi_1)_{2\le i\le l}`$. At each prime $p$ take as linear forms all differences from the center minimizing $\alpha_p$. Their product of $p$-adic absolute values is bounded by the product of $`b^{\alpha_{i,p}}`$ over all other indices. At infinity take the differences from the center minimizing $C$, with the analogous bound using $`b^{C_i}`$. These lists are invertible changes of coordinates as in the [coprime proof](subspace.md#the-interval-bound). By the two displayed inequalities and failure of the lemma the combined product is below $b^{-t}$.

Scale the vector by $`\prod_p p^{\max_i\alpha_{i,p}/\log_b p}`$. All exponents are integers. This gives an integer vector without changing the combined product. Removing its gcd can only decrease the product. Its height is at most

```math
b^{\max_i C_i+\sum_p\max_i\alpha_{i,p}}\le b^W,
```

using $`\max_i\alpha_{i,p}\le w_p\max L_i+q_p y`$ and $`\max C_i\le-y-\min L_i`$.

One interval cannot violate the lemma. With two, the product formula suffices. Otherwise the Subspace Theorem with saving $1/D$ gives a fixed integer relation $`\sum_i e_i\xi_i=0`$ on a subsequence, with coefficients summing to zero and not all zero. For the last nonzero coefficient index $j\ge2$ take a prime attaining the maximum in $L_j$ and pass to a subsequence on which it is fixed. For every $i\lt j$,

```math
\alpha_{j,p}-\alpha_{i,p}\ge w_p(L_j-L_i)\ge w_p t/K .
```

The cutoff cannot be active at the larger value. Thus the valuation of $\xi_j$ is below every earlier valuation by a quantity tending to infinity. The fixed coefficients cannot cancel that term. This proves the lemma.

## 4. Time estimates

We use $Y=m\theta$ and the notation of [Section 2 of the coprime proof](typical.md#2-a-quantity-that-records-new-intervals). Thus $g=m-\sum\lambda_i$ and

```math
M_y(t)=g+\sum_i\min(t,\lambda_i),\qquad
Q_y(\mathcal A)=\frac{t}{M_y(t)}\#\{i:\mathcal A(i)\},\qquad
s_y(t)=Q_y(\lambda\gt t).
```

Use $0\lt t\le m$ and average over $`0\le y\le Y`$, denoting this average by angle brackets. All constants below may depend on $b,c$. We will prove

```math
\lim_{u\downarrow0}\sup_{m,a,t}
\left\langle Q_y(\lambda\gt t,\ d\lt ut)\right\rangle=0,
\qquad
\lim_{V\to\infty}\sup_{m,a,t}
\left\langle Q_y(\lambda\gt Vt)\right\rangle=0 .
```

### Times close to a start or a change of slope

Take $V\ge1$ and $0\lt u\le h$ with $Bh\le V/4$ and $h\le\theta V$. We have

```math
\left\langle Q_y(\lambda\gt Vt,\ \mathop{\mathrm{dist}}(y,E)\lt ut)\right\rangle
\ll \frac{h}{\log(1+V/4)}+\frac{u}{h}.
```

First count all intervals with $`\lambda\gt Vt`$ and $`0\le y-\beta\lt ht`$. For $z\ge\beta$ the length before taking its positive part is Lipschitz with constant $B$. At $\beta$ the length of each counted interval was therefore at least $`(V-Bh)t\ge 3Vt/4`$. Its appearance dropped $`P(y)=M_y(t/2)`$ by at least $Vt/4$. Between these possible jumps $P$ is piecewise linear with derivative at most $`2BP/t`$, since only lengths above $t/2$ contribute. Extend $P=m$ to negative times. As in the [birth estimate](typical.md#2-a-quantity-that-records-new-intervals), if $n$ intervals are counted then

```math
e^{2Bh}P(y-ht)\ge P(y)+Vtn/4 .
```

Taking logarithms, using $`P(y)\le M_y(t)`$ and $`tn/M_y(t)\le1`$, and integrating the difference of logarithms gives the first term of the bound.

For the rest we have $`y-\beta\ge ht`$. Divide $[0,Y]$ into time intervals of length $ht$ with at most one shorter piece. If a record is counted anywhere in a piece, it is defined throughout that piece and has length at least $`3Vt/4`$ throughout. If there are $k\gt0$ distinct such records, we have $`M_y(t)\ge3kt/4`$ on that piece. Each record spends at most $`2|E|ut`$ units of time within $ut$ of its exceptional times. Thus the integral of its normalized count, summed over the $k$ records, is $O(ut)$ per piece. We can suppose $Vt\lt m$ or the count is zero, so $`ht\le Y`$. The number of pieces is at most $`2Y/(ht)`$. This gives the second term.

With $V=1$ and $`h=\sqrt u`$ the bound tends to zero as $u\downarrow0$. By $`\mathop{\mathrm{dist}}(y,E)\le C_0d`$ this proves the first limit. Also, for each **fixed** $u$, the displayed bound can be made arbitrarily small by first taking $h$ large and then $V$ sufficiently large.

### Long intervals away from exceptional times

Fix $1\le U\lt V$ and $u\gt0$ with $Bu\le V/4$. Order the intervals of length greater than $Ut$ from left to right. Consider those in the list with length greater than $Vt$ and distance from $E$ at least $ut$. Call these regular for this estimate. The other listed intervals are either in the middle band $`Ut\lt\lambda\le Vt`$ or close to an exceptional time.

Between consecutive listed intervals that are both regular the gap is at least $\sigma ut$. Indeed both remain present for $ut$ units of time in either direction. In the moving coordinate the first one's right end stays fixed, while the second one's left end moves linearly with absolute speed at least $\sigma$. Choose the direction that moves it left. Disjointness proves the gap bound. There is no restriction at $Y$ because the regions were defined for all $y\ge0$.

Let $n$ be the size of the list and $e$ the number of its nonregular members. At least $n-1-2e$ consecutive pairs are both regular. All gaps together have length at most $U M_y(t)$. If $n\ge2$ this yields

```math
n\le \frac{2U M_y(t)}{\sigma ut}+4e .
```

The same inequality holds if $n=1$. Only the case of a single regular member needs checking. In one time direction its length grows by at least $\sigma ut$, and it never exceeds $m$. Thus $`\sigma ut\le m-\lambda\le U M_y(t)`$.

We conclude that

```math
\begin{aligned}
Q_y(\lambda\gt Vt)\le{}&
\frac{2U}{\sigma u}+4Q_y(Ut\lt\lambda\le Vt)
\\ &+4Q_y(\lambda\gt Vt,\ \mathop{\mathrm{dist}}(y,E)\lt ut).
\end{aligned}
```

To get the second limit, use disjoint bands as in [Section 3 of the coprime proof](typical.md#3-the-contribution-of-very-long-intervals). Starting at $U=1$, choose $u$ large to make the first term small. Then choose $V$ large to make the average of the last term small. Repeat with this $V$ as the next $U$. The sum of the middle terms over any number of bands is at most four. One band therefore has small average if enough bands were used, and the final tail is no larger.

## 5. From the two limits to the count

Here is the precise adaptation of the [integration over scales](typical.md#4-integrating-over-scales). Choose $\eta\gt0$ small enough that $`\langle Q_y(\lambda\gt t,d\lt\eta t)\rangle`$ is arbitrarily small, uniformly over $m,a,t$. Choose $V,D,K$ in that order as there, with $`\langle Q_y(\lambda\gt Vt)\rangle\le\eta^2`$ and $`V/(D-V)\le\eta^2`$. Remove intervals longer than $Vt$ and group the ones with $`t/K\le\lambda\le Vt`$ into spans at most $Dt$ within the remaining components. The group count is at most

```math
\frac{V M_y(t)}{(D-V)t}+1+\#\{i:\lambda_i\gt Vt\}.
```

In a group omit one interval maximizing $d_p$ for each prime. This discards at most $s$ intervals, where $s$ is the number of primes dividing $bc$. The sum of $d$ over those left is at most the group gaps plus $t$ by Section 3. Therefore the count in the group with $`\lambda\gt t,\ d\ge\eta t`$, multiplied by $\eta t$, is at most the gaps plus $`(1+s)t`$. The total of the gaps is at most $M_y(t/K)$. On scales with $`M_y(t/K)\le\eta^2 M_y(t)`$, division by $M_y(t)$ and averaging give

```math
\begin{aligned}
\left\langle s_y(t)1_{\{M_y(t/K)\le\eta^2 M_y(t)\}}\right\rangle
\le{}&\left\langle Q_y(\lambda\gt t,d\lt\eta t)\right\rangle
\\ &+O_{b,c}\left(\eta+\frac{Vt}{\eta m}\right).
\end{aligned}
```

Here we used $`t/M_y(t)\le Q_y(\lambda\gt Vt)+Vt/m`$. This estimate holds above the fixed threshold from the lemma. The other scales in each block $`[K^i,K^{i+1}]`$ contribute at most $2\log(1/\eta)$ to the integral of $s_y(t)$ against $dt/t$, exactly as before. Taking $K$ so large that $`2\log(1/\eta)\le\eta\log K`$, then letting $m$ tend to infinity and $\eta$ decrease to zero, proves

```math
\left\langle\log(m/M_y(1))\right\rangle=o(\log m).
```

For $`j\theta\le y\lt(j+1)\theta`$, every point outside $F_j$ covers its whole unit-width cell across this strip. The prime constraints persist and the error grows by a factor at most $bc$. Thus $g\le F_j$.

To count the intervals, round the left endpoint of each up to the next integer $-h$ (keeping integer endpoints) and use row $j+1$. The rounded point gives error at most $1/4$ and recovers that center, so the assigned $h$ are distinct. If $h$ is outside $F_j$, multiplying the nearest integer in row $j$ by $c$ gives the nearest integer in row $j+1$. The center is therefore the one in row $j$. Consecutive such good positions in row $j$ have identical centers, as multiplication by $b$ also preserves the nearest-integer assignment there. This gives at most $F_j+1$ centers from those runs and at most $F_j$ others. Consequently $`M_y(1)\le3F_j+1\le4F_j`$, proving the residue estimate.

## 6. Removing trailing zeros

Return to the original multiplicatively independent $b,c$. Write

```math
\min_{p\mid b}\frac{\nu_p(c)}{\nu_p(b)}=\frac{r}{s}
```

in lowest terms, with $s\ge1$. Choose a minimizing prime $p_0$. The integer $`c_1=c^s/b^r`$ is greater than one and is prime to $p_0$. Its logarithm to base $b$ is irrational. For $0\le v\lt s$ put $`a_v=c^v/b^{\lfloor vr/s\rfloor}`$. These are integers with $`\nu_{p_0}(a_v)\lt\nu_{p_0}(b)`$. We have

```math
c^{sj+v}=b^{rj+\lfloor vr/s\rfloor}a_v c_1^j .
```

The power of $b$ merely appends zeros. Apply the residue estimate to bases $b,c_1$ with multiplier $`(b-1)a_v`$, which meets the nondivisibility condition at every $j$.

Let $N=a_v c_1^j$. Choose a fixed integer $l$ such that $`(b-1)b^{-l}\lt1/(4b^2c_1^2)`$. If $h\ge l$ and digits $h-l$ through $h-1$ of $N$ are identical, say all equal to $d$, then the fractional part of $N/b^h$ differs from $d/(b-1)$ by at most $b^{-l}$. The corresponding position does not contribute to $F_j$. Pad with zeros above the leading digit, which adds at most one change. Each change is in at most $l$ such windows, so

```math
F_j\le l+l(D_b(N)+1).
```

The residue estimate implies that for any fixed $\delta\gt0$ all but $o(m)$ of $0\le j\lt m$ have $`F_j\ge m^{1-\delta}`$. Take $0\lt\delta\lt\min(1,\epsilon)$ and combine the finitely many classes $v$, restricting to $1\le sj+v\le m$ (the endpoint $j=m$ may be dropped). This proves the theorem. Each change uses at least one nonzero digit, and each digit participates in at most two changes. The upper bound for the digit sum is $O_{b,c}(n)$ by the length of the expansion. The density-one interpretation follows by the same [nested exceptional-set argument](typical.md#5-returning-to-the-integer-exponents).
