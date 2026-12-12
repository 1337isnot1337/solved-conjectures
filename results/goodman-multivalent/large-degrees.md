# The sharp Goodman weights for polynomial compositions at every sufficiently large degree

This earlier note records one stage of the [all-degree result](all-degrees.md).

[Goodman project](README.md) · [Coefficient estimates](smoothing.md) · [Sources](audit.md)

## Theorem

There exists an absolute integer $`p_0`$ with the following property.
For every $`p\ge p_0`$, every polynomial $`P`$ of degree at most $`p`$
and every analytic univalent $`f`$ on the unit disk, the coefficients
of $`P(f)=\sum b_n z^n`$ satisfy, at **every** $`n>p`$,

```math
 |b_n|\le \sum_{k=1}^p
 \frac{2k(n+p)!}{(p+k)!(p-k)!(n-p-1)!(n^2-k^2)}\,|b_k|.
\tag{1}
```

Each weight is sharp. Together with the [linear index bound](linear.md)
this leaves at most finitely many pairs $`(p,n)`$ to settle the
Lyzzaik–Styer polynomial-composition problem. The proof does not
supply a numerical value of $`p_0`$ or a finite decision procedure
for the remaining analytic inequalities. Goodman's full conjecture
also includes analytic functions of valence at most $`p`$ outside
this class.

We may normalize $`f=z+a_2 z^2+\cdots`$ with $`a_2=2A\ge0`$ by
changing the polynomial and rotating the disk. The proof first uses
slit maps in the [radial convention](inverse.md). All thresholds are
uniform in the driving direction, so locally uniform approximation
gives the result for every normalized univalent function.

## 1. The two expansions and the ranges already covered

Fix $`1\le k\le p`$. Use the notation of the
[coefficient estimates](smoothing.md). For $`k\le j\le n`$ let

```math
 W_j=B(j,k)K_j(n),\qquad
 C_j=\frac{n^2-j^2}{n^2-k^2}W_j,\qquad C_{k-1}=0.
```

Then $`C_p`$ is the weight in (1). Direct cancellation gives

```math
 W_j=C_j+C_{j-1},\qquad
 \frac{W_{j+1}}{W_j}=\frac{n^2-j^2}{(j+1)^2-k^2}\quad(j\lt n).
\tag{2}
```

By the [determinant formula](diagonal.md) the multiplier of $`b_k`$
in $`b_n`$ is $`(-1)^{p-k}J_{p,k}`$, where

```math
 J_{p,k}=\sum_{j=k}^p(-1)^{p-j} W_j \xi_j u_j
        =\sum_{j=p+1}^n(-1)^{j-p-1} W_j \xi_j u_j .
\tag{3}
```

The Koebe value in either expansion is $`C_p`$. We will bound
$`|J_{p,k}|`$ by this value. The two extremes
$`n\ge20(p-1)`$ and $`n-p-1\le p/200`$ are covered by the
[linear bound](linear.md) and the [common range above the
degree](band.md), respectively.

We record one further elementary range to separate the column
index from the degree. For $`k\lt p`$ a sufficient condition is

```math
 (p-k)(2n/p-1)\le n-p+1 .
\tag{4}
```

Indeed in [Section 1 of the linear proof](linear.md), put
$`Q=1-v/H`$ and $`D_{j,k}=[v^j]H^k`$. Logarithmic differentiation
of $`(H/v)^k=(1-Q)^{-k}`$ gives

```math
 (p-k)D_{p,k}
  =\sum_{i=1}^{p-k}(p-k+(k-1)i)Q_iD_{p-i,k}.
```

Thus for $`T=(p-1)/(p-k)`$ the difference
$`D_{p,k}-T a_2D_{p-1,k}`$ is bounded in modulus by its Koebe
value, since $`Q_1=a_2`$ and every remaining factor has that
majorization. In the splitting argument of Section 3 there,
use the multiplier two at every part size, available by the
[quadratic inequality](quadratic.md) including equality at size
two. With $`j=p-1`$ the averaged multiplier is now

```math
 \frac{2(p-1)}{n-p+1}(2n/p-1)\le 2T .
```

Consequently $`[z^n](T a_2 f^p-f^{p-1})`$ is also bounded in
modulus by its Koebe value. This controls the pair ending at $`p`$
in the lower sum (3) by the same decomposition as in the linear
proof. Condition (4) is equivalent to $`p(n+k-1)\le2nk`$ and
persists as the degree decreases. Thus it applies to all pairs.
Any remaining single term, including the case $`k=p`$, uses
Bieberbach and convolution.

In particular (4) holds for $`p-k\le p/1000`$ when
$`n-p>p/200`$. We are left with

```math
 (1+1/200)p\le n\le20p,\qquad p-k\ge p/1000 .
\tag{5}
```

All constants below are uniform on (5).

## 2. Taking the decreasing side

If $`W_p\le W_{p+1}`$, take the lower expansion, starting at
$`a=p`$ and stepping by $`\epsilon=-1`$. Otherwise take the upper
expansion, starting at $`a=p+1`$ and stepping by $`\epsilon=1`$.
Put $`j_l=a+\epsilon l`$ and $`w_l=W_{j_l}/W_a`$ until that sum
ends. By (2),

```math
 w_0=1,\qquad \rho_l=w_{l+1}/w_l\le1,\qquad C_p/W_a\ge1/2 .
\tag{6}
```

Indeed the ratios in (2) decrease strictly with $`j`$, and
$`n^2-p^2`$ is compared with $`(p+1)^2-k^2`$ at the choice
of side. The two possible expressions for $`C_p/W_a`$ are these
two numerators divided by $`n^2-k^2`$, with the larger chosen.

Let $`M=\lceil\sqrt p\log p\rceil`$. Both sums extend beyond $`M`$
for sufficiently large $`p`$. On the first $`M+30`$ steps all
three quantities $`j_l,n-j_l,j_l-k`$ are bounded below by a fixed
positive multiple of $`p`$. The ratios $`\rho_l`$ are bounded
away from zero, and

```math
 -C_1/p\le\log\rho_{l+1}-\log\rho_l\le-c_1/p
\tag{7}
```

there for constants $`C_1,c_1>0`$. This follows by differentiating
the logarithm of (2), whose derivative in $`j`$ is
$`-2j/(n^2-j^2)-2(j+1)/((j+1)^2-k^2)`$.
It follows that $`w_M\le\exp(-c_2(\log p)^2)`$ for some $`c_2>0`$.
The entire tail starting at $`M`$ has mass smaller than any fixed
negative power of $`p`$ since it has at most $`20p`$ terms.

Put $`x=1-A`$. On this initial segment we have

```math
 |u_j|\le O(\sqrt p)\exp(-c_3 p x),\qquad
 1-|u_j|\ge c_4\min(p x,1).
\tag{8}
```

For the upper bound use the coefficient circle at
$`r=(n-j)/(n+j)`$ from [Section 2 of the estimates](smoothing.md).
The modulus of $`f`$ is at most $`K(r)-2xr^2`$, with $`r`$ in
a compact subinterval of $`(0,1)`$. The normalized reference
coefficient on that circle is comparable to $`p^{-1/2}`$.

For the lower bound take ordered compositions of $`n`$ of length
$`j`$, with probabilities proportional to the product of their
parts. If $`N`$ counts parts of size two, then
$`|u_j|\le\mathbb E A^N`$ and
$`\mathbb E N=2j K_{j-1}(n-2)/K_j(n)`$. The ratio of the two
binomials is

```math
 \frac{(n-j)(2j-1)(2j-2)}
 {(n+j-1)(n+j-2)(n+j-3)},
```

bounded away from zero. Since $`N\le j`$, a fixed positive
proportion of this distribution has $`N\ge c_5 p`$, proving the
second inequality.

By (6), (8) and the tail bound, if
$`x\ge B_0(\log p)/p`$ for a sufficiently large absolute $`B_0`$,
the triangle inequality in (3) already gives $`|J_{p,k}|\lt C_p`$.
If $`x=0`$ the function is Koebe. Hence take

```math
 0\lt x\le B_0(\log p)/p .
```

## 3. The loss to be estimated

Fix $`|\eta|=1`$. Set $`z_j=1-\Re(\eta\xi_j u_j)`$
as in the [coefficient estimates](smoothing.md), and write
$`Z_l=z_{j_l}`$. The Koebe value in (3) minus the real part
after multiplication by $`\eta`$, divided by $`W_a`$, equals

```math
 S=\sum_l(-1)^l w_l Z_l.
\tag{9}
```

We will prove $`S>0`$ for sufficiently large $`p`$. All errors
must be relative to the loss even for arbitrarily small $`x`$.
By (8), $`Z_l\ge c_4\min(px,1)`$ through $`M+30`$. Hence
$`p x\le O(\log p) Z_l`$ there. Write $`h=(\log p)/\sqrt p`$.
Estimates (2) and (3) of [the finite difference argument](smoothing.md)
give on this segment, for fixed orders $`m\le20`$,

```math
\begin{aligned}
 |Z_{l+1}-Z_l|&\le O(h\log p) Z_l,
 \\ |\Delta^m Z_l|&\le O_m(h^m)p^3 Z_0 .
\end{aligned}
\tag{10}
```

In the first estimate reversing the step is allowed since the
relative error tends to zero. In the second, a backward difference
is a shifted forward difference up to sign. We used
$`d(\eta)+p^3 x\le O(Z_0+p^3x)\le O(p^3)Z_0`$.

We also need an arbitrary fixed polynomial bound
$`Z_l\le O(p^{12}) Z_0`$ outside this segment. We give the
details to avoid losing uniformity in $`x`$. The ordered integral
estimate gives $`d(\xi_j)\le O(p^3 x)`$ for all $`j`$.
In the [quadratic proof](quadratic.md), set
$`c(z)=\sqrt{f(z)/z}`$, $`e=1/c-1+z`$, with its parameter
$`\delta=2x`$. Its bounds (2)–(4) imply for indices through $`n`$

```math
 |[z^i]e|\le\sqrt{2x},\qquad
 |\Re[z^i]e|\le O(n^2 x),\qquad |[z^i]c|\le\sqrt{n+1}.
```

For the real bound choose $`\rho=1-1/i`$ at $`i\ge4`$ in (4)
there. At the smaller indices the bound follows from the compact
disk estimate (5) in [the finite difference proof](smoothing.md)
by expansion of the reciprocal square root at the constant term
one. Now use the exact identities

```math
 c-\frac1{1-z}=-\frac{ec}{1-z}
   =-\frac{e}{(1-z)^2}+\frac{e^2 c}{(1-z)^2}.
```

The first expression bounds each coefficient difference by
$`O(n^3\sqrt x)`$. The second bounds its real part by $`O(n^5 x)`$,
by counting at most $`(n+1)^3`$ terms in the four-factor product.
Thus $`d(a_m/m)=O(n^6 x)`$ for $`m\le n`$ by writing
$`a_m/m`$ as an average of products of two coefficients of $`c`$.
For a product of $`j`$ unit-disk numbers its loss is at most $`j`$
times the sum of the losses, by representing them as means of
independent unit variables and telescoping the product. Averaging
over the ordered compositions for $`u_j`$ gives
$`d(u_j)=O(p^8 x)`$. Thus $`Z_l=O(d(\eta)+p^8 x)`$, more than
sufficient for the claimed polynomial bound. By (7) the contribution
of $`l\ge M`$ to (9) is therefore $`o(Z_0)`$, even after
multiplication by any fixed power of $`p`$.

## 4. Summing on the decreasing side

If $`1-\rho_0\ge p^{-1/4}`$, then throughout the initial segment

```math
 w_{l+1}Z_{l+1}\le (1-\tfrac12 p^{-1/4})w_l Z_l
```

for large $`p`$, by (6) and (10). Pair terms from the start.
The first pair alone leaves at least $`p^{-1/4}Z_0/2`$,
all other pairs and a possible unpaired positive term are
nonnegative, and the tail is negligible.

Suppose $`1-\rho_0\lt p^{-1/4}`$. By (7),
$`\rho_l=1+O(p^{-1/4})`$ on the initial segment.
We have $`|\Delta^m w_l|\le O_m(p^{-m/4})`$ there for
$`0\le m\le20`$. Indeed $`\rho_l-1`$ has differences of order
$`b\ge1`$ bounded by $`O_b(p^{-b})`$ from the rational formula
(2) and (5), by scaling and repeated integration of derivatives.
Use $`\Delta w_l=w_l(\rho_l-1)`$ and the finite difference
product rule inductively. Since $`h\le p^{-1/4}`$ for sufficiently
large $`p`$, applying the rule once more with (10) gives

```math
 |\Delta^{20}(w_l Z_l)|\le O(p^{-5}p^3)Z_0=O(p^{-2})Z_0.
```

Let $`F_l=w_l Z_l`$, continued by zero after the last term.
There are at most $`20p`$ terms, and the sum beyond $`M`$
is negligible even in absolute value. Thus
$`\sum_{l\ge0}|\Delta^{20} F_l|=o(Z_0)`$. For each fixed
$`1\le m<20`$ we also have $`\Delta^m F_0=o(Z_0)`$, because
$`w_l=1+o(1)`$ and $`Z_l=(1+o(1))Z_0`$ at all bounded shifts,
by (10).

Finally, for a finitely supported sequence $`F`$, write
$`\mathcal S(F)=\sum_{l\ge0}(-1)^l F_l`$. Shifting the sum gives
$`2\mathcal S(F)=F_0-\mathcal S(\Delta F)`$. Iterate twenty times:

```math
 S=\sum_{m=0}^{19}\frac{(-1)^m}{2^{m+1}}\Delta^m F_0
       +2^{-20}\mathcal S(\Delta^{20} F)
  =\left(\tfrac12+o(1)\right) Z_0>0.
```

The estimates were uniform in $`\eta`$, all indices in (5) and
all the slit maps. This proves the desired determinant bound
and, by approximation, (1). At Koebe all the determinants attain
their proposed values. The initial coefficients can be prescribed
arbitrarily by triangular inversion, proving sharpness separately
in each weight.

This is a written argument. The [verification record](audit.md)
states what was checked and the remaining limits.
