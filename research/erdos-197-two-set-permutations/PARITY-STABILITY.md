# Parity stability with a vanishing fraction of holes

This finite lemma is used in [the limit theorem for Erdős 197](LIMITS.md).
It uses [Sharma, Corollary 2.7.2](https://www.maths.tcd.ie/EMIS/journals/EJC/Volume_16/PDF/v16i1r63.pdf#page=12)
and the [prefix discrepancy estimate](PERIODIC-RUNS.md#how-a-prefix-meets-an-interval).

## Statement

From $`[1,n]`$ remove $`o(n)`$ integers. Order the remaining ones so
that no subsequence of three is an arithmetic progression in either
direction. For any prefix let $`b_0,b_1`$ be the proportions of the
even and odd integers of the **whole interval** that occur in it.

Then, uniformly over prefixes,

```math
\min(b_0,1-b_0,b_1,1-b_1)\longrightarrow0 .
\tag{1}
```

In particular the first half of the order is one parity up to $`o(n)`$
errors. This works also in the index coordinates of an arithmetic
progression. No rate of decay for the proportion of holes is assumed.

## Sampling long rows

Write $`f`$ for the prefix indicator on the interval, zero at holes.
Let $`g(j)=f(j)-b_{j\bmod2}`$ on the interval and zero outside.
By applying (2) of the prefix discrepancy estimate separately to
the two parities, we have

```math
\sup_{U,r}\left|\sum_{\substack{j\in U\\j\equiv r\bmod 2}}g(j)\right|=o(n)
\tag{2}
```

where $`U`$ ranges over subintervals. Indeed each parity has $`o(n)`$
holes, and replacing its listed denominator by its full size costs
$`o(n)`$ in the count.

Fix an integer $`P\ge2`$ and let $`L`$ be the product of primes at most
$`P`$. Take an integer $`K>P`$, and put $`D=\lfloor n/(8K)\rfloor`$.
Choose $`d`$ uniformly in $`[1,D]`$ subject to $`(d,L)=1`$. In particular
$`d`$ is odd. We claim

```math
\lim_{P\to\infty}\limsup_{K\to\infty}\limsup_{n\to\infty}
\frac{1}{n}\sum_{x\in\mathbb Z}\mathbb E_d
\left|\frac1K\sum_{i=0}^{K-1}g(x+2id)\right|^2=0.
\tag{3}
```

To see how this suffices, take a uniform start $`x`$ in
$`[n/4,n/2]`$ and use the full row $`x+jd`$ for $`0\le j\lt 2K`$.
At each fixed $`P,K`$, with probability tending to one the row has no
hole, by the union bound over its positions. By (3) and the same
estimate with start $`x+d`$ the two half-row means, over the even
and odd indices, are close to their respective $`b_r`$ with high
probability in the iterated limit. For the second mean just bound
the sum over $`x+d`$ by the whole sum for each fixed $`d`$.

In a complete row the induced order is a 3-free permutation. The first
$`K-6`$ places have one parity of indices by Sharma. Thus at any prefix
one parity has proportion at most $`6/K`$ or at least $`1-6/K`$.
If (1) failed on a subsequence, choose $`P`$ large, then $`K`$ large
and then $`n`$ large on that subsequence. A complete row with both
means bounded away from zero and one would exist by (3), a contradiction.

## Proof of the sampling estimate

Use $`e(t)=\exp(2\pi i t)`$ and integrate over $`\mathbb R/\mathbb Z`$.
By Parseval the expression before taking limits in (3) equals

```math
\frac1n\int |\widehat g(\theta)|^2 A_n(2\theta)\,d\theta,\qquad
A_n(\alpha)=\mathbb E_d B_K(d\alpha),\qquad
B_K(t)=\left|\frac1K\sum_{i=0}^{K-1}e(it)\right|^2.
```

The total mass of $`|\widehat g|^2/n`$ is at most one. For each fixed
$`H`$, the mass where $`n\|2\theta\|\le H`$ tends to zero, with
$`\|\cdot\|`$ distance to the nearest integer. Indeed (2) and summation
by parts on each parity give $`|\widehat g(\theta)|=o_H(n)`$ there.
This region has length $`O(H/n)`$.

For fixed $`P,K`$ it therefore suffices to bound the upper limits of
$`A_n(\alpha_n)`$ for sequences with $`n\|\alpha_n\|\to\infty`$.
Indeed one may first exclude the displayed region, take the supremum
outside and let $`H\to\infty`$, choosing a diagonal sequence if necessary.

Pass to a subsequence. Unless $`\alpha_n=a/q+O(1/n)`$ for a fixed
reduced fraction of denominator $`q\le LK`$, with bounded scaled error
on a further subsequence, the upper limit is $`1/K`$. More explicitly,
if $`n\|Lh\alpha_n\|\to\infty`$ for each $`1\le h\lt K`$, all nonconstant
terms in $`B_K`$ average to zero by geometric summation in the residue
classes modulo $`L`$. Any failure gives the stated approximation.
The case $`q=1`$ was excluded.

In the rational case take $`D(\alpha_n-a/q)\to c`$. The limiting average
is that of $`B_K(ar/q+ct)`$ for $`t`$ uniform on $`[0,1]`$ and $`r`$
uniform modulo $`\mathop{\mathrm{lcm}}(L,q)`$ subject to $`(r,L)=1`$,
independently. This follows from Riemann summation in each residue class.

* If $`2\le q\le P`$, then $`ar/q`$ is at least $`1/q`$ away from
  an integer. For $`|c|\le1/(2q)`$ the geometric sum gives
  $`B_K(ar/q+ct)=O(q^2/K^2)`$. Otherwise the integral is at most
  $`(1+2q)/K`$, by periodicity and the integral $`1/K`$ over a period.
* If $`q>P`$, drop the coprimality restriction at a cost at most
  $`L/\varphi(L)`$ since $`B_K`$ is nonnegative. The unrestricted
  residue average for each $`t`$ is at most $`1/K+2/q`$. Indeed in
  the squared sum only index differences divisible by $`q`$ survive,
  and there are at most $`K(1+2K/q)`$ such ordered pairs. Finally

```math
\frac L{\varphi(L)}
\le 2\prod_{1\le j\le P/2}\left(1+\frac1{2j}\right)
=O(\sqrt P),
```

by including all odd integers in place of the odd primes and bounding
the logarithm by the harmonic sum. Thus after $`K\to\infty`$ the bound
is $`O(P^{-1/2})`$. This proves (3).
