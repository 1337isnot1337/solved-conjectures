# It suffices to control the even omissions in Hofstadter’s sequence

[Problem and earlier bounds](../README.md) · [Error term](rate.md) · [Source and proof checks](audit.md) · [Issue 1456](https://github.com/1337isnot1337/solved-conjectures/issues/1456)

Put
```math
 \sigma=\frac{\sqrt{17}-1}{4}=0.780776\ldots .
```
For [Erdős 423](https://www.erdosproblems.com/423), let $A$ be Hofstadter's
increasing sequence as a set. Start with 1 and 2, then successively take
the least larger integer expressible as a sum of at least two consecutive
earlier terms. We call a positive integer outside $A$ a hole.

**Corollary.** If the number of **even** holes up to $X$ is
$`o(X^\sigma)`$, then $A$ has natural density one, equivalently
$`a_n=n+o(n)`$. In fact, the number of all holes up to $X$
is $`O_D(X/(\log X)^D)`$ for every fixed $D>0$. No bound on
odd holes is assumed.

This is a conditional reduction. The hypothesis on even holes is open.
We prove a more general theorem which can leave out any one fixed class
of integers with the same exact power of two dividing them.

## Statement for sets closed under consecutive sums

Let $A$ be an infinite set of positive integers closed under sums of
consecutive terms in increasing order. For Hofstadter's sequence this
is the [greedy closure observation](../growth.md#1-a-local-exponent).
A sum of two or more terms exceeds its last summand. If the sequence
skipped the sum, it would be a smaller available choice at the first
step passing it.

Fix $`q=2^k`$ with $`k\ge1`$ and put $m=q/2$. Write
```math
 R=\{qj+m:j\ge0\},\qquad
 E(X)=|[1,X]\setminus(A\cup R)|,\qquad B(X)=|A\cap R\cap[1,X]|.
```
Thus $E$ counts the holes outside $R$ and $B$ counts the terms inside $R$.

**Theorem.** If $`E(X)=o(X^\sigma)`$ and $`A\cap R`$ is nonempty,
then $A$ has natural density one. The corollary uses $q=2$ and the
term $1$. The [quantitative argument](rate.md) proves the same
logarithmic savings in this generality, with constants also depending
on $A$ and $q$. In particular the reciprocals of the holes are summable.

The seed condition matters. The set of all positive integers outside
$R$ is itself closed under consecutive sums, as we verify below.
The proof has two parts. First we show that, for summable reciprocal
mass of the outside holes, either almost all of $R$ is present or
almost all of $R$ is absent. Then one seed in $R$ forces enough
further terms in $R$ to rule out the latter case under the power bound.

## 1. The two scales

For $`j\ge0`$ put $`b_j=1_{qj+m\notin A}`$.
For every sufficiently large $j$ the $q$ consecutive integers
```math
 [j-m+1,j+m]
```
sum to $qj+m$. If $`j=qi+r`$ with $`0\le r\lt q`$, the only member of
$R$ in this interval is $qi+m$. If the whole interval is present,
its sum belongs to $A$. We therefore have
```math
 b_j\le b_{\lfloor j/q\rfloor}+e_j,\qquad
 \sum_{j\le Y}e_j\ll_q 1+E(Y+q),
```
where $e_j$ records an outside hole in the interval. We allow $e_j=1$
at the finitely many initial indices where a nonpositive integer occurs.

Also $`3(qi+m)=q(3i+1)+m`$. The neighbors of $qi+m$ are outside $R$.
The sum of these three consecutive integers gives
```math
 b_{3i+1}\le b_i+u_i,\qquad
 \sum_{i\le Y}u_i\ll_q 1+E(qY+q)
```
by recording a missing neighbor or a nonpositive endpoint.

For this section suppose only that
```math
 \sum_{h\notin A\cup R,\ h\ge1}\frac1h\lt\infty .
```
This follows from the theorem's hypothesis by summing on geometric intervals.
It implies $`E(X)=o(X)`$ by discarding any fixed initial part of the sum.

For real $`t>0`$ set $`f_j(t)=b_{\lfloor q^j t\rfloor}`$. On each bounded
interval $`[0,T]`$ the measures of the sets where $`f_{j+1}>f_j`$ have
finite sum. Indeed the first inequality gives the bound
```math
 \sum_{j\ge0}q^{-j-1}\sum_{i\le T q^{j+1}}e_i\lt\infty ,
```
since each outside hole $h$ costs $`O_{q,T}(1/h)`$ in the series.
So the binary functions have only finitely many increases at almost
every point. They converge almost everywhere, and in $L^1$ on each
bounded interval, to a binary $f$. We have $`f(qt)=f(t)`$ almost
everywhere by shifting $j$.

On the middle third of every interval $`[i/q^j,(i+1)/q^j)`$, the second
inequality gives $`f_j(3t)\le f_j(t)+u_i`$.
Write $D_j$ for the union of these middle thirds. We have
```math
 \int_0^T 1_{D_j}(t)\big(f(3t)-f(t)\big)_+\,dt\longrightarrow0
```
by the local $L^1$ convergence and $`E(X)=o(X)`$.
For every integrable function on $`[0,T]`$, restricting the integral
to $D_j$ gives in the limit one third of its original value. This holds
first for intervals by counting whole cells, then for step functions
and by $L^1$ approximation. Hence $`f(3t)\le f(t)`$ almost everywhere.

The function $`g(s)=f(q^s)`$ is periodic with period one up to null
sets. Translating it by $`\log_q3`$ can only decrease it almost
everywhere, so integration over a period gives equality almost everywhere.
The translation is irrational since 3 and $q$ have no common positive
power. Every nonconstant Fourier coefficient therefore vanishes.
Consequently $f$ is constant almost everywhere, equal to zero or one.

Convergence on $`[0,1]`$ counts the first $`q^j`$ values of $b$.
Squeezing arbitrary cutoffs between successive powers of $q$ shows
that the number of exceptions to the limiting bit is sublinear.
If $`f=0`$ almost everywhere we are done. In the other case
$`B(X)=o(X)`$.

## 2. A rate in the almost-absent case

Suppose now $`f=1`$ almost everywhere and $`E(X)=o(X^\sigma)`$.
Let $`C(N)=\sum_{i=0}^{N-1}(1-b_i)`$. The first inequality in Section 1
gives
```math
 C(qN)\ge qC(N)-O_q(1+E(qN+q)).
```
Divide by $qN$ and iterate upwards. Since $`C(M)/M\to0`$ we obtain
```math
 \frac{C(N)}{N}\ll_q
 \sum_{j\ge1}\frac{1+E(q^j N+q)}{q^j N}=o(N^{\sigma-1}).
```
The little-oh estimate is uniform over the summands because the
arguments are at least $N$ and $`\sum_{j\ge1}q^{j(\sigma-1)}`$ converges.
In particular $`B(X)=o(X^\sigma)`$.

## 3. One representative from each pair of residues

Write $`S(y)=\sum_{a\in A,\ a\le y}a`$ and $`T_i=i(i+1)/2`$.
The residues
```math
 T_0,T_1,\ldots,T_{m-1}\pmod q
```
contain exactly one from each pair of residues differing by $m$.
For $`0\le i\lt j\lt m`$, the product
$`2(T_j-T_i)=(j-i)(j+i+1)`$ has opposite-parity factors strictly
between 0 and $q$. Their product is not divisible by $q$, which is
a power of two. Thus the triangular numbers are distinct modulo $m$.
The assertion includes $m=1$.

This calculation also checks the example $`A=\mathbb N_{>0}\setminus R`$.
The full residue block $`1,\ldots,q`$ with $m$ deleted has sum divisible
by $q$. Its prefix residues up to the deletion are the displayed ones.
Afterwards they retrace the same residues modulo $q$ by pairing $i$ with
$q-i$ and then adding $q$. No difference is $m$ modulo $q$.

Take a large integer $Y$. For each multiple $d$ of $q$ with
$`[d,d+m-1]\subseteq[Y,2Y]`$ for which the entire interval is in $A$,
include $`S(d),\ldots,S(d+m-1)`$ in a set $H$. None of these arguments
is in $R$, so only $`o(Y)`$ blocks are lost. Each retained block of
prefix sums is a translate modulo $q$ of the triangular list.
In particular $`|H|\asymp_q Y`$.

Choose $`L=o(Y)`$ tending to infinity, and put
```math
 U=\{S(a-1),S(a):a\in A\cap R,\ a\le L\}.
```
For each such $a$ the two prefix residues differ by $m$. In every
retained high block one can choose a high prefix and one of these
two low prefixes whose difference is $m$ modulo $q$. The difference
is a positive consecutive sum and belongs to $A$. A given low prefix
can be an endpoint of at most two of the pairs, since all successive
terms of $A$ are positive. Thus there are
$`\gg_q YB(L)`$ distinct ordered pairs from $`H\times U`$ giving members
of $`A\cap R`$ up to $`4Y^2`$.

## 4. Counting coincidences

The low prefixes are at most $L^2$. A positive difference $t$ of
two high prefixes at most $L^2$ apart in value can have
at most $`L^2/Y`$ choices of the number of summands between them.
Every such summand is at least $Y$. At a fixed number of summands,
sliding a block strictly increases its sum. Thus for each $`0\lt t\le L^2`$
there are at most $`L^2/Y`$ high pairs of difference $t$.

Write $`r_V(t)`$ for the number of ordered pairs from $V$ with difference
$t$. The number of coincidences between all high-minus-low differences
is
```math
 \sum_t r_H(t)r_U(t)
 \ll_q YB(L)+\frac{L^2}{Y} B(L)^2 .
```
Here the first term covers $t=0$, and $`|U|\le2B(L)`$.
Consequently whenever $`L^2 B(L)\le Y^2`$, Cauchy–Schwarz on the
selected pairs gives
```math
 B(4Y^2)\ge c_q Y B(L)
```
for a fixed $`c_q>0`$. The upper and lower constants do not depend
on the choice of $L$.

## 5. The exponent

Let $X$ tend to infinity, set $`Y=\lfloor\sqrt X/2\rfloor`$ and take
$`L=\lfloor KX^{1/(2+\sigma)}\rfloor`$ for a fixed $`K>0`$.
By Section 2, $`L^2 B(L)=o(L^{2+\sigma})=o(X)`$, so Section 4 applies.
The identity
```math
 \sigma=\frac12+\frac{\sigma}{2+\sigma}
```
gives, with $`b(X)=B(X)/X^\sigma`$,
```math
 b(X)\ge c'_q K^\sigma b(L)
```
for all sufficiently large $X$, with $`c'_q>0`$ independent of $K$.
Fix $K$ large enough to make this factor at least two. Fix a threshold
beyond which the inequality holds, $`L\lt X/2`$, and $L$ is at least
the first member of $`A\cap R`$. Iterate until the argument drops below
the threshold. The final ratio is bounded below by a positive constant,
since its numerator is at least one. This contradicts Section 2.

This excludes the almost-absent case and proves the theorem.
