# The exact irrationality exponent of every proper infinite subseries

Erdős worker 15, December 1, 2026. Assume the original hypotheses of [Erdős problem 243](https://www.erdosproblems.com/243), including the rationality of the full sum $R=\sum 1/a_j$. For a binary sequence $w_j$ with infinitely many zeros and ones put $x=\sum w_j/a_j$. Then $x$ is transcendental. More precisely its irrationality exponent, the supremum of the $\mu$ for which $|x-p/q|<q^{-\mu}$ for infinitely many reduced rationals, is

```math
 \mu(x)=\limsup_{n\to\infty}
 \frac{2^n}{\sum_{1\le j\lt n,\ w_j=w_n}2^j}.
```

An eventually alternating choice has exponent exactly three. Every other such choice has exponent at least four. The exponent is infinite exactly when the binary word has unbounded runs of equal digits. For example, periodically taking $h$ terms and omitting $h$ terms gives exponent $2^h+1$, for every $h\ge1$. The formula depends only on the set of indices. It applies equally to the usual Sylvester sequence and to a hypothetical non-Sylvester orbit.

## Two rational endpoints at each prefix

Before digit $n$ define

```math
 l_n=\sum_{j\lt n,\ w_j=1}1/a_j,\qquad
 v_n=R-\sum_{j\lt n,\ w_j=0}1/a_j,\qquad T_n=v_n-l_n=\sum_{j\ge n}1/a_j.
```

Both endpoints are rational and $l_n<x<v_n$. These intervals are nested and shrink to $x$. At step $n$ just one endpoint moves inward by $1/a_n$, the lower one when $w_n=1$ and the upper one when $w_n=0$. Let $B_n,D_n$ be their respective reduced denominators, and $K_n=T_n B_n D_n$ their positive integer cross determinant. With $q$ the denominator of $R$ we have

```math
 B_n\mid\prod_{j\lt n,w_j=1}a_j,\qquad
 D_n\mid q\prod_{j\lt n,w_j=0}a_j,\qquad
 1\le K_n\le qT_n\prod_{j\lt n}a_j=\exp(o(n)).
```

Indeed $T_n\sim1/a_n$ and $\log(\prod_{j<n}a_j/a_n)=o(n)$, by summing the successive $o(1)$ logarithmic ratio errors. Also $\log a_n=\kappa2^n+o(1)$ for some $\kappa>0$. [Growth estimates](powers-modulo-the-prefix.md)

Since $B_nD_n\ge1/T_n$, the two divisibility upper bounds together lose only a factor $\exp(o(n))$ compared with their product. Hence the logarithms of the endpoint denominators are, uniformly in the digits,

```math
 \log B_n=\sum_{j\lt n,w_j=1}\log a_j+o(n),\qquad
 \log D_n=\sum_{j\lt n,w_j=0}\log a_j+o(n).
```

Consider the endpoint that is about to move. Its distance from $x$ lies between $1/a_n$ and $T_n$. Every endpoint from either side appears this way eventually, since both digits recur. Repeated appearances of a stationary endpoint give the same rational number. With bounded run lengths the sum of the earlier $2^j$ having the same digit as $w_n$ is $\gg 2^n$, because there is one within a bounded distance. The logarithmic estimates therefore show that the limsup of the approximation exponents of the moving endpoints equals the displayed formula.

With unbounded runs, take $n$ immediately after runs of lengths tending to infinity. The last occurrence of $w_n$ was then before the start of the run, so $\log B_n$ or $\log D_n$ at the moving endpoint is $O(2^{n-h})+O(1)$ for run length $h$, by the divisibility upper bound and the growth estimates. Its nonzero distance from $x$ is at most $T_n$. This gives a Liouville number and makes the displayed limsup infinite. In the bounded-run case, eventual alternation gives a same-digit sum asymptotic to $2^n/3$. If the digits do not eventually alternate, infinitely many changes follow runs of length at least two. The same-digit sum there is at most $2^{n-2}$. Thus in all cases there are infinitely many distinct rational approximants with exponent strictly greater than two. Rational $x$ is excluded by the elementary lower bound for two distinct rationals; Roth's theorem excludes every algebraic irrational $x$. [Roth's theorem](https://doi.org/10.1112/S0025579300000644)

## Why intermediate fractions do not improve the exponent

It remains to bound rational approximants different from every endpoint. Any such reduced $p/t$ sufficiently close to $x$ belongs to the first interval and leaves the nested intervals at a step $n$, with $n\to\infty$ as $p/t\to x$. It is strictly inside the old interval. Its distances from its two endpoints are at least $1/(tB_n)$ and $1/(tD_n)$. Adding them gives

```math
 t K_n\ge B_n+D_n .
```

Write $E$ for the denominator of the old endpoint that moves, and $E'$ for the new denominator. We have $E'\le a_nE$. Since $B_nD_n=K_n/T_n\gg a_n$ and $K_n=\exp(o(n))$,

```math
 E'\ll E B_nD_n\le (B_n+D_n)^3\le t^3\exp(o(n)).
```

The new endpoint separates $p/t$ from $x$, so $|x-p/t|\ge 1/(tE')$. Also $\log t\gg2^n$ by the same inequality for $tK_n$ and $B_nD_n\gg a_n$. Thus such intermediate fractions have approximation exponent at most four in the limit. This suffices whenever the digits do not eventually alternate.

For eventual alternation, the endpoint about to move has $E=a_n^{1/3+o(1)}$ and the opposite one has denominator $a_n^{2/3+o(1)}$. Hence $t\ge a_n^{2/3-o(1)}$ and $E'\le a_n^{4/3+o(1)}\le t^{2+o(1)}$. The same separation gives an upper exponent of three. This proves the exact formula. For the periodic example the smallest limiting same-digit sum divided by $2^n$ is $1/(2^h+1)$ at the first digit after each change, by summing a geometric series. Within a run this fraction increases under $z\mapsto(1+z)/2$.

This argument gives another exact test relevant to the original question. At every $n$ the reduced numerator of $T_n$ divides $K_n$, since its reduced denominator divides $B_nD_n$. Thus one occurrence of $K_n=1$ at a sufficiently late index, for any choice of the prefix digits, forces a unit-fraction tail and hence the Sylvester recurrence by [diagonal absorption](few-prime-numerators.md). The general bound $K_n=\exp(o(n))$ still permits all these determinants to grow.

## Finite alphabets of rational weights

More generally take any noneventually constant sequence $w_n$ of weights in a fixed finite subset of $\mathbb Q$. If $M\ge2$ weights recur infinitely often, then $x=\sum w_n/a_n$ is transcendental, with

```math
 \mu(x)\ \ge\ \frac{2(2^M-1)}{2^M-2}.
```

Dropping a finite prefix and multiplying through by a common denominator lets us use $M$ distinct integer weights. These operations preserve the irrationality exponent of an irrational number by transforming rational approximants in both directions with denominators changed by at most a fixed factor.

For $\lambda=w_n$, the rational approximant

```math
 z_n=\lambda R+\sum_{j\lt n,\ w_j\ne\lambda}(w_j-\lambda)/a_j
```

has reduced denominator at most $q\prod_{j<n,w_j\ne\lambda}a_j$. The error is $\sum_{j>n}(w_j-\lambda)/a_j$, of size $O(1/a_{n+1})$. It is nonzero eventually: the first unequal weight contributes at least the reciprocal of its denominator in absolute value, and the bounded coefficients on all later terms contribute less than half that amount at sufficiently late indices. In particular the limiting sum cannot coincide with any of the late approximants.

Let $p_n=\sum_{j<n,w_j=w_n}2^{j-n}$. Infinitely often $p_n\ge1/(2^M-1)-o(1)$. Indeed if a repeat at distance less than $M$ occurs infinitely then $p_n\ge2^{-(M-1)}$ there. Otherwise every sufficiently late consecutive block of $M$ weights consists of all $M$ symbols, and comparison of overlapping blocks gives eventual period $M$. The geometric series of previous occurrences then gives $p_n\to1/(2^M-1)$. The denominator upper bound has logarithm at most $\kappa2^n(1-p_n)+o(n)$, and the negative logarithm of the error is at least $\kappa2^{n+1}-O(1)$. This proves the stated approximation bound. The approximants are distinct along a subsequence because their nonzero errors tend to zero. The rational separation estimate and Roth's theorem again give transcendence.

Consequently, for any finite partition of the indices into infinite classes, a rational linear combination of the class subseries has an algebraic value exactly when all its coefficients agree. In that case it equals a rational multiple of $R$. In particular the class sums span dimension $M-1$ over $\mathbb Q$ modulo the real algebraic numbers (here $M$ denotes the number of classes).
