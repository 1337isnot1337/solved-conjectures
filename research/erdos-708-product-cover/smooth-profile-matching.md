# Matching the small-prime parts of an interval

For an integer $m$, let $s_y(m)$ be its largest divisor supported on primes at most $y$. Let $I$ be any interval of $M$ positive integers and $2\le y\le M$. There is a matching of distinct elements of $[1,M]$ to distinct elements of $I$ preserving the **entire value** of $s_y$, with at most

```math
E(M,y)=\sum_{v\le My,\ P^+(v)\le y}2^{\omega(v)}
```

unmatched source elements. The sum includes $1$. In particular, for any fixed $1\lt B\lt2$ and $y=(\log M)^B$, there are at most $M^{1-1/B+o(1)}=o(\sqrt M/\log M)$ unmatched elements, uniformly in the position of the target.

For [Erdős #708](https://www.erdosproblems.com/708), let $A\subseteq[2,M]$ consist of $n$ distinct inputs with maximum $M$. Let $r(a)$ count the **distinct** primes above $y$ dividing $a$. The following bound holds for the number of target positions needed:

```math
g(A,I)\le n+\sum_{a\in A}r(a)+E(M,y)\log_2 M.
```

In particular the coefficient two holds asymptotically whenever the mean of $r(a)$ is at most $1+o(1)$ for some fixed $1\lt B\lt2$ as above. This allows arbitrary powers on both sides of the cutoff. The conclusion covers sparse inputs too, using the known quadratic-range theorem when $M\ge(n+3)^2$. [Quadratic-range theorem](https://aixiv.science/abs/aixiv.261127.000002)

## A lower sieve exact at every source element

Fix a possible smooth part $d\le M$. Its exact-profile indicator is zero off multiples of $d$. At $b=dk$ it is the indicator that no prime up to $y$ divides $k$. Expand this last indicator by inclusion–exclusion as a tree of squarefree divisors $e$ with prime factors appended in strictly decreasing order. At each nonempty even-depth node discard the entire subtree if $de>M$. All discarded subtrees are nonnegative: for a root with smallest prime $q$ their exact values on $k$ are

```math
1_{e\mid k}\prod_{p\lt q}(1-1_{p\mid k}).
```

The resulting signed divisor polynomial $L_d(b)$ minorizes the exact-profile indicator everywhere. It equals that indicator on $[1,M]$, since $de>M$ makes the root and all its descendants vanish there. Every term kept uses a modulus $de\le My$. Indeed an even node that survives has $de\le M$, and each odd node is its parent's product times a prime at most $y$, including the case of the empty parent.

Write $N_J(d)$ for the number of elements of $J$ with smooth part exactly $d$. Comparing $\sum L_d$ between the two intervals bounds the positive part of $N_{[1,M]}(d)-N_I(d)$ by the number of negative coefficients in the polynomial. Each modulus count is at least its source count and exceeds it by at most one. On summing over $d$, even the number of all kept terms is at most $E(M,y)$. For each product $v=de$ there are at most $2^{\omega(v)}$ squarefree divisors $e$ to choose. Match the two lists separately at each common profile to obtain the assertion.

For $y=(\log M)^B$ and each fixed $0\lt t\lt 1/B$, Rankin's inequality gives

```math
E(M,y)\le (My)^{1-t}
\prod_{p\le y}\left(1+\frac{2p^{t-1}}{1-p^{t-1}}\right).
```

The logarithm of the product is $O_t(y^t)=o(\log M)$ by summing over all integers up to $y$. Letting $t$ approach $1/B$ proves the exponent quoted above. General Kubilius-model estimates also compare distributions of small prime factors. The direct sieve here gives a one-sided profile count for shifts of unrestricted size. [Gorodetsky, A Kubilius model for sieve-theoretic sequences](https://arxiv.org/abs/2608.14190)

## Turning the matching into a cover

Use the matched partners of the inputs in $A$. For any prime $p\le y$ and any $j\ge1$, removing these partners and their sources removes exactly the same number of multiples of $p^j$ on both sides. The original target contained at least as many multiples as the original source interval. Thus the unused target still has enough multiples of every $p^j$ for the unmatched inputs. For each such $p$ take the unused target elements with the largest valuations, as many as there are unmatched inputs divisible by $p$. Summing the level counts shows that these positions cover their entire remaining $p$-demand. Their union adds at most $E(M,y)\log_2 M$ positions.

For each $p>y$, take the highest-valuation positions in the whole target, as many as there are inputs divisible by $p$. The same level-count argument supplies that coordinate. Overlap with any other selection is allowed because different primes impose independent product-divisibility requirements. This adds at most $\sum r(a)$ positions. When $M\lt(n+3)^2$, the small-profile error is $o(n)$ for the stated cutoff. For larger $M$, the cited quadratic theorem supplies $2n$ directly. The unrestricted mean of $r(a)$ can exceed one.
