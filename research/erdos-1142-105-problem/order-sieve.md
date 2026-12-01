# A multiplicative-order sieve for the 105 problem

**Partial counting theorem.** Let $E$ be the integers greater than 2 satisfying the all-prime condition. Put $\delta=0.677$. All logarithms below are natural. As $X$ tends to infinity,

```math
\#(E\cap[1,X])\le X\exp\left[-(\delta/2-o(1))
    \frac{\log X\,\log\log\log X}{\log\log X}\right].
```

There is also a local bound. For fixed $0<\beta<1$, let $H$ be an integer with $\log H=(\log X)^{\beta+o(1)}$. Uniformly over intervals $I$ of $H$ consecutive integers inside $[X,2X]$,

```math
\#(E\cap I)\le H^{1-\delta(1-\beta)/2+o(1)}.
```

The constants here use the positive-proportion multiplicative order theorem of Kurlberg and Pomerance, Lemma 20 with base 2. The other input is Montgomery's large sieve as stated in Elsholtz, Lemma 1. Elsholtz's general prime-pattern theorem has coefficient one quarter. We make no priority claim about the best published constant for the special pattern. [Kurlberg–Pomerance](https://arxiv.org/pdf/math/0405120) · [Elsholtz](https://www.math.tugraz.at/~elsholtz/WWW/papers/papers07ktuplelogN.pdf)

## Choice of sieve primes

Take $K=\lfloor\log X/(2\log 2)\rfloor$. For $n\in[X,2X]$ every difference with exponent from 1 to $K$ is at least $X-\sqrt X$. Hence a prime $p$ of size polynomial in $K$ dividing any of those differences is a proper divisor, for all sufficiently large $X$.

Fix real numbers $1/\delta<a<b$. Use the primes in the interval from $K^a$ to $K^b$ for which the order of 2 modulo $p$ exceeds $p^\delta$. Call this set $P$. The first $K$ positive powers of 2 occupy $K$ distinct classes at each such prime, because $a\delta>1$. There is a constant $c=c(a,b)>0$ for which

```math
\sum_{p\in P}\frac1p\ge c.
```

Indeed, write $G(t)$ for the counting function of the good primes. The order theorem gives $G(t)\gg t/\log t$ for all sufficiently large $t$. Partial summation on the indicated interval gives an integral bounded below by a constant times $\log(b/a)$, with a negative endpoint term of size $O(1/\log K)$ by the prime number theorem. Using an interval of fixed multiplicative width about a single prime scale would lose this constant reciprocal mass.

## Squarefree products in the large sieve

Each candidate avoids the indicated $K$ classes. Translate the interval of $H$ consecutive integers to $[1,H]$; the numbers of excluded classes stay the same. Montgomery's sieve gives at most $2H/L$ survivors, where $L$ sums over squarefree integers up to $\sqrt H$ the product of local factors $\nu_p/(p-\nu_p)$, with $\nu_p=K$ on $P$ and zero elsewhere.

Put $m=\lfloor\log H/(2b\log K)\rfloor$. A product of $m$ different primes in $P$ is at most $\sqrt H$. Use the smaller weights $w_p=K/p$ and write $S=\sum w_p\ge cK$. In both ranges under consideration $m=O(K/\log K)$, while the maximum weight is at most $K^{1-a}$. At every step in forming an ordered tuple of distinct primes the discarded weight is at most $m K^{1-a}=o(S)$. Thus

```math
L\ge \frac{(S/2)^m}{m!}\ge\left(\frac{cK}{2m}\right)^m .
```

For $H$ comparable to $X$, the logarithm of the last bound is at least

```math
\left(\frac1{2b}-o(1)\right)
\frac{\log H\,\log\log K}{\log K}.
```

For the local range $\log H=K^{\beta+o(1)}$, the logarithm is at least $((1-\beta)/(2b)-o(1))\log H$. In each case take any fixed $b>1/\delta$, choosing $a$ strictly in between. Letting $b$ decrease to $1/\delta$ proves the stated asymptotic coefficients. The estimates are uniform in the left endpoint at fixed scales.

To pass from dyadic blocks to $[1,X]$, discard $[1,\sqrt X]$ at cost at most $\sqrt X$. For the remaining blocks, those below $`X\exp(-2\log X\,\log\log\log X/\log\log X)`$ together contribute at most that endpoint. On larger blocks the logarithm of the scale is $(1-o(1))\log X$ uniformly, so the same exponential saving applies; the sum of their lengths is $O(X)$.

## Limitation

The large sieve counts integers satisfying the congruence restrictions. Its upper bound grows with the interval length in both ranges. It supplies no bound for the last possible exception. In particular, density zero and sparse local counts leave the pointwise conjecture open.
