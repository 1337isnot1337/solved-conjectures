# The last change of residue before an old square arrival

Let $h(n)=n+\tau(n)$ and fix $0<t<1$. For $Y\lt s\le2Y$, put $L=\log Y$, $\ell=\log L$, $Q=2^{\lfloor t\ell\rfloor}$ and $I(t)=1-t+t\log t$. Choose $0\le\beta<I(t)$ and $H=\lfloor Q L^\beta\rfloor$. Apart from $O_{t,\beta,\epsilon}(Y L^{\beta-I(t)+\epsilon})$ roots for each fixed $\epsilon>0$, the following holds:

> Every edge landing in $[s^2-H,s^2]$ at an integer congruent to $s^2$ modulo $Q$ starts at an integer in that same class.

In particular, on **every** path from below $(s-1)^2$ to a remaining $s^2$, take the last vertex strictly below $s^2-H$. That vertex and every subsequent vertex up to the square all have the square's residue modulo $Q$. The uninterrupted final portion spans at least $H$ in height. An individual edge may cover much of that distance. The statement holds for odd roots as well as even roots. For even roots a separate argument gives a longer final run in the fixed class of multiples of four. [Even-square terminal runs](old-even-square-arrivals.md) · [Li's old-square gate, §12](https://arxiv.org/abs/2606.17926)

## Controlling edges that start far below the square

Write a candidate target as $s^2-k$ with $0\le k\le H$ and $Q\mid k$. Its source is $s^2-j$ with $j>k$, so a necessary condition is $\tau(s^2-j)=j-k$. A source in a different residue class requires $Q\nmid\tau(s^2-j)$.

Choose a sufficiently large constant $D$, fixed independently of $Y$, and put $J=L^D$. By the maximal divisor bound all such $j$ are below $2Y$ for large $Y$. In fact the source is at most $4Y^2$ and $j\le H+\max_{n\le4Y^2}\tau(n)$. For $j>J$ the jump must be at least $j/2$. Li's shifted-square third moment yields, uniformly for $j\le2Y$,

```math
 \frac1Y\sum_{Y\lt s\le2Y}\tau(s^2-j)^3
 \ll L^{C_1}\prod_{p\mid2j}(1+1/p)^{C_2}
 \ll L^{C_1}j^{1/2}
```

with absolute constants. Both reducible and irreducible shifts are covered. Summing the Markov bound for $j>J$ costs $O(L^{C_1}J^{-3/2})$ in exceptional proportion, which is $O(L^{-10})$ on increasing $D$. This bound covers all targets at once. [Li, Lemma 8.21](https://arxiv.org/abs/2606.17926)

## The possible short final jumps

Outside a further $O(YL^{-10})$ roots, every divisor count at $s^2-j$, $1\le j\le J$, has prime factors at most $m+1$, where $m=\lceil C_D\ell\rceil$. Indeed a prime exponent at least $m$ would force $s^2\equiv j\pmod{p^m}$. This congruence has at most $4\sqrt j$ roots modulo $p^m$ by the elementary valuation count, including $p=2$. Summing over $j\le J$ and $p\le(4Y^2)^{1/m}$ bounds the exceptional count by

```math
 O\big(J^{3/2}(Y2^{-m}+(4Y^2)^{1/m})\big).
```

Choose $C_D$ sufficiently large. The count now follows from $\tau(n)=\prod_{p^e\parallel n}(e+1)$. The set $S$ of $(m+1)$-smooth integers at most $J$ has $|S|=L^{o(1)}$. For instance use Rankin's bound with exponent $1/\log(m+1)$: the logarithm of its upper bound is $O_D(\ell/\log\ell)$, by separating the Euler product at $\sqrt{m+1}$. [Smooth increment estimate](orbit-normal-order.md) · [Quadratic prime-power root count](square-neighbor-delay.md)

For any fixed $D$ and all $1\le j\le L^D$, uniformly as $Y\to\infty$,

```math
 \mathbb P_{Y\lt s\le2Y}\big(Q\nmid\tau(s^2-j)\big)
 \ll_{t,D,\epsilon} L^{-I(t)+\epsilon}.
```

Here are details of the exponent and the square shifts. Fix $\delta>0$ small. Count primes $\exp(L^\delta)<p\le Y^{1/\ell^2}$ dividing $s^2-j$ exactly once. These primes exceed $2j$. Their independent-model mean is at least $(1-\delta)\ell-O_D(\log\ell)$. For nonsquare $j$, the root count is $1+\chi_j(p)$ for a nonprincipal quadratic character of conductor at most $4j$. Siegel–Walfisz and partial summation apply uniformly above the lower cutoff, giving a bounded contribution from its reciprocal-prime sum. For square $j$ the root count is exactly 2 and the mean is larger. In both cases lifting a simple root to exact exponent one supplies the factor $1-1/p$ in its probability.

If $N$ denotes the number of counted primes, then the even Bonferroni truncation through $2\lceil C\ell\rceil$ gives $\mathbb E t^N\le\exp(-(1-t)\mathbb E_{\rm ind}N)+O(L^{-10})$ with $C$ large. Each fixed collection of $i$ primes in a factorial moment is compared to independent residues modulo their squares. Summed through this degree, the normalized error is $Y^{-1+o(1)}$ since $i=O(\ell)$ and the primes are at most $Y^{1/\ell^2}$. Adjacent truncations in the independent model differ by at most $(O(\ell))^{2\lceil C\ell\rceil+1}/(2\lceil C\ell\rceil+1)!$. Since $v_2(\tau(s^2-j))\ge N$, multiply the bound by $t^{-t\ell}$. The main exponent is at most $-(1-t)(1-\delta)-t\log t+o(1)$. Taking $\delta$ sufficiently small gives the claim, with the truncation error negligible. [One-offset counting argument](distinct-square-crossings.md)

Each edge with $j\le J$ now has $j=k+d$, where $d\in S$ and $Q\mid k$, $0\le k\le H$. There are at most $(1+H/Q)|S|=L^{\beta+o(1)}$ offsets to check. A union bound with the one-offset estimate, budgeting half the desired $\epsilon$ for each loss, proves the theorem. On an old arrival one can trace predecessors backward from the square until the first source below the band. The asserted edge property applies at each target and proves the conclusion for the entire terminal portion.

**Limit.** The estimate controls where a path may last enter the required residue. It allows an arbitrarily old path already in that residue to arrive. Showing that prescribed paths reach such squares, or proving that a particular path avoids them forever, remains open.
