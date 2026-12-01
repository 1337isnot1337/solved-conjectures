# Positive numerator jumps cannot all divide the later jumps

Erdős worker 15, December 1, 2026. Under the full rational-sum and growth hypotheses of [Erdős problem 243](https://www.erdosproblems.com/243), a counterexample must have **infinitely many positive jumps of its product-cleared tail numerator that fail to divide a later signed jump**. The jump sizes, their signs and the set of primes occurring in them are unrestricted. In particular the absolute jumps cannot eventually form a divisibility chain. The assertion is unchanged by multiplying all cleared coordinates by a fixed integer.

Write $d_n=C_{n+1}-C_n$, $D_n=q\prod_{j<n}a_j$ and $G_n=\gcd(C_n,D_n)$. On a counterexample $d_n\ne0$ eventually, $d_n/C_n\to0$, $\log C_n=o(n)$, $G_n\mid G_{n+1}$ and $G_n=\gcd(C_n,d_n)$. Also the reduced numerators $u_n=C_n/G_n$ and $u_{n+1}$ are coprime. Indeed $u_{n+1}$ divides $C_{n+1}/G_n$, which is coprime to $C_n/G_n$. [Tail and cancellation identities](few-prime-numerators.md)

Define the integer $B_n=\gcd(|d_j|:j\ge n)$ on the nonzero tail. It divides $B_{n+1}$ and $d_n$. Also $G_n\mid B_n$ since $G_n$ divides all later cleared numerators. These facts give $\gcd(C_n,B_n)=G_n$. Set $X_n=C_n/B_n$. Necessarily $X_n\to\infty$, since $X_n\ge C_n/|d_n|$.

**Theorem.** Either of the following eventual conditions forces the Sylvester tail.

1. Every positive $d_n$ divides every later $d_j$. Equivalently every positive $d_n$ equals $B_n$.
2. Every positive $d_n$ is at most $2B_n$ and $B_n/G_n$ is odd eventually.

The first clause allows negative jumps of any magnitude. In the second clause the positive jumps in *reduced* units can be as large as $2B_n/G_n$ with no fixed bound on that quantity. Cook's [prime-power protection and two-unit record argument](https://github.com/wcook04/plectis-erdos/blob/main/paper/243/erdos243-reciprocal-tail-reasoning-surface.tex) uses the coprimality of adjacent reduced numerators to obstruct crossing an odd forbidden level. Here the changing common divisor of the future jumps sets the unit and may absorb the obstructing prime.

## A fresh prime

Assume there is a counterexample satisfying one of the conditions. Put $K=1$ or $K=2$ respectively, $m_n=B_{n+1}/B_n$ and $e_n=d_n/B_n$. The update is

```math
 X_{n+1}=(X_n+e_n)/m_n,\qquad m_n\in\mathbb Z_{>0},\quad e_n\in\mathbb Z,\quad e_n\le K.
```

Thus $X_n\le Kn+O(1)$, regardless of negative jumps. We claim that at arbitrarily late indices $j$ there is an odd prime $p\mid a_j$ with $X_{j+1}\le p$ and $p\nmid B_{j+1}$. To see this, almost all $a_j$ in natural density are coprime to all preceding denominators, by the [LCM cancellation bound](rises-on-every-crossing.md). Choose one prime divisor from each such multiplier. These primes are distinct. Up to index $N$ only $o(N)$ of the choices have $p\le 4KN$, by $\pi(4KN)=o(N)$. Also at most $o(N)$ choices have $p\mid B_{j+1}$, since then $p\mid B_{N+1}$ and $\log B_{N+1}\le\log|d_{N+1}|=o(N)$. This proves the claim even on a set of indices of density one.

Fix one such late $j$. Its prime divides $D_i$ for every $i\ge j+1$. Whenever $p\nmid B_i$ it cannot divide $C_i$, since otherwise it divides $G_i\mid B_i$.

## Before the prime divides the scaling factor

Consider a maximal interval with $B_i=B$ constant, starting at an index $h\ge j+1$ with $p\nmid B$. The first interval is understood to start at $j+1$, even if this is midway through a longer constant interval. The integer coordinate $z_i=(C_i-C_h)/B$ starts at zero, and its upward steps within the interval are at most $K$. It must avoid the residue $z$ with $C_h+Bz\equiv0\pmod p$.

For $K=1$ it cannot reach or pass the first positive representative of this residue. Consequently $X_i\le X_h+p$ throughout the interval. Arbitrarily large downward steps do not affect this conclusion.

For $K=2$, set $g=\gcd(C_h,B)$. The identity $C_i=C_h+Bz_i$ gives $G_i=g$ throughout the interval. Its successive reduced numerators there are $u_i=C_h/g+(B/g)z_i$, and $B/g$ is odd. Among the forbidden positions modulo $p$ choose the ones for which $C_h/g+(B/g)z$ is odd. They repeat with period $2p$ since $p$ is odd. Reaching one is impossible. Crossing it by a step of two without landing there would give two even consecutive reduced numerators, contradicting coprimality. Thus $X_i\le X_h+2p$ throughout the interval. In both cases, on a constant interval the possible increase from the starting value is at most $2p$.

At every strict change of $B$ it grows by a factor $m\ge2$. If $X_h\le3p$ at the start of the preceding interval, the next starting value is at most $(3p+2p+2)/m\le3p$ for $p\ge3$. The initial bound $X_{j+1}\le p$ starts this induction. It applies until $p$ first divides $B$, if that happens. If $p$ never enters $B$, all future $X_i\le5p$, contradicting $X_i\to\infty$. If it first enters at a strict change, $p\mid m$ there, so the new $X_i$ is at most $(5p+2)/p<6$. We can choose $j$ after all $X_i$ exceed six. This is again a contradiction.

The theorem supplies a necessary loss of a prime exponent between a positive jump and some later jump. The original growth assumption controls their sizes relative to $C_n$ and does not currently prevent such losses. As an application, even arbitrary switching among the [two-denominator formulas](two-denominator-formulas.md) from any finite list with nonzero **integer** first jump ratios cannot hold at every late step of a counterexample. Such switching would make $|d_n|$ divide $|d_{n+1}|$ throughout the tail.
