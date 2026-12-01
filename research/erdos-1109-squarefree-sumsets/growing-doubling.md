# A restriction on polynomial-size candidates

**Partial theorem.** Let $A\subseteq[1,N]$ have squarefree sums, write $m=|A|\ge1$, $K=|A+A|/m$, and $k=\log(2K)$. Then
```math
 \log(2m)\ll k^3\big(k+1+\log\log(3N)\big).
```
Consequently, for each fixed $\gamma>0$, any example with $m\ge N^\gamma$ has $K\ge\exp(c_\gamma(\log N)^{1/4})$ for large $N$. Its normalized additive energy satisfies
```math
 \frac{E(A)}{m^3}\le \exp\big(-c'_\gamma(\log N)^{1/4}\big).
```
Here $E(A)$ counts ordered quadruples with equal pair sums. The quarter power uses Yumou Fei's November 2026 preprint. A separate deduction below uses the published Sanders theorem and gives a seventh power root in both consequences. Neither estimate bounds the cardinality of a dispersed set by itself. [Fei, Corollary 1.9](https://arxiv.org/abs/2611.38354) · [Sanders, Theorem 1.1](https://arxiv.org/abs/1011.0107)

## An upper bound on progressions in the difference of two sumsets

Write $tA$ for a sum of $t$ copies of $A$. Suppose $P\subseteq 2A-2A$ is a progression of $H$ distinct integers. Since $A-P\subseteq3A-2A$ has cardinality at most $K^5m$, averaging its $mH$ representations gives a translate of $P$ with at least $H/K^5$ marks from $A$. This step uses the integer representatives in the original problem. [Plünnecke–Ruzsa inequality](https://arxiv.org/abs/1101.3507)

Choose $Q=\lceil C((2K)^{10}+\log(3N))\rceil$ with a sufficiently large absolute $C$. For $H\ge2$ the step $d$ of $P$ satisfies $0<|d|\le4N$. Among primes in $(Q,2Q]$, at most $\log(4N)/\log Q$ divide $d$. By the prime number theorem the number $J$ of the remaining primes satisfies $J\gg Q/\log Q$ and $J\ge2K^5$ by increasing $C$. Let $B$ consist of the marked indices. For each retained $p$ the nonzero frequencies with denominator $p^2$ have total squared Fourier magnitude at least $|B|^2$, by the [opposite-residue calculation](bounded-doubling.md). Across the primes these fractions, including the ones reducing to denominator $p$, are distinct and spaced by at least $(2Q)^{-4}$ on the circle. The ordinary additive large sieve gives
```math
 J|B|^2\le (H+16Q^4)|B|.
```
Using $|B|\ge H/K^5$ shows $H\le16Q^4$. This also holds for progressions of length one. Set $H_0=16Q^4+1$. Thus
```math
 2A-2A\text{ contains no progression of }H_0\text{ distinct terms},
 \qquad \log H_0\ll k+1+\log\log(3N).
```
[Classical additive large sieve](https://doi.org/10.1112/S0025579300004708)

## Forcing a progression in an integer model

Choose a prime $q$ strictly between $2|8A-8A|$ and $4|8A-8A|$ (the singleton case can be handled directly). Then $m\le q\le4K^{16}m$. Ruzsa's modeling lemma gives $A'\subseteq A$ with at least $m/8$ elements and a Freiman 8-isomorphism onto $S\subseteq\mathbb Z/q\mathbb Z$. This bijection and its inverse preserve equal sums of eight elements. The density of $S$ is at least $1/(32K^{16})$. [Ruzsa’s modeling lemma, proof and modulus choice](https://ecroot.math.gatech.edu/8803/ruzsa_lemma.pdf)

Fei's Corollary 1.9 places a Bohr set inside $2S-2S$ with rank $r\ll k^3$ and radius $\rho\gg k^{-3}$. Its characters satisfy $|\chi(x)-1|\le\rho$. Shrink the radius to at most one and add the trivial character if necessary to ensure $r\ge1$. Put $D=\lceil 8\pi H_0/\rho\rceil$. If $q>D^r$, place the $q$ vectors of character arguments (in turns) into $D^r$ equal boxes of side $1/D$ in the $r$-torus. Two land in the same box. Their difference $t$ is nonzero, and for $0\le j<H_0$ every character satisfies $|\chi(jt)-1|\le2\pi j/D\le\rho$. Thus $0,t,\ldots,(H_0-1)t$ are distinct elements of $2S-2S$ because $q$ is prime and $q>H_0$. [Fei, Definition 2.12 and Corollary 1.9](https://arxiv.org/abs/2611.38354)

To lift these terms, represent each as two elements of $S$ minus two elements of $S$ and apply the inverse bijection termwise. Two representations of one term give an equality of four-term sums, respected in both directions by padding to eight terms. This defines an injection into $2A'-2A'$. A relation $x+y=z+w$ between four differences expands to an equality of eight-term sums, so its lifted values obey the same relation. In particular the lifted sequence has vanishing second differences and distinct terms. It would give a forbidden integer progression of length $H_0$. It follows that $q\le D^r$. Taking logarithms and using $\log(1/\rho)\ll1+\log(2k)$ yields the first displayed inequality.

If $m\ge N^\gamma$ and $k\le1+\log\log(3N)$, that inequality fails for sufficiently large $N$. Otherwise its right side is $O(k^4)$. This proves the doubling lower bound.

## Energy and the published fallback

Set $s=m^3/E(A)$. The quantitative Balog–Szemerédi–Gowers theorem of Reiher and Schoen supplies $A'\subseteq A$ with $|A'|\gg m/\sqrt{s}$ and $|A'-A'|\ll s^4|A'|$. Plünnecke–Ruzsa applied with summand $-A'$ gives $|A'+A'|\ll s^8|A'|$. If $s\ge N^{\gamma/2}$ the asserted energy bound already holds. Otherwise $|A'|\gg N^{3\gamma/4}$, so the doubling bound applied to $A'$ with exponent $\gamma/2$ gives $\log(2s)\gg_\gamma(\log N)^{1/4}$. [Reiher–Schoen, Theorem 1.2](https://arxiv.org/abs/2308.10245)

Independently, Sanders's Theorem 1.1 applied to $A,A$ in the integers supplies a proper progression in $2A-2A$ of rank $O(k^6)$ and size at least $m\exp(-O(k^6\log(2+2k)))$. The subgroup part is trivial in the integers. Each coordinate line has fewer than $H_0$ elements, so the volume is at most $H_0^{O(k^6)}$. This proves $\log(2m)\ll k^6(k+1+\log\log(3N))$. The same implications give the exponents $1/7$ in the doubling and energy bounds without using Fei's preprint. [Published Sanders theorem](https://msp.org/apde/2012/5-3/apde-v5-n3-p05-s.pdf)
