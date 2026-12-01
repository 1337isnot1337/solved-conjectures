# Missing targets carry a positive fraction of the total divisor weight

For $h(n)=n+\tau(n)$ there is an absolute $\kappa>0$ such that, for all sufficiently large $X$,

```math
 \sum_{\substack{X\le m\lt2X\\ m\notin h(\mathbb N)}}\tau(m)\ge \kappa X\log X .
```

Consequently the number $R(X)$ of coalescence components represented at or below $X$ satisfies $R(X)\le(1-\kappa/2)\log X$ for all large $X$, after decreasing $\kappa$ if necessary. The least representatives of infinitely many distinct components, if they exist, must therefore grow at an exponential rate with base strictly larger than $e$. Li obtained $R(X)\le\log X+2\gamma+o(1)$. The preceding unweighted count gives a saving of lower order than $\log X$. [Li, Theorem 3.4 and Corollary 3.7](https://arxiv.org/abs/2606.17926) · [Unweighted modulo-three surplus](mergers-modulo-three.md)

Put $I=[X,2X)$ and $L=\log X$. Write $c>0$ for the constant in the modulo-three surplus, so that $`\#\{n\in I:3\nmid h(n)\}=(2/3-c+o(1))X`$. We construct a weight $w(m)\le\tau(m)$ for which the same shortage of inputs persists.

## A family of small divisors

Fix a small $\eta>0$, then choose a large integer $P>3$. Put $Q=X^{1/220}$. Take the family $\mathcal D$ of squarefree $d\le Q$ whose primes all exceed $P$ and for which $\varphi(d)/d\ge1-\eta$. It contains 1 and all divisors of its members. Write

```math
 M=\sum_{d\in\mathcal D}1/d,\qquad W(m)=\sum_{d\in\mathcal D,\ d\mid m}1,\qquad w(m)=\min(W(m),L^6).
```

For all sufficiently large fixed $P$ in terms of $\eta$ one has $M\gg_{P,\eta}\log X$. Indeed the squarefree integers with all primes above $P$ have density $a_P=\prod_{p\le P}(1-1/p)\prod_{p>P}(1-1/p^2)\gg1/\log(2P)$, by the elementary squarefree sieve and Mertens' product estimate. Partial summation gives harmonic mass $(a_P+o(1))\log Q$. Integers in this family violating the totient restriction have $\sum_{p\mid d}1/p>\eta$. Their harmonic mass is at most $\eta^{-1}(1+\log Q)\sum_{p>P}p^{-2}\ll (1+\log Q)/(\eta P)$, which discards less than half the mass for sufficiently large fixed $P$.

All $d\in\mathcal D$ are coprime to 3. Counting multiples of $d$ outside the multiples of 3 shows that $\sum_{m\in I,\ 3\nmid m}W(m)=(2/3)XM+O(Q)$. Capping at $L^6$ loses at most $L^{-6}\sum_{m\in I}\tau(m)^2\ll XL^{-3}$ by the classical divisor second-moment upper bound. Thus these target slots have total capped weight $(2/3+o(1))XM$.

## Distribution for a fixed divisor count

For $1\le k\le L^{12}$ let $A_k(n)$ be the indicator of $\tau(n)=k$. Use either $b_k(n)=A_k(n)$ or $b_k(n)=A_k(n)\mathbf{1}_{3\nmid n+k}$. Uniformly in $k$ and for either choice, one has

```math
 \sum_{\substack{e\le Q\\(e,3k)=1}}
 \left|\sum_{\substack{n\in I\\n\equiv-k\bmod e}}b_k(n)
 -\frac{1}{\varphi(e)}\sum_{\substack{n\in I\\(n,e)=1}}b_k(n)\right|
 \ll X L^{-40}.
```

Use Fouvry and Tenenbaum's Theorem 1.5 with their inner modulus bound equal to 1, outer bound $R=Q$, distribution error exponent $A=40$, and, for instance, $\varepsilon=1/1000$. In (1.18) the absolute value then applies to the individual error for each outer modulus. Our exponent $1/220$ is below $1/105-\varepsilon$. Apply the theorem at both endpoints of $I$, allowing an endpoint term $O(Q)$ if necessary. To detect $\tau(n)=k$, average $(\tau(n)/k)^{it}$ over $-T\le t\le T$ and let $T\to\infty$. For finite $X$ this tends to the exact indicator, and the theorem is uniform in $t$. Indeed $n\mapsto\tau(n)^{it}$ has absolute value 1, is multiplicative and takes the constant value $2^{it}$ on primes. It belongs to their class $\mathcal F(1,1)$. [Fouvry and Tenenbaum, Definitions 1.1, (1.15)–(1.16) and Theorem 1.5](https://arxiv.org/abs/2004.04766)

For the restriction $3\nmid n+k$ when $3\nmid k$, every function of the residue of $n$ modulo 3 is a bounded linear combination of the constant function and the two Dirichlet characters modulo 3. The corresponding twists are in $\mathcal F(3,1)$, with $(-k,3)=1$, and all moduli being counted are coprime to 3. When $3\mid k$ the restriction is simply $3\nmid n$. The twist by the principal character modulo 3 belongs also to $\mathcal F(1,1)$: its single exceptional prime 3 is isolated in the interval $(2,4]$, followed by successive dyadic intervals. This uses $D=1$ for that case, as the theorem requires the shift coprime to its parameter $D$.

## Moduli sharing factors with the jump

Let $s_P(k)$ be the number of distinct prime factors of $k$ above $P$. Uniformly in $X$,

```math
 \sum_{n\in I}\left(2^{s_P(\tau(n))}-1\right)\le \rho_P X,
 \qquad \rho_P\longrightarrow 0\quad(P\longrightarrow\infty).
```

Indeed $2^{s_P(\tau(n))}\le\prod_{p^a\parallel n}2^{s_P(a+1)}$. A factor is 1 for $a<P$, and at most $a+1$ always. Majorize this product by $\sum_{d\mid n}v(d)$ with $v$ multiplicative, $v(1)=1$, $v(p^a)=a+1$ for $a\ge P$, and $v(p^a)=0$ for $1\le a<P$. Summing over $n\le2X$ and omitting $d=1$ gives the asserted bound with $\rho_P=2(\prod_p(1+\sum_{a\ge P}(a+1)p^{-a})-1)$. The product tends to 1 by absolute convergence, for example by domination with its convergent value at $P=3$.

## Charging incoming weight

We bound the total of $w(h(n))$ over inputs in $I$ sending to nonmultiples of 3. Those with $\tau(n)>L^{12}$ contribute $O(XL^{-5})$, by $w\le L^6$ and $\sum_{n\in I}\tau(n)\ll XL$. For the others set $k=\tau(n)$ and bound the capped weight above by $W(n+k)$.

For each $k$, the divisors $d\in\mathcal D$ with $(d,k)=1$ contribute, by the distribution estimate, at most

```math
 \frac{M}{1-\eta}\sum_{n\in I} A_k(n)\mathbf{1}_{3\nmid n+k}+O(XL^{-40}).
```

Here the principal term only increases if the restriction $(n,d)=1$ is dropped, since the sequence being counted is nonnegative. For $(d,k)>1$ put $g=(d,k)$ and $e=d/g$. Squarefreeness gives $(e,k)=1$, and $e\in\mathcal D$. There are at most $2^{s_P(k)}-1$ possible nontrivial $g$. For each, retain just $e\mid n+k$ and drop the condition at 3. The same distribution estimate gives an upper bound $M\sum_{n\in I}A_k(n)/(1-\eta)+O(XL^{-40})$ per $g$. The total error after summing over $k\le L^{12}$ is $O(XL^{-16})$, since $2^{s_P(k)}\le k$. Combining yields

```math
 \sum_{\substack{n\in I\\3\nmid h(n)}} w(h(n))
 \le \frac{XM}{1-\eta}\left(\frac23-c+\rho_P+o(1)\right).
```

Choose $\eta$ small in terms of $c$, then fixed $P$ sufficiently large that the coefficient is below $2/3-c/2$ for large $X$. Any additional inputs below $I$ reaching $I$ are within $X^{o(1)}$ of its left endpoint by the maximal divisor bound. Their capped weight is $X^{o(1)}$. Each target in the image receives at least its own weight in the incoming count. Subtracting from the weight of all nonmultiples of three gives a missing weight $\gg XM\gg X\log X$. Since $w\le\tau$, the theorem follows.

Finally disjoint representatives from below $X$ require at least $R(X)(X-X^{o(1)})$ of jump length inside $I$, by telescoping each trajectory. Vertices without a predecessor are unavailable, with at most the single initial vertex $X$ as an exception. Subtract the missing weight from $\sum_{n\in I}\tau(n)=X\log X+O(X)$ to obtain the stated component bound. The estimate allows an unbounded number of components. Controlling successive generations of ancestors, or proving an eventual meeting for an arbitrary chosen pair, remains open.
