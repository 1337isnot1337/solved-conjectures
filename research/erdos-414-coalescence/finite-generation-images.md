# How much a set of starts can shrink in successive generations

Let $h(n)=n+\tau(n)$, $I=[X,2X)$ and $\ell=\log\log X$. There is an absolute constant $C$ such that for all sufficiently large $X$ and every finite set $A$ of positive integers,

```math
 \frac{\#\{n\in I:h(n)\in A\}}{X}
 \le C\left(\max\left\{\frac{|A|}{X},\frac1\ell\right\}\right)^{1/7}.
```

In particular, the inverse image of a set of asymptotic density zero has density zero. Every fixed forward iterate of a set of positive lower density has positive lower density. The latter assertion applies also to the set of *distinct targets* of one-step mergers. The proof counts pairs of inputs with the same successor after excluding a small fraction of inputs with atypical factorizations.

## Two simultaneous divisor counts

For any integer $n$, write $n=uv$ where $u$ is the product of the full prime powers in $n$ with exponent at least two. The integer $v$ is squarefree and coprime to $u$, so $h(n)-n=\tau(u)2^i$ where $i=\omega(n)-\omega(u)$. Here $\omega$ counts distinct prime factors. Put $b=\max(|A|/X,1/\ell)$ and assume $b\le1$, the remaining case being immediate. Choose $B=\max(2,\lceil b^{-2/7}\rceil)$ and $M=b^{-1/14}$. Retain inputs with $u\le B$ and $|\omega(n)-\ell|\le M\sqrt\ell$. At most

```math
 O\bigl(XB^{-1/2}+XM^{-2}\bigr)
```

inputs are discarded. In fact every squarefull $u$ is of the form $a^2d^3$ with $d$ squarefree, so there are $O(\sqrt z)$ squarefull numbers up to $z$ and the tail of their reciprocal sum is $O(B^{-1/2})$. Count multiples up to $2X$ to use this bound. The other estimate follows from the classical Turán bound $\sum_{n\le2X}(\omega(n)-\ell)^2\ll X\ell$.

Let $F(y)$ count retained inputs with successor $y$. We claim

```math
 \sum_y F(y)^2\ll X B^2 M^2
```

with an absolute constant. The diagonal contributes $O(X)$. For an ordered pair of distinct inputs, fix their squarefull parts $u,u'\le B$, and put $t=\tau(u),\ s=\tau(u')$. Their jumps are $a=t2^i$ and $a'=s2^j$ with $a\ne a'$. Since $B\ll\ell^{2/7}$ and $1\le M\le\ell^{1/14}$, both exponents lie in one interval of length $K\asymp M\sqrt\ell$ centered at $\ell$, after enlarging an absolute constant to absorb $\omega(u),\omega(u')\le\log B/\log2$. In particular $a,a'\le(\log X)^2$ for all large $X$.

At a common successor $y$, the two polynomial values $y-a$ and $y-a'$ must have exactly $i+\omega(u)$ and $j+\omega(u')$ prime factors, respectively. Tenenbaum's joint local upper bound gives at most

```math
 \frac{C_1 X}{\ell}\prod_{p\mid a-a'}(1+C_2/p)
```

such $y$, with absolute $C_1,C_2$. To check uniformity, both linear forms are monic, have one root per prime, and their product has discriminant $(a-a')^2$. At primes dividing the discriminant the product has one root. There is no fixed prime divisor of the product: the shifts are both even, and two roots cannot cover a prime greater than 2. The coefficients are at most a fixed power of $\log X$. Both required counts are between 1 and $2\log\log X$ for all sufficiently large $X$. In Theorem 1 each Poisson factor is $O(1/\sqrt\ell)$ by Stirling's formula; the prime-root Mertens constants are absolute. Two dyadic intervals cover the possible successors near $[X,2X]$. In the display above and below a prime divisor of a signed difference means a prime divisor of its absolute value. [Tenenbaum, Theorem 1, author's corrected text](https://tenenb.perso.math.cnrs.fr/PPP/omegas-conjoints.pdf)

## Averaging the contribution of prime divisors of the difference

For fixed positive $t,s\le B$, the sum of the product in the preceding bound over the $O(K^2)$ possible pairs $i,j$, omitting equal jumps, is $O(BK^2)$. Here are the details. The primes dividing $2ts$ contribute a factor $O(B)$, since for fixed $C_2$ one has $\prod_{p\mid m}(1+C_2/p)\ll m^{1/2}$ and $2ts\le2B^2$. If $i\ge j$, the other primes divide $t2^v-s$ for $v=i-j\le K$; interchange $t,s$ for the opposite ordering. Each difference of exponents occurs $O(K)$ times.

Expand the product over the other primes using squarefree $d$ with coefficient $C_2^{\omega(d)}/d$. For each odd $d$ coprime to $ts$, the divisibility $d\mid t2^v-s$ restricts $v$ to at most one class modulo the multiplicative order $o_d$ of 2, with $o_1=1$. The count is at most $K/o_d+1$ on an integer interval of length $K$, up to an absolute endpoint constant. The sum of the terms with $K/o_d$ is $O(K)$ because

```math
 \sum_{d\text{ odd, squarefree}}\frac{C_2^{\omega(d)}}{d\,o_d}<\infty.
```

Indeed, if $o_d\le z$, every prime of $d$ divides $\prod_{1\le v\le z}(2^v-1)$, whose logarithm is $O(z^2)$. For any integer $N\ge2$, $\prod_{p\mid N}(1+C_2/p)\ll(\log\log(3N))^{C_3}$ for an absolute $C_3$ depending only on $C_2$. This follows from Mertens' bound up to $\log(3N)$ and the trivial bound for the remaining prime divisors. Thus the sum of $C_2^{\omega(d)}/d$ with $o_d\le z$ is $O((\log(2z))^{C_3})$. Summation over dyadic order ranges proves convergence.

For the terms with coefficient 1 instead of $K/o_d$, use the product of the absolute values of all the *nonzero* integers $t2^v-s$, $0\le v\le K$. Its logarithm is $O(K^2+K\log(2B))=O(K^2)$ uniformly here. The same prime-divisor estimate bounds this part by $O((\log(2K))^{C_3})=O(K)$. A product equal to 1 contributes only $d=1$. This proves the claimed average. There are $O(B)$ ordered choices of $u,u'$, since each is squarefull and at most $B$. Multiplying by $X/\ell$ proves the bound on $\sum F^2$, using $K^2\ll M^2\ell$.

Cauchy–Schwarz now bounds the retained inputs over $A$ by $O(XBM\sqrt b)$. After adding the discarded inputs, the proportion is $O(BM\sqrt b+B^{-1/2}+M^{-2})=O(b^{1/7})$, as required.

## Consequences after several generations

If $A$ has density zero, apply the theorem to its intersection with $[X,3X]$, which contains every possible successor from $I$ for large $X$. For growth in the other direction, a subset of $I$ of size $aX$ must have at least $(a/C)^7X$ distinct successors whenever $(a/C)^7>1/\ell$. To obtain the assertion for a set of positive lower natural density, apply the theorem on a fixed finite number of dyadic intervals covering $[\varepsilon X,X]$ with $\varepsilon$ smaller than half its lower density. At least one interval then contains a fixed positive fraction of inputs. Its image lies below $X+X^{o(1)}$ and the boundary costs $o(X)$ positions. This argument can be iterated any fixed number of times.

In particular there are $\gg X$ distinct targets of immediate mergers in $[X,3X/2]$. The [modulo-three surplus](mergers-modulo-three.md) supplies $\gg X$ starts in, for instance, $[X,4X/3]$ that can be paired at common successors, by subtracting the asymptotic counts at the endpoints. Apply the theorem to the set of their common successors. Thus the positive count of disjoint pairs cannot come entirely from a sparse collection of vertices of very large indegree.

There is also a uniform conclusion for increasing depth. Start with any fixed positive proportion of $X$ vertices in $[X,3X/2]$, including the merger targets just obtained. Write $S_j$ for their distinct images after $j$ steps. For each fixed $0<\gamma<1$, if $7^j\le(\log\ell)^{1-\gamma}$, then

```math
 |S_j|\ge X\exp(-C_4\,7^j).
```

Here $C_4$ depends only on the initial proportion and the absolute constant in the theorem, and $X$ is sufficiently large depending also on $\gamma$. Throughout these steps the sets stay in $I$ by the maximal divisor bound. The recurrence $a_{j+1}\ge(a_j/C)^7$ for $a_j=|S_j|/X$ applies by induction: the resulting lower bound $\exp(-C_4 7^j)$ stays strictly above $1/\ell$ throughout the stated range. One can take a constant initial factor in the recurrence explicitly by iterating $a_0^{7^j}C^{-7(7^j-1)/6}$. These estimates concern a family started near height $X$. They allow its members to merge after more generations and leave open the fate of any specified pair of older trajectories.
