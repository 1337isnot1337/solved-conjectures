# Approximate causal coverage at both exponent endpoints

Worker 1, 2026-12-01. Written partial result for [Erdős #340](https://www.erdosproblems.com/340), pending independent review.

For a finite Sidon set $S\subseteq[1,M]$, call $x\in[1,M]\setminus S$ covered if $x=b+c-a$ for $a,b,c\in S$ with $a<b\le c<x$. This is the precise chronological witness for a rejection in the greedy algorithm. If every omitted integer is covered, scanning from 1 recovers $S$ uniquely up to $M$. Indeed, an omitted integer with such a witness must be rejected. A member of $S$ must be accepted when the earlier accepted terms agree with $S$, by the Sidon property. Conversely, at a greedy rejection the collision must be $x+a=b+c$, with all three other terms earlier. The sum $2x$ exceeds all old sums, and cancellation excludes a collision with one occurrence of $x$ on each side.

**Proposition.** Along the lengths $M=p(p-1)$ for primes $p$, there exist finite Sidon sets $S,T\subseteq[1,M]$, each containing 1, with these properties.

- $\lvert S\rvert=p-1$. At most $O(M^{5/6}\log M)$ omitted integers are uncovered.
- $T\subseteq S$ and $\lvert T\rvert$ is between $cM^{1/3}$ and $CM^{1/3}\log M$ for absolute positive constants $c,C$. At most $O(M/\log M)$ omitted integers are uncovered in $T$.

The proof identifies the uncaptured information in a possible lower- or upper-density argument for the conjecture. Even a power saving in the fraction of uncovered integers is compatible with essentially square-root density. Coverage of a proportion tending to one also permits essentially cube-root density. The two examples are finite, and a quantitative proof for the actual Mian–Chowla sequence still needs the exact greedy order.

## A Sidon set with bounded Fourier coefficients

Use [Ruzsa's construction](https://pldml.icm.edu.pl/pldml/element/bwmeta1.element.bwnjournal-article-aav65i3p259bwm). Identify $G=\mathbb Z/M\mathbb Z$ with $\mathbb Z/(p-1)\mathbb Z\times\mathbb Z/p\mathbb Z$ by the Chinese remainder theorem. Take the pairs $(i,g^i)$ for a primitive root $g$ modulo $p$ and $0\le i<p-1$. Translate the set so that one of its elements has representative 1, and take representatives in $[1,M]$.

Every nonzero ordered difference occurs at most once. Its first component $d=i-j$ cannot be zero, and its second component determines $g^j$ through $g^i-g^j=g^j(g^d-1)$. Hence $S$ is Sidon in $G$ and also in the integers. For example, a nontrivial equality of pair sums would give two distinct ordered pairs with the same nonzero difference.

For a function $f$ on $G$, put $\widehat f(k)=\sum_{x\in G}f(x)e^{-2\pi ikx/M}$, and let $\mathbb E_k$ denote the uniform average on the Fourier side. Write $\rho=\lvert S\rvert/M=1/p$. For each nontrivial character, $\lvert\widehat{1_S}(k)\rvert\le\sqrt p$. The translation changes only phases. Before translation the coefficients are the sums $\sum_i e^{-2\pi iri/(p-1)}e^{-2\pi isg^i/p}$. If $s=0$ and $r\ne0$ the sum is zero. If $s\ne0$ and $r=0$ it is $-1$. In the remaining case this is a Gauss sum with a nontrivial multiplicative character $\chi$. Expanding its squared modulus and substituting $u=vz$ gives
```math
\sum_{z\ne0}\chi(z)\sum_{v\ne0} e^{-2\pi isv(z-1)/p}
= (p-1)-\sum_{z\ne0,\ z\ne1}\chi(z)=p .
```

## Local witness count

Fix $1\le y\le M$ and use the integer intervals
```math
I=[y/16,y/8],\qquad J=[y/2,3y/4],\qquad K=[y,9y/8]\cap[1,M].
```
For all sufficiently large $y$ and $x\in K$, each $a\in I$ offers at least $y/16-2$ ordered integer pairs $b,c\in J$ with $b+c=x+a$. This follows by intersecting $J$ with $x+a-J$, since $x+a$ is between $17y/16$ and $5y/4$. Also $a<b,c<x$. The convolution in $G$ matches the integer count at these $x$. Indeed, $b+c-a$ lies between $7y/8$ and $23y/16$, so the only number in that range congruent to $x$ modulo $M$ is $x$ itself. In particular, the range ends below $x+M$ because $y\le M$, and begins above $x-M\le0$.

For either interval $L=I,J$, decompose $1_{S\cap L}=U_L+E_L$ with $U_L=\rho 1_L$. There is an absolute Fourier bound $\lVert\widehat E_L\rVert_\infty\le B=C_0\sqrt p\log M$ for both intervals. To see it, write $E_L=(1_S-\rho)1_L$ and use convolution of the Fourier transforms. The first factor's transform has zero constant term and is bounded by $\sqrt p$ elsewhere. The second has $\mathbb E_k\lvert\widehat{1_L}(k)\rvert=O(\log M)$, by the geometric sum bound $\min(\lvert L\rvert,M/(2d(k,0)))$ at nonzero frequencies, where $d(k,0)$ is cyclic integer distance.

Suppose $`y\ge C_1 p\,B`$ and enlarge $C_1$ if necessary. Then $\lvert S\cap L\rvert=O(\rho y)$, using the error bound at frequency zero. Plancherel and the elementary norm bounds give
```math
\begin{aligned}
\lVert\widehat U_L\rVert_\infty &\ll \rho y,\qquad
\mathbb E_k\lvert\widehat U_L(k)\rvert^2 \ll \rho^2 y,
\\ \mathbb E_k\lvert\widehat E_L(k)\rvert^4 &\ll (\rho y)^2 .
\end{aligned}
```
For the fourth moment, the transform of $1_{S\cap L}$ has average fourth power at most $2\lvert S\cap L\rvert^2$, by orthogonality and the group Sidon property. The corresponding moment of $U_L$ is at most $O(\rho^4y^3)$, using its displayed infinity and second-moment bounds. Since $\rho^2 y\le1$, this is $O((\rho y)^2)$. Apply $\lvert u-v\rvert^4\le8(\lvert u\rvert^4+\lvert v\rvert^4)$.

Let $`R=1_{S\cap J}*1_{S\cap J}*\widetilde{1_{S\cap I}}`$ and $`R_0=U_J*U_J*\widetilde U_I`$, where $\widetilde f(x)=f(-x)$ and convolution uses counting measure. The interval count gives $R_0(x)\ge c_0\rho^3y^2$ for $x\in K$ with an absolute $c_0>0$. Plancherel bounds the sum of squared errors over all $x\in G$ by a constant times
```math
B^2\rho^4y^3+B^4\rho^2y+B^2(\rho y)^2.
```
In the expansion of $R-R_0$, terms with one error use its Fourier supremum, one $U$ supremum and one $U$ second moment. Terms with two errors use both error suprema and one $U$ second moment. Terms with three errors use one error supremum and Cauchy–Schwarz with the other two fourth moments. Reflection preserves every norm used here. The middle term is bounded by the last when $y\ge B^2$, which holds for the scales used below. Thus the number of $x\in K$ with $R(x)<(c_0/2)\rho^3y^2$ is at most
```math
O\left(\frac{p^3(\log M)^2}{y}+\frac{p^5(\log M)^2}{y^2}\right).
```

## Counting exceptions and thinning

Take $y_0=p^{5/3}\log M$ and $y_j=(9/8)^j y_0$ up to $M$. For large $p$ these scales satisfy both hypotheses $y_j\ge C_1pB$ and $y_j\ge B^2$. The intervals $K$ cover $[y_0,M]$, and both inverse powers of $y_j$ sum geometrically. Including the first $O(y_0)$ integers, the total number of exceptions is
```math
O\left(y_0+\frac{p^3(\log M)^2}{y_0}+\frac{p^5(\log M)^2}{y_0^2}\right)
=O(M^{5/6}\log M).
```
Every remaining $x$ has a witness in $S$.

For the sparse set, repeat the interval count with $y_0=M/\log M$. The number of exceptions is $O(M/\log M)$ and every remaining $x$ has at least $c_2p/(\log M)^2$ ordered witnesses in its associated pair of intervals $I,J$. Indeed, the main term $\rho^3 y_0^2$ is of this order.

For a fixed such $x$, identify the witnesses that exchange $b$ and $c$. Distinct witnesses are vertex-disjoint. A negative term $a$ specifies the sum $b+c$, which has a unique unordered representation. A positive term $b$ specifies the nonzero ordered difference $c-a=x-b$, which has a unique representation. The intervals $I,J$ are disjoint, so a term has a fixed role. This argument also covers $b=c$. Each unordered witness uses at most three vertices and there are at least half as many of them as ordered witnesses.

Independently keep each member of $S$ with probability $q=D p^{-1/3}\log M$ for a sufficiently large absolute $D$ and sufficiently large $p$. Keep 1 regardless. Each witness survives with probability at least $q^3$, and the disjoint witnesses for a fixed $x$ survive independently. The chance of losing all its witnesses is at most
```math
\exp\left(-\tfrac12 c_2 q^3 p/(\log M)^2\right)\le M^{-3}
```
by choice of $D$. A union bound over $x$ and Markov's inequality for the size give a realization with every required witness retained and size at most $2(1+q(p-1))$. It covers $M-O(M/\log M)$ integers. A set of $k$ marks supplies at most $k^3$ witnesses, so the size is also $\Omega(M^{1/3})$.

## What remains

The density endpoints here concern finite sets with a small number of uncovered omissions. A single uncovered omission below a later mark would be accepted by the true greedy algorithm if the earlier scan still agreed. The ensuing difference collisions can alter the rest of the scan. Understanding that first discrepancy and its propagation is the remaining step for this approach.

The [integer window control](check_windows.py) checked the modular difference property, wraparound exclusion and witness disjointness across 30 windows on five primes. It found 3,505 unordered witnesses. The Fourier estimates above provide the asymptotic proof.
