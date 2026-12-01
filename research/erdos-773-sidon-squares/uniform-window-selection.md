# Strong Sidon subsets in every translated square interval

There is an absolute $c>0$ such that for all integers $1\le H\le N$ one can choose at least
```math
c\min\{H,(NH)^{1/3}\}
```
roots in $[N,N+H]$ whose squares form a Sidon set, with repeated summands allowed. The [first window argument](window-collisions.md) covers $H\ge N^{1/2+\varepsilon}$ for fixed $\varepsilon>0$. The issue here is uniformity when $K=H^2/N$ grows more slowly than any given power of $N$. The result for $H=N$ still has the classical exponent two thirds.

Write $E$ for the number of four-root collisions. The previous count gives $E\ll HK\log(2+K)$. It suffices to consider $K$ tending to infinity, since the elementary selection in the window argument covers bounded $K$. Throughout the proof constants are absolute, including those depending on the numerical exponents specified below.

## Divisibility of the common sum among collisions

First suppose $K\le N^{1/30}$. For an odd squarefree integer $d\le K^{5/11}$, the number of four-root collisions whose common sum $m$ is divisible by $d$ is
```math
\ll HK\log(2+K)\,4^{\omega(d)}/d.
```
Here $\omega(d)$ counts distinct prime divisors. In the notation of the primitive-difference count,
```math
4m=(u^2+v^2)(g^2+h^2),\qquad j=u-v.
```
Take $U\le u<2U$ in a dyadic band and put $J=HU/N$, $G=H/U$. Nonempty bands have $U\ge N/(2H)$ and $U\le H$. We have $1\le j\le2J$, $1\le g\le G$, and $JG=K$. Split $d=d_1d_2$ according to which norm factor each prime divides, allowing overcounting. For fixed $j,g$ there are at most $2^{\omega(d_1)}$ admissible residues for $u$ modulo $d_1$ and $2^{\omega(d_2)}$ for $h$ modulo $d_2$. Each congruence is quadratic with nonzero leading coefficient at its odd primes.

If $G\ge\sqrt K$, range over $u$ first. Its interval has length $U$, and then $2N\le uh\le2N+2H$ leaves an interval of length at most $2G$ for $h$. The count is $O(2^{\omega(d)}UJ G^2/d)$ for this split. If $G<\sqrt K$, then $J>\sqrt K$. Range over $h$ first in an interval of length $O(N/U)$, then over $u$ in an interval of length $O(J)$. This gives $O(2^{\omega(d)}(N/U)J^2G/d)$. In both orders, the two interval scales used to bound the residue counts are at least a constant times $\sqrt K$. Indeed $N/H=\sqrt{N/K}\ge\sqrt K$ in this range. Thus the endpoint errors in counting residues are absorbed in the displayed bounds. Both volumes are $H^3/N=HK$. Summing over the at most $2^{\omega(d)}$ splits and $O(\log(2+K))$ bands gives the estimate.

## Representations of a common sum

Let $R(m)$ be the number of unordered pairs of roots in the interval with square sum $m$. Each pair determines a different integer $s=x+y$, because $s$ and $m$ determine $xy$. The identity $s^2+(x-y)^2=2m$ puts all possible $s$ in an interval of length at most $H^2/(4N)$, by subtracting two such squares of $s$. Thus $R(m)\ll 1+K$ always.

Set $a=1/25$, $b=1/22$, $\sigma=b-a$, and $\gamma=2/3-1/2000$. Call a sum exceptional if
```math
\sum_{\substack{K^a<\ell\le K^b,\ \ell\equiv1\pmod4\text{ prime} \\ \ell\mid m}}
\frac{\log\ell}{\ell}\ge \frac{\sigma}{4}\log K .
```
Such an $m$ has at least a constant times $K^a$ distinct prime divisors in this band because each weight is at most $b\log K/K^a$. It therefore has at least a constant times $K^{10a}$ squarefree divisors that are products of ten band primes, for large $K$. Each product is at most $K^{10b}=K^{5/11}$. The sum of their reciprocals is bounded absolutely, since the sum of reciprocal primes in the band is $O(1)$ by Mertens' theorem. Applying the divisibility count to each product shows that exceptional sums account for at most
```math
O\bigl(HK\log(2+K)K^{-2/5}\bigr)
```
four-root collisions. This estimate samples the actual collisions; density among unrestricted integers would not suffice.

For every nonexceptional sum, $R(m)\ll K^\gamma$. To prove this let $S$ be the set of its possible $s$ and let $\nu_\ell$ count the residue classes occupied by $S$ at an odd prime. When $\ell$ does not divide $2m$, the congruence $t^2=2m-s^2$ allows at most $(\ell+3)/2$ classes for $s$. Indeed $\sum_s (\frac{s^2-c}{\ell})=-1$ for nonzero $c$ by factoring $(s-t)(s+t)=c$; the at most two roots of $s^2=c$ account for the zero symbols. When $\ell$ divides $m$ and is three modulo four, both coordinates must be zero modulo $\ell$. For split primes dividing $m$ use the trivial $\nu_\ell\le\ell$.

At $Q=K^\gamma$, the primes three modulo four therefore contribute at least $(1-o(1))\log Q$ to the sum of $(\log\ell)/\nu_\ell$ by the prime number theorem in the fixed progression. Those one modulo four contribute at least $(1/2-o(1))\log Q$. Each split band prime missing $m$ also supplies a gain of $(\log\ell)/\ell-O((\log\ell)/\ell^2)$ over its trivial contribution. The band has total split-prime weight $(\sigma/2+o(1))\log K$, so
```math
\sum_{2<\ell\le Q\text{ prime}}\frac{\log\ell}{\nu_\ell}
\ge \left(\frac{3\gamma}{2}+\frac{\sigma}{4}-o(1)\right)\log K .
```
The coefficient exceeds one. For completeness, sum the logarithms of nonzero differences of ordered elements of $S$. At each prime at least $|S|^2/\nu_\ell-|S|$ ordered differences are nonzero multiples of that prime. Every difference has magnitude at most $2+K$. Summing the contributions of distinct primes, and comparing with the upper bound $|S|(|S|-1)\log(2+K)$, gives
```math
|S|\left(\sum_{2<\ell\le Q\text{ prime}}\frac{\log\ell}{\nu_\ell}-\log(2+K)\right)
\le \sum_{\ell\le Q\text{ prime}}\log\ell.
```
The positive margin proves the bound. The empty set of representations can be discarded before applying this argument.

## Opposite sides and hypergraph selection

For $K\le N^{1/30}$ a nonzero difference $D$ of squares has at most three positive-difference representations in the window for sufficiently large $N$. A possible root gap $t$ divides $D$ and satisfies $2N\le D/t\le2(N+H)$. If there are distinct gaps and $L$ is the smallest, their spread is at most $LH/N\le K$, so $L\ge N/H$. Four distinct gaps would have least common multiple at least $L^4/(2K)^6$, since their pairwise greatest common divisors divide their differences. The product bound follows prime by prime by comparing the four valuations with their maximum and the six pairwise minima. This least common multiple divides $D\le4NL$, and hence $K\gg N^{1/15}$, contrary to the imposed range. Each gap gives at most one pair.

Let $C_i$ count distinct pairs of four-edges that share exactly $i$ roots. We have $C_3\ll E$ because three assigned roots determine the fourth in at most three ways. For $C_2$, pairs in which the two common roots occur on opposite sides in at least one edge contribute $O(E)$ by counting that edge second. If the two common roots occur together on the same side in both edges, the second edge completes a representation of the first edge's common sum. The nonexceptional sums cost $O(EK^\gamma)$. The exceptional sums cost at most their number of edges times $O(K)$, by the unconditional estimate for $R(m)$. Since $1-2/5<\gamma$, in total
```math
C_2\ll HK^{1+\gamma}\log(2+K).
```
For $K>N^{1/30}$ the elementary divisor bound from the first window argument bounds all pair completions by $N^{o(1)}\le K^\gamma$ for sufficiently large $N$. The same estimates for $C_2,C_3$ therefore hold throughout the range.

Finally take $\eta=(2/3-\gamma)/10$, $q=K^{-1/3+\eta}$ and $t=q(K\log(2+K))^{1/3}$. In Bosio's Proposition 3.2 we have $C_2q^5=O(H)$ since $\gamma-2/3+5\eta<0$, and $C_3q^4=O(H)$ since $-1/3+4\eta<0$. Also $E(q/t)^3=O(H)$, $qH$ tends to infinity, and $\log t\gg\log K$. The resulting independent set has size $\gg HK^{-1/3}$. Keeping the larger parity class described in the first window argument enforces the diagonal condition. This proves the uniform assertion. [Hypergraph theorem and diagonal reduction](https://arxiv.org/abs/2607.02728)
