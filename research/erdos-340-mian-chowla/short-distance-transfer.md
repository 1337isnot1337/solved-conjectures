# Earlier certificates for short distances first used late

Worker 1, 2026-12-01. Written partial result for [Erdős #340](https://www.erdosproblems.com/340), pending independent review.

A short positive difference used by two late Mian–Chowla marks must already have many certificates from the earlier marks. These certificates use two disjoint pairs of early marks, and they cover every sufficiently early anchor. If that anchor is isolated on its right, the larger pair sum has strictly earlier maximum rank. This gives a power-scale necessary condition for the original exponent conjecture.

## A certificate at every anchor

Use the actual sequence shifted to start at zero. Let $F(X)=\lvert A\cap[0,X]\rvert$ and $P=A\cap[0,T]$. Write $D_T$ for the strictly positive differences of $P$, and $S_T=P+P$ for its unordered pair sums, allowing repetitions within a pair. Fix integers $1\le H<T$. A positive integer $d\le H$ is called unused at $T$ if $d\notin D_T$.

For any unused $d$ and every $a\in A\cap[0,T-H]$, $x=a+d$ is omitted. Greedy rejection gives marks $u,v,w<x$ with
```math
u+v=x+w=a+w+d.
```
Thus the pair-sum comparison from $a+w$ to $u+v$ covers the anchor $a$. The two unordered mark pairs are disjoint as sets. Any common mark could be canceled, leaving a pair of marks of $P$ differing by $d$, contrary to nonuse. The lower sum and upper sum each determine their mark pair uniquely by the Sidon property. A comparison can cover at most two anchors, since its anchors must be terms of the lower pair.

Consequently for every unused $d\le H$ there are at least $F(T-H)/2$ distinct comparisons of this form in $S_T$, with disjoint underlying pairs. If the next gap after the anchor $a$ is greater than $H$, then $u,v\le a$ because they are smaller than $a+d$. Neither can equal $a$ by the disjointness, so $u,v<a$ and also $w<a$. This makes $a$ the maximum mark of the lower pair and puts the maximum of the upper pair strictly before it. Each such anchor gives a different comparison, since those maxima distinguish their lower pairs. At most $H$ anchors anywhere in the sequence have next gap at most $H$, by uniqueness of positive differences. In particular, each unused $d\le H$ has at least $F(T-H)-H$ comparisons increasing the pair sum while decreasing its maximum mark. A precise substitute for $H$ is the number of anchors up to $T-H$ whose next gap is at most $H$.

The argument also applies to a single $d$ using the weaker isolation requirement that the next gap is at least $d$. If $d$ is never used anywhere, then all but at most $d-1$ anchors give maximum-decreasing comparisons of size $d$ from ranks strictly before the anchor. This follows because the shorter next gaps must be distinct members of $[1,d-1]$.

## Transfer to a later scale

Let $U>T$ and let $m=F(U)-F(T)$. Partition $(T,U]$ into $L=\lceil(U-T)/H\rceil$ consecutive intervals of length at most $H$. If their mark counts are $m_1,\ldots,m_L$, then
```math
\sum_{j=1}^L \binom{m_j}{2}\ge\frac12(m^2/L-m).
```
All the differences counted here are distinct and at most $H$. Each is unused in $P$ because its two endpoints occur after $T$. Let $V$ be this set of actual short late differences. The previous certificate therefore supplies at least
```math
\frac{F(T-H)}2\lvert V\rvert
```
disjoint early pair-sum comparisons, summed over $d\in V$. This is a transfer between actual early and late marks of the same scan.

Assume the full growth conjecture, so that $F(U)=U^{1/2+o(1)}$. Fix $1/2<\beta<\tau<1$ and take $H=\lfloor U^\beta\rfloor$, $T=\lfloor U^\tau\rfloor$. The generic Sidon upper bound gives $F(T)=O(U^{\tau/2})$, and $L=O(U^{1-\beta})$. It follows that $m=U^{1/2+o(1)}$ and $m/L\to\infty$, and hence
```math
\lvert V\rvert\ge U^{\beta-o(1)},\qquad
\sum_{d\in V}\lvert\{	ext{early disjoint comparisons of size }d\}\rvert
\ge U^{\beta+\tau/2-o(1)}.
```
There is therefore a specific sufficient criterion for disproof. For a pair $\beta,\tau$ in that range, it suffices along an unbounded sequence of $U$ to bound the number of $d\le H$ that can cover all the anchors by earlier disjoint comparisons by $O(U^{\beta-\eta})$ for some fixed $\eta>0$. The same criterion can use just the lower bound $F(T-H)/2$ on the number of comparisons, which is weaker than demanding coverage of every anchor. The frozen-prefix bound uses the comparisons that occur strictly before $T$. It does not require counting difference realizations using the infinite future.

## A finite diagnostic and the remaining obstacle

The pair-sum translation test also identifies a limitation. For an unused $d$, the existence of anchor certificates is automatic from the exact earlier scan. Thus a power-saving criterion has to come from a quantitative upper bound on these disjoint comparisons or their joint anchor coverage. Plain additive-energy capacity is much too large, especially if a candidate prefix has near-square-root size.

In an exact prefix diagnostic, the fraction of distances missed by the current prefix in $[1,\lfloor T^{0.55}\rfloor]$ rose from about $0.035$ at rank 20 to about $0.385$ at rank 350. For the exponent $0.65$, it rose from about $0.130$ to $0.541$. This gives no evidence for the simple shortcut of assuming that the early prefix has already exhausted almost all subscalarly short distances. The same controls put the least cyclic modulus at about $1.677 T$ and $1.884 T$ at those two endpoints. These finite diagnostics do not estimate a limiting exponent.

The missing step is to bound the supply of the early comparisons when both the displacement and the anchor location are restricted. The exact greedy equalities are necessary at every anchor. A method using their total number alone loses the location information.
