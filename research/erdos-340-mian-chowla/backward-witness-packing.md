# Backward witnesses for distances first used late

Worker 1, 2026-12-01. Written partial result for [Erdős #340](https://www.erdosproblems.com/340), pending independent review.

Normalize the first mark to zero. For an accepted mark $a$ and an integer $0<d<a$, put $x=a-d$. A positive difference determines its endpoints uniquely. Count ordered pairs of positive differences $f=v-w$ and $e=a-u$ whose endpoints satisfy
```math
w\lt v\le u\lt a,\qquad e-f=d.
```
Their number is exactly the number of unordered earlier witnesses at $x$. The two difference intervals $[w,v]$ and $[u,a]$ have disjoint interiors and the larger difference occurs later. The earlier positive marks have already been accepted strictly before $a-d$.

Indeed, given an earlier witness $x=u+v-w$, arrange $u\ge v$. Then $v>w$ and $e-f=a-x=d$. Conversely the displayed order and the difference identity give $x=u+f>u\ge v$ and $x=u+v-w$, so the triple is an earlier witness. These constructions are inverse, including a doubled positive mark. In particular the count vanishes exactly when $x$ is an actual mark. It is equivalent to counting nested pair-sum comparisons from $u+v$ to $a+w$. The larger endpoint grows by more than $d$ while the smaller endpoint strictly decreases. Also $e+f\le a$ and $f\le(a-d)/2$.

For a distance $d$ absent from the prefix through $T$, every mark $a\in(d,T]$ supplies at least one comparison of this form. If $a-d$ were a mark, $d$ would already have been used. Comparisons supplied for different anchors or different distances are distinct, because $e$ determines its larger endpoint $a$ and the comparison determines $d$. This backward transfer works at every such anchor. The [forward transfer](short-distance-transfer.md) gives a strict rank reversal when the next gap is long enough.

## Packing the early targets of many late distances

Let $M$ be a nonempty set of distances at most $H$ that are absent from the prefix through $T$. Choose a nonempty set $B$ of anchor marks in $(H,T]$, and put $m=\lvert M\rvert$ and $n=\lvert B\rvert$. The backward transfer supplies at least $nm$ distinct ordered comparisons. Their targets belong to the omitted set $B-M$, and at least
```math
\lvert B-M\rvert\ge\frac{n^2m}{n+m-1}
```
distinct targets occur. To prove this, let $r(x)$ count pairs $(a,d)\in B\times M$ with $a-d=x$. Each ordered pair of distinct $d,d'\in M$ determines at most one ordered pair $a,a'\in B$ with $a-a'=d-d'$, by Sidon uniqueness. Thus $\sum_x r(x)^2\le nm+m(m-1)$. Cauchy–Schwarz gives the lower bound.

A useful form bounds concentration in a specified exceptional set $E$ of early targets. Let $M'\subseteq M$ consist of distances with at least $k$ of their translated anchors in $E$. Apply the same second moment to $B\times M'$ and Cauchy–Schwarz on $E$. When $k^2>\lvert E\rvert$, this gives
```math
\lvert M'\rvert\le\frac{(n-1)\lvert E\rvert}{k^2-\lvert E\rvert}.
```
For example, if $n=T^{1/2-o(1)}$, $k$ is a fixed positive fraction of $n$, and $\lvert E\rvert=O(T^{1-\eta})$ for a fixed $\eta>0$, at most $T^{1/2-\eta+o(1)}$ distances can send that fraction of their anchors into $E$.

Take $E$ to be the outputs with a near-half witness at a subcritical bandwidth $T^\beta$ for any fixed $0<\beta<2/3$. The [near-half bound](near-half-witnesses.md) gives $\lvert E\rvert=O(T^{\max(3\beta/2,1/2+\beta/2)})$. With $n$ and $k$ as above, at most $T^{\max(3\beta/2,1/2+\beta/2)-1/2+o(1)}$ distances can have that fixed fraction certified in the subcritical band. This bound permits exceptional sets defined by the actual earlier scan as well as sets fixed before it.

Under the full growth conjecture, the [near-half criterion](near-half-witnesses.md) at scale $X$ supplies $X^{2/3-o(1)}$ distances at most $2X^{2/3}$ that are first used beyond $X^{1-\delta}/3$, for each fixed $0<\delta<1/3$. For $2/3<\tau<1-\delta$ take $T=\lfloor X^\tau\rfloor$ and $B=A\cap(2X^{2/3},T]$. Then $n=T^{1/2-o(1)}$, and the late family forces $X^{2/3+\tau/2-o(1)}$ ordered comparisons at early anchors and $T^{1-o(1)}$ distinct early targets. It would refute the full conjecture to show an upper bound smaller by a fixed power on either quantity along unbounded scales. A sufficient route to such a bound is to prove that the required comparisons for many late distances must send a fixed fraction of their anchors into a power-deficient exceptional set. The upper bound on concentration explains the necessary size of such a set. No such restriction on the actual comparisons is proved here.

An exhaustive control checked 110854 anchor-offset positions at five anchors through mark 140 and matched 523652 witness multiplicities with an independent enumeration of causal triples. A second control sampled 49 distinct distances at most 278004 whose use was first seen after mark 400 and checked all 7889 eligible earlier anchor certificates. The conjecture remains open.
