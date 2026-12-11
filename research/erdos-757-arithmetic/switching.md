# A three-round cover from correlated choices

## Setup

Let $A$ be a finite $(4,5)$-set. Two distinct representations of the same sum by pairs of distinct points would use four distinct points. Ordering them $a\lt b\lt c\lt d$, we would have $a+d=b+c$ and hence equalities between the first and last gaps and between the two sums of consecutive gaps. The four points would determine at most four positive distances. This proves weak Sidonicity. The remaining obstructions to Sidonicity are exactly the nonconstant three-term progressions. Each centre labels at most one edge of the endpoint graph $G$ by weak Sidonicity. These facts are standard, as in [Ma and Tang](https://arxiv.org/abs/2602.23282v2).

For every edge of $G$, choose one of its endpoints. Draw an arrow from its label to the chosen point. This is a second graph on $A$. For a set $S$ of points put

```math
T(S)=\{v : \text{some arrow }u\to v\text{ has }u\notin S\}.
```

The map reverses inclusion. Set $S_0=\varnothing$ and $S_{i+1}=T(S_i)$. Then $S_2\subseteq S_1$, so $S_2\subseteq S_3$. If $u\to v$ and $u\notin S_3$, then $u\notin S_2$, forcing $v\in S_3$. Thus $S_3$ meets every arrow and every progression. Its complement is Sidon. No acyclicity of the arrows is needed.

## How to choose endpoints

Assume $G$ has maximum degree two. Index the edges consecutively on each path or cycle, fixing an arbitrary direction. An edge may point forward or backward along this order, indicating its chosen endpoint. Extend paths at both ends by 15 dummy edges for the random choices only.

On paths and cycles of length at least 32, give each edge, including dummy edges, an independent continuous random priority and an independent fair bit. The rule on paths applies regardless of path length. Each real edge looks at the 31 edges from offset $-15$ through $15$. It takes the direction bit of the edge of highest priority in that window, reversing the bit if the offset is odd. Offsets use the cyclic order on a cycle.

At a degree-two point the windows of its consecutive edges have 30 common edges and union of size 32. If the maximum of the union lies in the intersection, the two directions are opposite, since the winning offsets differ by one. Otherwise the winners are distinct and their bits are independent. Thus equal directions occur with probability $2/32$ times $1/2$, or $1/32$. Reversing all bits exchanges zero and two choices of the point. The number $K$ of incoming arrows therefore has distribution

```math
\Pr(K=0)=\Pr(K=2)=31/64,\qquad \Pr(K=1)=1/32.
```

A path endpoint of degree one is chosen with probability $1/2$. On a short even cycle alternate directions with a random phase. On a short odd cycle choose uniformly one point at which the directions agree and alternate everywhere else, with a fair global reversal. These give probabilities $1/2$ and $1/2+1/(2|C|)$, respectively, of at least one incoming arrow at a point. Choices on different components are independent.

## The test and the bound

At a degree-two point $v$ on a path or a cycle of length at least 32, write $W(v)$ for the union of its two windows, including dummy edges. Write $u_1,u_2$ for the labels of the incident edges. At each $u_i$ take the two corresponding labels $u_{i1},u_{i2}$. The point $v$ passes if all seven entries have defined $W$ and the seven edge sets $W$ are pairwise disjoint. A repeated point fails. A missing entry or a point on a short cycle fails too.

At a passing point, the random incoming sets at the seven entries are independent. In particular the choice at the top is independent of the two tests below it, even though each arrow has a label at the next level. Membership in $S_1$ uses just the local incoming set. Membership in $S_2$ uses two levels, and membership in $S_3$ uses three. Conditional on $K=k$ and the identities of the chosen labels, membership fails precisely when all $k$ labels were in the preceding set. Hence at the root the probability of membership in $S_3$ is $p_3$, where

```math
p_0=0,\qquad p_{i+1}=1-\frac{31}{64}(1+p_i^2)-\frac{p_i}{32}.
```

Here $p_1=33/64$, $p_2=97185/262144$ and $p_3\lt 7/16$. At a failing point, membership in $S_3$ still requires at least one incoming arrow. This costs at most $33/64$ per failing point, except on a short odd cycle, where the excess totals $(1-|C|/32)/2$ per cycle. Isolated points cost zero. By linearity of expectation some outcome has

```math
|S_3|\le \frac{7n}{16}+\frac{5b}{64}-\frac{33z}{64}
+\frac12\sum_{C\in\mathcal O}\left(1-\frac{|C|}{32}\right).
```

Taking the complement proves the [stated bound](README.md). In the absence of short odd cycles the inequality $5b/64\le n/144$ suffices for the desired ratio. This argument only needs distinct edge labels, each different from both its endpoints. In particular, the order of the real line enters through the reduction to labelled triples.
