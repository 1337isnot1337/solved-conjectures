# Subdivision through seven levels at orders 45 and 46

**Theorem.** For every minimum proper edge colouring of $K_{45}$ the wild number is **30**. More than one in 20,000 partitions of its vertices into fifteen triples works. The wild number of every minimum proper colouring of $K_{46}$ is also 30, even with any prescribed vertex isolated in the wild edges.

This proves two cases of [Dawkins, Nappo, Tong and Zimbizi, v1, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). The proof is computer-assisted. See the [exact certificate and source record](audit.md). The conjecture for all orders remains open.

## Frames and closed sets

The 45 colours at odd order are matchings of 22 edges each, by capacity. Each vertex misses one colour. Adjoin a root $z$ and give the edge to each vertex its missing colour. This yields a one-factorization of $K_{46}$. We may equally start with any such factorization and any choice of root.

A partition of the 45 ordinary vertices **passes** if joining each block by a tree makes the union with each matching connected. We leave $z$ isolated in the trees, so it is a leaf after including any matching and can be deleted. A passing triple partition gives $15\cdot2=30$ wild edges at either order. Conversely a component of the wild edges of size two fails for the colour of its own edge. At odd order an isolated vertex fails for its missing colour. At even order two isolated vertices fail for the colour joining them. Thus there are at most 15 or 16 components respectively, giving the lower bound 30, also a case of [Theorem 3.11](https://arxiv.org/html/2610.22142v1#S3).

A set of ordinary points is **closed** in a colour if, after adjoining $z$ exactly when its size is odd, it is a union of matching edges. Its ordinary complement is then closed as well. A partition passes exactly when no nonempty proper union of blocks is closed in any colour. Indeed, a disconnected component gives such a union, with root membership forced by parity.

Write $H$ for the family of closed triples and $m$ for its size. A triple $S$ has $g(S)$ closing colours, at most three by the choice of root mate. Each colour closes 22 triples. Thus

```math
\sum_S g(S)=990,\qquad 330\le m\le990.
```

At level $h=6,9,\ldots,24$ a frame is a uniform partition into a distinguished $h$-set $Y$ and $t=(45-h)/3$ exterior triples. Write $P_h$ for the probability that a frame passes and $p$ for the probability of passing at level 3, a uniform triple partition. We give a lower bound $L_m$ on $P_{24}$ by direct counting. The [subdivision certificate](subdivision.md) gives a second inequality

```math
P_{24}\le U_m+\frac{3592752611789977}{20000000000000}\,p .
```

The point of using all seven levels is that splitting off a triple has an exact effect on counts of closed sets. We can bound the changes simultaneously by sums of squares, without assuming independence between colours or between subdivisions.

## Direct lower bound at level 24

There are seven exterior triples. Write $p_i$ for the probability of seeing $i$ specified disjoint triples among them, so

```math
p_i=\prod_{r=0}^{i-1}\frac{7-r}{\binom{45-3r}{3}} .
```

Every pair of ordinary points lies in three labelled closed triples, counting one label per closing colour. One label comes from the colour of that pair and the other two from matching either point to the root. Consequently each vertex has labelled degree 66 and its degree $d$ in $H$ lies between 22 and 66.

Let $R$ count ordered disjoint pairs in $H$. Subtracting at most the number of ordered intersecting pairs counted once per common vertex gives

```math
R\ge R_0=\max\{0,m(m-1)-88\cdot3m+45\cdot22\cdot66\}.
```

Indeed, $\sum d=3m$ and $d^2\le88d-22\cdot66$, so even subtracting $\sum d^2$ suffices. There are at most $Rm$ ordered disjoint triples of members of $H$. Inclusion-exclusion through its third term bounds the probability of avoiding $H$ below by

```math
A_m=1-p_1m+\frac{p_2R_0}{2}\left(1-\frac{5m}{3\binom{39}{3}}\right),
```

since the parenthesis is nonnegative.

A failure on a frame avoiding $H$ gives a closed union of $j$ exterior triples for $2\le j\le7$, by taking the side disjoint from $Y$. We first count $j=2$.

* There are $45\binom{22}{3}$ labelled closed six-sets, each with ten unordered splits into triples. Count incidences with members $S$ of $H$. For fixed $S$, exclude the three colours whose root mate belongs to $S$. Among the other 42, exactly $3-g(S)$ have an internal edge in $S$. In each such colour two edges meet $S$ and there are 20 choices for a third. In the other $39+g(S)$ colours the three meeting edges are forced. This gives $99-19g(S)$ incidences.
* Each incidence spoils a split and each split is spoiled at most twice within a labelled six-set. Therefore the number of labelled splits with both blocks outside $H$ is at most

```math
F_m=10\cdot45\binom{22}{3}-\left\lceil\frac{99m-19\cdot990}{2}\right\rceil.
```

Condition on a specific split occurring. The remaining 39 points have five uniform triple slots and the 24-set. Deleting the six points removed at most 366 distinct members of $H$. In fact the number of labels meeting those points equals $6\cdot66-3\binom{6}{2}$ plus the number wholly in the six, at most $\binom{6}{2}$ by pair degrees. Put $v=\max(0,m-366)$. Select any $v$ distinct remaining forbidden triples. Inclusion-exclusion through pairs on just these triples bounds the chance of avoiding $H$ in the remainder above by

```math
D_m=1-\frac{5v}{\binom{39}{3}}
+\frac{5\cdot4\binom v2}{\binom{39}{3}\binom{36}{3}} .
```

The loss for two blocks is at most $p_2 F_m D_m$.

For $j\ge3$ a specified union is uniform among ordinary sets of size $3j$. Each colour closes $\binom{22}{\lfloor3j/2\rfloor}$ such sets, choosing ordinary matching edges and including the root mate for odd size. A union bound gives the desired lower bound

```math
L_m=A_m-p_2 F_m D_m-
45\sum_{j=3}^7\binom7j\frac{\binom{22}{\lfloor3j/2\rfloor}}{\binom{45}{3j}} .
```

## Comparison

For every integer $330\le m\le990$, the [rational calculation](verify_45.py) gives

```math
\lfloor10^{12} L_m\rfloor-\lceil10^{12} U_m\rceil\ge 9282160380.
```

The minimum occurs at $m=920$. The coefficient of $p$ is positive and less than 180. Since $20000\cdot9282160380\gt180\cdot10^{12}$, the two inequalities imply $p\gt1/20000$, proving the theorem.
