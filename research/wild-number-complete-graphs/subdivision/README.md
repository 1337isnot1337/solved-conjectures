# Wild numbers by successive subdivisions

**Theorem.** For each order in the first column and every minimum proper edge colouring, the wild number has the value in the second column. At the even order this holds with any prescribed vertex isolated in the wild edges. For each colouring at the odd order, the proportion of successful partitions of the indicated form exceeds the stated bound.

| Orders | Wild number | Blocks at odd order | Success probability |
| --- | --- | --- | --- |
| 19 and 20 | 13 | Five triples and a four-set | Above 1 in 2,000 |
| 25 and 26 | 17 | Seven triples and a four-set | Above 1 in 400 |
| 31 and 32 | 21 | Nine triples and a four-set | Above 1 in 130 |
| 45 and 46 | 30 | Fifteen triples | Above 1 in 20,000 |

This proves eight cases of [Dawkins, Nappo, Tong and Zimbizi, v1, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). The proof is computer-assisted. See the [exact certificates and source record](audit.md). The unrestricted conjecture remains open.

## Frames and closed sets

Let $n$ be one of the odd orders, $k=(n-1)/2$ and $W=nk$. The $n$ colours at odd order are matchings of $k$ edges each, by capacity. Each vertex misses one colour. Adjoin a root $z$ and give the edge to each vertex its missing colour. This yields a one-factorization of $K_{n+1}$. We may equally start with any such factorization and any choice of root.

A partition of the ordinary vertices **passes** if joining each block by a tree makes the union with each matching connected. We leave $z$ isolated in the trees, so it is a leaf after including any matching and can be deleted. A passing partition of the form in the table gives $n-\lfloor n/3\rfloor$ wild edges at either order. Conversely a component of the wild edges of size two fails for the colour of its own edge. At odd order an isolated vertex fails for its missing colour. At even order two isolated vertices fail for the colour joining them. Thus there are at most $\lfloor n/3\rfloor$ or $\lfloor n/3\rfloor+1$ components respectively. This proves the matching lower bound, also a case of [Theorem 3.11](https://arxiv.org/html/2610.22142v1#S3).

A set of ordinary points is **closed** in a colour if, after adjoining $z$ exactly when its size is odd, it is a union of matching edges. Its ordinary complement is then closed as well. A partition passes exactly when no nonempty proper union of blocks is closed in any colour. Indeed, a disconnected component gives such a union, with root membership forced by parity.

Write $H$ for the family of closed triples and $m$ for its size. A triple $S$ has $g(S)$ closing colours, at most three by the choice of root mate. Each colour closes $k$ triples. Thus

```math
\sum_S g(S)=W,\qquad W/3\le m\le W.
```

A frame is a uniform partition into a distinguished $h$-set $Y$ and $t=(n-h)/3$ exterior triples. Write $P_h$ for its probability of passing. Starting at the top size $h_{\max}$, split off a uniform triple at each step. The new frame is uniform by symmetry. The last split leaves either four or three points in $Y$ and produces a uniform partition of the form in the theorem. Write $p$ for its probability of passing.

| $n$ | Distinguished sizes before the final split, in decreasing order |
| --- | --- |
| 19 | 16, 13, 10, 7 |
| 25 and 31 | 19, 16, 13, 10, 7 |
| 45 | 24, 21, 18, 15, 12, 9, 6 |

The [subdivision calculation](subdivision.md) gives an inequality

```math
P_{h_{\max}}\le U_m+\lambda p .
```

The point of coupling successive levels is that splitting off a triple has an exact effect on counts of closed sets. We can bound the changes simultaneously by sums of squares, without assuming independence between colours or between subdivisions. To get a lower bound on $p$, it remains to find a direct lower bound $L_m$ on $P_{h_{\max}}$ and compare it with $U_m$.

## Direct lower bounds

At the top level a failure gives a closed union of $j$ exterior triples, by taking the side disjoint from $Y$. For $j=1$ this is an exterior block in $H$. For each $j\ge2$ a specified union is uniform among ordinary sets of size $3j$. Each colour closes $\binom{k}{\lfloor3j/2\rfloor}$ such sets, choosing ordinary matching edges and including the root mate for odd size. For $n=19,25,31$ the following union bound suffices, with $t=1,2,4$ respectively.

```math
L_m=1-\frac{tm}{\binom n3}-n\sum_{j=2}^t\binom tj
\frac{\binom{k}{\lfloor3j/2\rfloor}}{\binom n{3j}} .
```

### Order 45

There are seven exterior triples. Write $p_i$ for the probability of seeing $i$ specified disjoint triples among them, so

```math
p_i=\prod_{r=0}^{i-1}\frac{7-r}{\binom{45-3r}{3}} .
```

Every pair of ordinary points lies in three labelled closed triples, counting one label per closing colour. One label comes from the colour of that pair and the other two from matching either point to the root. Consequently each vertex has labelled degree 66 and its degree $d$ in $H$ lies between 22 and 66.

Let $R$ count ordered disjoint pairs in $H$. Counting each intersecting pair at least once by a shared vertex gives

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

Using the earlier union bound for $j\ge3$ gives

```math
L_m=A_m-p_2 F_m D_m-
45\sum_{j=3}^7\binom7j\frac{\binom{22}{\lfloor3j/2\rfloor}}{\binom{45}{3j}} .
```

## Comparison

The [rational calculation](verify.py) computes the coefficient $\lambda$ and

```math
D=\min_{W/3\le m\le W}
\bigl(\lfloor10^{12} L_m\rfloor-\lceil10^{12} U_m\rceil\bigr),
```

where $m$ is integral. Here are the minima and convenient strict upper bounds on the positive coefficients. The [record](audit.md) gives their exact values.

| $n$ | Counts checked | Minimizing $m$ | $D$ | Upper bound on $\lambda$ |
| --- | --- | --- | --- | --- |
| 19 | 115 | 171 | 18,274,396,203 | 36 |
| 25 | 201 | 100 | 54,016,337,024 | 21 |
| 31 | 311 | 465 | 94,657,334,527 | 12.25 |
| 45 | 661 | 920 | 9,282,160,380 | 180 |

Since $10^{12}\lambda p\ge D$, dividing gives each probability in the theorem. For instance $130\cdot94657334527\gt12.25\cdot10^{12}$ at order 31.
