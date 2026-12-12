# An unlabelled spectral criterion for Conway's 99-graph problem

**Research note, 12 December 2026.** [Problem 2](https://oeis.org/A248380/a248380.pdf) asks for a simple graph on 99 vertices with one common neighbor at each edge and two at every nonedge. This is equivalent to existence of an $`\mathrm{srg}(99,14,1,2)`$. [Issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) remains open. The following are reductions. I have neither a construction nor a nonexistence proof.

**[Decoding from a labelled 60-vertex exterior](SPLIT.md).** The 60 vertices outside a triangle and its neighborhood, with their pairs of labels at one wing, determine all missing contacts up to exchanging two wings. This direct test has a written proof and requires no enumeration of matchings.

**[Automatic completion of 75 specified rows](ROWS.md).** One may instead fix the star and sixty outer rows avoiding one mate pair. With the equations and caps in that note the remaining 24 rows always extend uniquely. The proof uses a finite classification.

**Theorem 1.** A Conway graph exists if and only if there is a symmetric integer matrix $B$ of order 84 with every row sum 12 such that

```math
-4I \preceq B \preceq 3I
\quad\text{on }\mathbf1^\perp .
```

Every such matrix is the adjacency matrix on the vertices at distance two from a vertex of a Conway graph. It determines the rooted graph up to relabelling the other fifteen vertices. In particular, the interval alone forces the multiplicities, all 84 pair labels up to a change of coordinates, the zero diagonal and the binary entries. No automorphism is prescribed.

A concrete alternative to the interval test is given below. [Theorem 2](#recovering-the-missing-edges) recovers the missing 84 edges from the 140 outer triangles when the pair labels are given. We also obtain tests on the triangles before any labelling is chosen.

[Interval gap](GAP.md) · [Three boundary orders](EXTREMAL.md) · [Grid recovery](GRID.md) · [Matching inequality](TENSOR.md) · [Sources and scope](SOURCES.md) · [Exact checks](check.py)

## Necessity

Write $I,J$ for identity and all-ones matrices, with sizes determined by context. If $A$ is a Conway adjacency matrix, then

```math
A\mathbf1=14\mathbf1,\qquad A^2+A=12I+2J.
```

Fix a root. Its neighbors induce a perfect matching, and each of the 84 remaining vertices sees two of them. Hence the induced adjacency $B$ has row sums 12. Extending a vector of sum zero by fifteen zeros and using the eigenvalues $3,-4$ of $A$ on the sum-zero space proves the interval condition.

## Recovering a graph on the 84 coordinates

Conversely take a symmetric integer $B$ satisfying the row and interval conditions. Form

```math
C=12I+2J-B-B^2,\qquad
H=343C+94J-28C^2 .
```

We have $C\mathbf1=24\mathbf1$ and $H\mathbf1=0$. On the sum-zero space, an eigenvalue $\theta$ of $B$ gives $`c=12-\theta-\theta^2\in[0,49/4]`$ for $C$ and $`28c(49/4-c)\ge0`$ for $H$. In particular $H$ is positive semidefinite.

For each $i$, integrality and the row sums give

```math
C_{ii}=2-B_{ii}^2-\sum_{j\ne i}B_{ij}(B_{ij}-1)\le 2,\qquad
(C^2)_{ii}=\sum_j C_{ij}^2\ge 24.
```

Since $`343C_{ii}+94\ge28\cdot24`$, this forces $C_{ii}=2$. Equality in the first inequality gives $B_{ii}=0$ and $`B_{ij}\in\{0,1\}`$. Also

```math
0\le H_{ii}=52-28\sum_{j\ne i}C_{ij}(C_{ij}-1).
```

Each summand is an even nonnegative integer, so every one vanishes. Thus $C=2I+E$ for a simple 22-regular graph $E$, and $H_{ii}=52$ everywhere.

### Two local bounds

For different $i,j$ let $`m_{ij}=(E^2)_{ij}`$. Substitution in $H$ gives $`H_{ij}=325-28m_{ij}`$ on edges of $E$ and $`H_{ij}=94-28m_{ij}`$ on nonedges. The test on $`e_i\pm e_j`$ gives $`\lvert H_{ij}\rvert\le52`$, hence

```math
10\le m_{ij}\le13 \text{ on edges},\qquad
2\le m_{ij}\le5 \text{ on nonedges}.
```

For an independent triple $i,j,k$ in $E$, test the indicator of the triple. We get

```math
0\le720-56(m_{ij}+m_{jk}+m_{ki}),
\qquad m_{ij}+m_{jk}+m_{ki}\le12.
```

We now reconstruct the coordinates using just these bounds.

### The local cliques

Fix $x$ in $E$ and put $U=N_E(x)$. If three members of $U$ were independent, their three closed neighborhoods inside $U$ would have size at least 11 each. Each pair of these neighborhoods intersects in at most $m_{ij}-1$ vertices, since $x$ is a common neighbor outside $U$. Their union would have size at least $`33-(12-3)=24`$, impossible in 22 points.

Thus the complement $F$ of $E[U]$ is triangle-free. On an edge $ij$ of $F$, at least $`22-d_F(i)-d_F(j)`$ vertices of $U$ are adjacent in $E$ to both endpoints. Here each of $i,j$ is already in the other's open $F$-neighborhood. Counting $x$ as well and using $m_{ij}\le5$ gives $`d_F(i)+d_F(j)\ge18`$.

Suppose $F$ has a shortest odd cycle of length $l$. Then $l\ge5$ and the cycle has no chord. Every vertex off it sees at most two cycle vertices. Indeed, with at least three such neighbors the cyclic gaps between them are at least two each, and some gap is odd. That gap together with the two edges to the outside vertex gives a shorter odd cycle. Consequently the sum of degrees along the cycle is at most $`2\cdot22=44`$. The edge bound gives at least $9l$, a contradiction.

So $F$ is bipartite. Its degrees are between 8 and 11 by the adjacent-pair bounds for $E$. A bipartition gives two cliques of $E[U]$ of sizes $a,b\ge8$ with $a+b=22$. A vertex on the first side has at most $14-a$ neighbors across in $E$, and a vertex on the other side has at most $14-b$. Any clique using both sides therefore has size at most $`(14-a)+(14-b)=6`$.

### The fourteen letters

The maximal cliques of $E$ of size at least nine through $x$ are exactly $x$ together with one of those two sides. Every edge belongs to exactly one of these large cliques. Use the large cliques as vertices of a graph $L$, each old vertex $x$ giving the edge joining its two cliques. No two cliques meet twice. Thus $L$ is simple, $E$ is its line graph and $L$ has 84 edges. It is connected because $E$ is connected by the nonedge bound. The endpoint degrees on every edge of $L$ are $a+1,b+1$, each between 9 and 15, summing to 24.

Degrees alternate along every walk. If some degree differs from 12, there are two different degrees, the graph is bipartite and both degrees divide 84 by counting edges on each side. The only divisors in the range are 12 and 14, and no two different ones sum to 24. So $L$ is 12-regular on 14 vertices. Its complement is a perfect matching $M$.

Let $N$ be the unsigned 14-by-84 vertex-edge incidence of $L$. We have recovered, without choosing labels in advance,

```math
C=N^\mathsf{T}N,\qquad NN^\mathsf{T}=11I+J-M.
```

## Why the mixed equations follow

The second matrix is invertible with eigenvalues $24,10,12$. Since $B$ commutes with $C$, it preserves the image of $N^\mathsf{T}$. Write

```math
BN^\mathsf{T}=N^\mathsf{T}R.
```

The induced matrix $R$ has row sum 12 and commutes with $NN^\mathsf{T}$ by the same commutation relation. As $`NN^\mathsf{T}R=NBN^\mathsf{T}`$ is symmetric, so is $R$. Applying $B^2+B=12I+2J-C$ to $N^\mathsf{T}$ and canceling $N^\mathsf{T}$ gives

```math
R^2+R=I+11J+M.
```

Indeed, $2J N^\mathsf{T}$ has every entry 24 and equals $N^\mathsf{T}(12J)$. Hence $S=R-J$ satisfies

```math
S\mathbf1=-2\mathbf1,\qquad S^2+S=I+M .
```

Within each column of $S$ the two entries at the ends of each edge of $L$ sum to an integer by the incidence relation. The graph $L$ is connected with a triangle, so either all entries in that column are integers or all lie in $`\mathbb Z+1/2`$. The diagonal equation for column $i$ is

```math
S_{ii}(S_{ii}+1)+\sum_{j\ne i}S_{ji}^2=1 .
```

A half-integral column gives at least $`-1/4+13/4=3`$. In an integral column, the diagonal term is even and nonnegative, hence zero. There is one nonzero off-diagonal entry, of magnitude one. The column sum forces both it and the diagonal entry to be $-1$. Thus $`S=-I-P`$ for a matching matrix $P$. Squaring identifies $P=M$. This last step matters because the polynomial defining $C$ need not be injective on the interval.

We have proved $`NB=2J-(I+M)N`$. Together with the two incidence identities and the definition of $C$, direct multiplication gives

```math
A=\begin{pmatrix}
0&\mathbf1^\mathsf{T}&0
\\ \mathbf1&M&N
\\ 0&N^\mathsf{T}&B
\end{pmatrix},\qquad
A^2+A=12I+2J .
```

The matrix is symmetric, binary and loopless with row sum 14. This proves sufficiency. The large cliques are intrinsic, which proves the asserted uniqueness. On the incidence space $B$ acts by $`J-I-M`$. On the 70-dimensional kernel of $N$ it has eigenvalues in $`\{3,-4\}`$. The zero trace then gives the spectrum

```math
12^1,\quad 3^{40},\quad 0^7,\quad (-2)^6,\quad (-4)^{30}.
```

### An alternative finite test

In the sufficiency proof the interval was used only for nonnegativity of the quadratic form of $H$ on single coordinate vectors, sums and differences of two different coordinate vectors, and sums of three different coordinate vectors. These integer tests are therefore equivalent to the interval for symmetric integer $B$ with row sum 12. The triple test need only be imposed on independent triples once $E$ is known.

## Recovering the missing edges

Fix the same root in a Conway graph. Each of the 84 outer vertices belongs to seven triangles. Two use one root neighbor each, and the other five lie entirely outside the closed neighborhood. Thus there are 140 outer triangles. Their edge union $D$ is 10-regular. The remaining edges of $B$ form a 2-factor $T$ pairing the labels at each common letter.

**Theorem 2.** Once the 84 pair labels are given, $D$ determines $T$ by linear equations. For a label $ab$ and another letter $c$, let $`d_{ab,c}`$ count the $D$-neighbors of $ab$ containing $c$. If $a,b,c$ are from three different mate pairs, put $`t_a=T_{ab,ac}`$ and define $t_b,t_c$ cyclically. The mixed equations give

```math
2-d_{ab,c}=t_a+t_b,\qquad
2t_a=2-d_{ab,c}-d_{ac,b}+d_{bc,a}.
```

If $b,c$ are mates, the missing label $bc$ instead gives $`t_a=1-d_{ab,c}=1-d_{ac,b}`$. This covers every possible transition. In the first case the sorted triple of $d$ values is exactly one of

```math
(2,2,2),\quad(1,1,2),\quad(0,1,1).
```

Indeed, three transitions would give an outer triangle on shared-letter edges, whose endpoints already have that common letter as a neighbor.

For each four-set of letters let its weight be the number of $D$-edges whose labels have that union. On every triple of letters the sum of the weights of the four-sets containing it is even. For three different axes this sum is the sum of the three $d$ values. If two letters are mates it is the sum of the two defined $d$ values, which agree. Thus the odd-weight four-sets form a binary cycle in the simplicial chain complex on the letters.

These tests retain all prism types. To apply the recovery as a decision test one must still check the recovered transitions are binary and form the required matchings, and that the entire $B$ satisfies the equations. A choice passing the triple tests alone need not work.

### Before the labels are known

There are also constraints on the abstract $D$. For each missing edge $xy$ that belongs to $T$, the sets $N_D(x)$ and $N_D(y)$ are disjoint and the $D$-edges between them form a matching. Indeed the unique common neighbor of $x,y$ is a letter. For $`u\in N_D(x)`$, the pair $u,y$ already has common neighbor $x$, leaving at most one in $N_D(y)$. Interchange $x,y$ for the other side.

There is a two-sided test *linear* in the unknown $T$ for fixed $D$. For $x\ne y$ with $D_{xy}=0$, write

```math
w_{xy}=(D^3+D^2+DTD)_{xy}.
```

Then

```math
8\le w_{xy}\le10\quad(T_{xy}=1),\qquad
12\le w_{xy}\le20\quad(T_{xy}=0).
```

To see this, extend $D$ by zeros on the omitted fifteen points and set $X=A-D$. For an outer $x$, the row of $X$ has four ones. It consists of two disjoint edges in the matching on $N_A(x)$, each joining a letter to one of the two transition neighbors. Expanding $`(A-X)A(A-X)+(A-X)^2`$ on the outer block using the full graph equation gives

```math
DBD+D^2=12J+12D-12T+
\left.X(A+I)X\right|_{\rm outer}.
```

When $x,y$ are nonadjacent in $A$, each of the four neighbors selected at $x$ sees at most two selected vertices at $y$, counting its own position if present. This follows by applying the common-neighbor condition with $y$. Hence the final term is between zero and eight.

For a transition $xy$ with shared letter $a$, the two selected sets contain $`\{a,y\}`$ and $`\{a,x\}`$ respectively. These give four entries of $A+I$. The two remaining neighbors at $x$ both touch $x$ and neither touches $a$, giving two more entries. The other direction contributes two as well. Between the two remaining edges there are at most two cross-edges, since each already belongs to its triangle at $x$ or $y$. This proves both bounds.

The middle term $DTD$ cannot simply be dropped from the lower bound. A count of walks through retained neighborhoods still uses the original adjacency between them. For an illustration at degree 22, in [Djematene's second graph of automorphism group order 108](https://github.com/amazing-source/strongly-regular-graphs-research/blob/364592cf3bcbd4359d95a850780006211b028a35/papers/srg243_eight/supplement/graphs/new243_trade_aut108_b.edges) take root 0 and the nonedge 69,172. The corresponding $D$ has degree 18. Here $`(D^2)_{69,172}=0`$, $`(D^3)_{69,172}=18`$ and $`(DTD)_{69,172}=10`$. The number 18 alone fails to distinguish that nonedge from the possible range for a missing edge. The two-sided test does not assert unique recovery of $T$ from unlabelled $D$.

## Remaining question

The interval criterion replaces the pair matching and all codegrees by a constraint on one integral matrix. The triangle recovery instead gives necessary constraints before and after choosing the labels. Neither argument decides whether any admissible matrix exists. No independent review or Lean verification is claimed.
