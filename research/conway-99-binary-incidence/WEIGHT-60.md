# An even set in a Conway graph has at most 56 points

[Conway's question, Problem 2](https://oeis.org/A248380/a248380.pdf) · [Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Finite check](check_sixty.py) · [Sources and audit](SCREEN-60.md)

**Partial theorem.** Suppose a simple graph has strongly regular parameters $`(99,14,1,2)`$. A nonempty point set meeting every triangle evenly has size in

```math
\{36,40,44,48,52,56\}.
```

No symmetry is assumed. The [earlier bounds](README.md) give these possibilities and 60. Here we eliminate 60. This leaves open the existence of the graph, including the case in which no nonempty even set exists.

The key is a space of differences on five triangles. Over the rationals it has dimension ten. Passing to the integral vectors in its projection makes the binary reduction retain all ten dimensions. We use the geometry of the five triangles to prove that the reduced space is still self-orthogonal. This forces a rank bound on a graph of order sixteen.

## The five triangles

Suppose $S$ is an even set of size 60. Let $A$ be adjacency, $s$ the indicator of $S$ and $`t=(As-7s)/2`$. Each point of $S$ has seven neighbors in $S$, one on each triangle through it. On the 39 other points, $t$ counts the incident triangles meeting $S$. The [weight-60 calculation](FOUR-WORDS.md#1-weight-60) gives

```math
\sum t=210,\qquad \sum t^2=1140,\qquad At=60\mathbf1-22s-8t.
```

On the 39 points the sum of $`(t-5)(t-6)`$ is zero, so there are 24 points $P$ of value five and 15 points $D$ of value six. Each point of $P$ has four neighbors off $S$, all in $P$ since their values sum to 20. Similarly each point of $D$ has two neighbors off $S$, both in $D$. Every edge off $S$ completes to a triangle off $S$.

Consequently $D$ consists of five disjoint triangles with no edges between them. Each point of $P$ belongs to two triangles in $P$. These sixteen triangles form the vertices of a simple cubic graph $G$, with a point of $P$ representing the edge between the two triangles containing it. Thus $P$ induces the line graph of $G$. A triangle in $G$ would give an extra triangle through an edge of the line graph, which is impossible. The graph on $P$ is connected since two 4-regular components would contradict the second eigenvalue 3 of $A$ by interlacing. Hence $G$ is connected.

At each point of $S$ the seven neighbors off $S$ have total value 38, so four are in $P$ and three in $D$. The four in $P$ represent disjoint edges of $G$, since an adjacent pair already has a common neighbor in $P$. Likewise the three points in $D$ are on three different triangles. Call this triple a row. Each point of $D$ occurs in twelve rows. Points on different triangles of $D$ occur together in exactly two rows, by the common-neighbor condition. Rows cannot repeat, since that would give two vertices three common neighbors. Each triangle of $D$ occurs in 36 rows, and each pair of triangles occurs in 18. Thus a prescribed pair is omitted by exactly

```math
60-36-36+18=6
```

rows. Equivalently, each choice of three triangles occurs in six rows.

## A divisibility lemma

Give the points of $D$ integer labels $z$ summing to zero on each triangle of $D$. Extend by zero to all 99 points. Suppose the three labels of every row sum to a multiple of four. **Then all labels are even.**

First suppose only that the row sums are even. Every triangle of $D$ with odd labels has two such labels. If there are $l$ such triangles, the number of rows with two odd labels is $`12l`$ by point counts, and $`8\binom l2`$ by counting pairs of odd labels on different triangles. Hence $`l=0`$ or $`l=4`$. In the latter case the odd support has size eight.

Suppose now $`l=4`$ and use the row sums modulo four. Denote the triangle with no odd labels by $D_0$ and the four others by $D_1,\ldots,D_4$. Mark the unique even point of each of the latter four triangles. There are twelve rows with no odd labels. Each such row contains at least two marked points. The six pairs of marked points each occur twice, so all twelve rows have exactly two marked points and one point of $D_0$.

For each pair of marked points the two completing points of $D_0$ are distinct and have the same label modulo four. Each point of $D_0$ occurs in four of these twelve rows, since it occurs twice with each of four marked points. Thus the equalities link all three points of $D_0$. Their common residue is zero by the triangle sum. It follows that the four marked labels have a common residue, either zero or two.

* If the common residue is zero, the two odd labels on any one triangle are opposite modulo four. Both must sum to zero modulo four with any fixed odd label on a different triangle, because the third label in each row is even and hence zero modulo four. This is impossible.
* If the common residue is two, the two odd labels on each triangle are equal modulo four. Fix two of the four triangles. Among their six rows with $D_0$, two use both marked points and four use two odd labels. There are eight rows in all using an odd label on each of the fixed triangles. The other four use a marked point on another triangle. The sum of the two odd labels would have to be both zero and two modulo four.

This proves the divisibility lemma.

## A ten-dimensional binary subspace

Write $`M=3I-A`$. Let $L$ be the lattice of the labels on $D$ with integer sum zero on each triangle, extended by zero as above. The restriction of $Mz$ to $D$ is $4z$, its restriction to $P$ is zero, and on $S$ it is minus the row sums. Since $`A^2+A=12I+2J`$ and $z$ has sum zero, we have $`AMz=-4Mz`$ and $`M^2z=7Mz`$.

Take all integral vectors in the rational span of $ML$ and denote the resulting lattice by $K$. Its rank is ten because the restriction to $D$ is injective on $ML$. Each element is $`Mz/4`$ for some $`z\in L`$, by restricting to $D$. The lemma makes $z$ even. Thus

```math
K=\{Mz/2:z\in L,\ Mz\equiv0\pmod2\}.
```

In particular, all these vectors are even on $`P\cup D`$. Their pairings satisfy

```math
(Mz/2)^\mathsf T(Mw/2)=7z^\mathsf T w.
```

The odd supports of $`z,w,z+w`$ all have size zero or eight by the first paragraph of the lemma. Hence the first two overlap evenly. The displayed pairing is even.

The reduction $U$ of $K$ modulo two has dimension ten. Indeed an element with every coordinate even can be halved within the same rational span, so the kernel of reduction is exactly $2K$. The space $U$ is self-orthogonal, vanishes on $`P\cup D`$, and lies in

```math
W=\{x\in\mathbb F_2^{99}:Ax=0,\ \mathbf1^\mathsf T x=0\}
```

by the eigenvalue equation and the zero sum. This use of all integral vectors is important, since reducing only a chosen set of generators of $ML$ need not preserve the dimension.

## The binary rank bound

Over the binary field $A$ is symmetric and idempotent. Its characteristic polynomial is the reduction of the integral one with eigenvalues $`14,3,-4`$ of multiplicities $`1,54,44`$, so its rank is 54. The all-ones vector has odd weight and belongs to its kernel. Therefore $W$ is nondegenerate of dimension 44 and its orthogonal projector is $`F=I+A+J`$.

For each $`v\in P\cup D`$, the column $`Fe_v`$ is orthogonal to $U$ because all elements of $U$ vanish at $v$. These columns thus have Gram rank at most $`44-2\cdot10=24`$, by passing to the quotient of the orthogonal complement of $U$ in $W$ by $U$. Their Gram matrix is the principal submatrix of $F$.

Let $H$ be adjacency on $P$ and $C$ adjacency of $G$. Use just $P$ and one point from each of four triangles of $D$. The four extra points contribute an invertible block $`I_4+J_4`$, its own inverse over the binary field. The off-diagonal block is all ones, so the Schur correction is zero. Thus $`I+H+J`$ on $P$ has rank at most 20. Multiplying by the invertible $`I+J`$ of order 24 gives $`I+H`$, as $H$ has row sum four.

With $R$ the unsigned vertex-by-edge incidence of $G$, we have $`H=R^\mathsf T R`$ and $`C=I+RR^\mathsf T`$ in characteristic two. The kernels of $`I+R^\mathsf T R`$ and $`I+RR^\mathsf T`$ are isomorphic via $R$ and $`R^\mathsf T`$. Thus $C$ has nullity at least four, or **binary rank at most 12**.

## The finite obstruction

Return to the real numbers. We have $`RR^\mathsf T=3I+C`$ and $`R^\mathsf T R=2I+H`$. The second eigenvalue of $C$ is at most two. Indeed an eigenvector for a nonprincipal eigenvalue greater than two would map under $`R^\mathsf T`$ to a nonzero vector of sum zero on $P$ with Rayleigh quotient greater than three for $H$, impossible on extending by zero to the graph. The spectral test is equivalently positive semidefiniteness of $`2I-C+J`$.

For each $`Cz=2z`$, this extension of $`R^\mathsf T z`$ attains Rayleigh quotient three and hence is a 3-eigenvector of $A$. At every point of $S$ we get a zero sum. Thus the four matching edges seen by that point must have endpoint sum zero for every such $z$.

Take disjoint edges $e,f$ of $G$ with fewer than two edges joining their endpoint sets. They give two nonadjacent vertices of $P$ with fewer than two common neighbors there. They have none in $D$, so some point of $S$ sees both. Consequently **each such pair must occur in a four-edge matching passing all endpoint-sum tests**.

The [integer checker](check_sixty.py) finds a missed pair in every surviving case. To reproduce it, run `python3 -B check_sixty.py` in this directory.

| Girth | Completions, with repeats | Binary rank at most 12 | Also passing the spectral test | Least number of missed pairs among survivors |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 48,293 | 2,208 | 136 | 60 |
| 5 | 3,863 | 106 | 106 | 4 |
| 6 | 5 | 0 | 0 | — |

Here is why the enumeration suffices. A cubic graph of girth at least seven has $`1+3+6+12=22`$ distinct vertices out to distance three, too many. For each possible girth, label a shortest cycle first. Repeatedly fill the least unfinished vertex, choosing every possible subset of available old neighbors and introducing the remaining needed neighbors with consecutive new labels. This covers every connected completion by relabeling at first discovery. At most two new edges are placed in one step. A shorter cycle created in that step would use one of them or both, so the corresponding old distance checks discard only impossible choices. A completed connected component with fewer than sixteen vertices cannot extend to a connected cubic graph.

For the spectral test the checker eliminates positive diagonal pivots with exact integer row operations, retaining positive row multiples of a symmetric Schur complement. A negative diagonal or nonzero row with zero diagonal contradicts positive semidefiniteness. Zero rows give the free variables for a rational basis of the kernel, which is exactly the 2-eigenspace of $C$. The last test visits every choice of four edges, keeps matchings whose endpoint sums vanish on that basis, and checks coverage of the required pairs.

This contradicts the existence of a size-60 even set. The argument is computer-assisted and has no independent mathematical review or Lean verification.
