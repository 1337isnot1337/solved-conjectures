# When the forbidden clique size varies

OpenAI Codex and Cinna Davis, 27 December 2026.

Here the constants are absolute. Write $`L=k-2`$, where $`3\le k\le n`$.
Let $`F_k(n,D)`$ be the minimum number of edges in an $`n`$-vertex
$`K_k`$-saturated graph of maximum degree at most $`D`$, or infinity if none
exists. A graph is $`K_k`$-saturated if it is $`K_k`$-free and adding any
missing edge creates a $`k`$-clique. Write $`M_k(n)`$ for the smallest
possible maximum degree.

**Theorem.** Uniformly in $`k,n`$,

```math
 \sqrt{Ln/3}\le M_k(n)\le 201\sqrt{Ln}.
```

For integer $`200\sqrt{Ln}\le D\le n-1`$,

```math
 \frac{Ln^2}{6D}\le F_k(n,D)\le 30000\,\frac{Ln^2}{D}.
```

This gives the order for growing $`k`$ in the degree problem studied by
[Hanson and Seyffarth and by Alon, Erdős, Holzman and Krivelevich](https://web.math.princeton.edu/~nalon/PDFS/aehk1.pdf#page=17).
For fixed $`k`$ the latter authors' Theorem 7 gives an upper bound with
a coefficient of order $`k`$ on $`\sqrt n`$. Their Theorem 6 compares the
edge counts for fixed $`k`$ and power-law degree bounds. We do not obtain
the asymptotic constant in the Hanson–Seyffarth problem. This result
is independent of the ordered cycles proof of Conjecture 1.

## Lower bounds

Every nonneighbor of a vertex $`v`$ has at least $`L`$ common neighbors
with $`v`$ by saturation. Counting walks of length two gives
$`d(v)(D-1)\ge L(n-1-d(v))`$. In particular $`D\ge L`$, since any vertex
with a nonneighbor has degree at least $`L`$. Hence

```math
 d(v)\ge \frac{L(n-1)}{D+L-1}\ge \frac{Ln}{3D}.
```

This gives both lower bounds. It is the common-neighbor argument of
[Alon et al., Theorem 4](https://web.math.princeton.edu/~nalon/PDFS/aehk1.pdf#page=13).

## An array of cliques

Assume $`200\sqrt{Ln}\le D\le n-1`$ and put $`m=\lceil56n/D\rceil`$.
We use circular distance on $`\mathbb Z/m\mathbb Z`$. An index is a pair
$`p=(a,b)`$ of residues. Its support is $`\{a,b\}`$, possibly a singleton.

Join two indices in an auxiliary graph only when their supports are
disjoint and the two coordinate distances are one of these two types.

* For type 1 the first distance is at least three and the second is one.
* For type 2 the first distance is one and the second is at least three.

This graph is triangle-free. In a triangle some two edges would have
the same type. In the coordinate where they have distance one, the
remaining edge would have distance zero or two. Neither is allowed.

At each index $`p`$ put a graph on $`9L`$ vertices $`(i,u_1,u_2)`$ with
$`i\in[L]`$ and $`u_1,u_2\in\mathbb Z/3\mathbb Z`$. Two vertices at this
index are adjacent exactly when their rows $`i`$ differ. Its largest
cliques have one vertex in each row.

Between nonadjacent indices put no edges. For each edge of the auxiliary
graph choose either orientation. On an edge of type $`s`$ directed from
$`p`$ to $`q`$, join $`(i,u_1,u_2)`$ at $`p`$ to $`(j,v_1,v_2)`$ at $`q`$ exactly
when

```math
 v_s=u_s+\mathbf 1_{i=j}\pmod 3. \tag{1}
```

A clique using two indices has at most $`L+1`$ vertices. Indeed, if it
uses $`h\ge2`$ vertices at the first index, their rows are distinct.
If their values $`u_s`$ agree, only the other $`L-h`$ rows are available
at the second index. If the values differ, an allowed row $`j`$ must
be a chosen row, and all values except the one at $`j`$ agree while
that one differs. When $`h\ge3`$ this specifies at most one row. When
$`h=2`$, allowing both rows would require the two values to differ by
both $`1`$ and $`-1`$ modulo three. Thus again at most one row is available.
The cases $`h=0,1`$ follow from the row bound. Triangle-freeness rules
out any clique using more than two indices.

## Filling out the order

The array has $`9Lm^2\le n`$ vertices since $`m\le57n/D`$ and $`D^2\ge40000Ln`$.
Add the remaining vertices as an independent set split as evenly as
possible among groups $`X_i`$ indexed by residues $`i`$. A vertex in $`X_i`$
is joined to all vertices at every index whose support contains $`i`$,
and to no others. No two such indices are adjacent. Thus a clique
containing an added vertex also has size at most $`L+1`$.

Extend this graph to a maximal $`K_k`$-free graph by adding edges.
We bound the final degrees by identifying pairs that can never be
added. For each such pair we find a common $`L`$-clique in the initial graph.

**Two added vertices.** For vertices in $`X_i,X_j`$ use the index $`(i,j)`$,
also when $`i=j`$.

**An added vertex and an array vertex.** Let the first be in $`X_i`$ and
the second at $`p=(a,b)`$. Suppose $`i`$ is at distance at least four
from both $`a`$ and $`b`$. Choose $`b'=b\pm1`$ different from $`a`$.
Then $`(i,b')`$ is adjacent to $`p`$ by type 1 and contains $`i`$ in its
support. In every row of this index, (1) with the array vertex fixes
only one of the two residues, regardless of orientation. Choosing one
such vertex per row gives the common clique.

**Two array vertices.** Let their indices be $`p=(a,b)`$ and $`q=(x,y)`$,
with every distance between the two supports at least four.
Choose $`x'=x\pm1`$ different from $`y`$, and $`b'=b\pm1`$ different from
$`a`$. Then $`z=(x',b')`$ has support disjoint from both supports and
is adjacent to $`p`$ by type 1 and to $`q`$ by type 2. In each row at
$`z`$ the two constraints (1) fix **different** residues, so both are
met by a single vertex. These $`L`$ vertices form the common clique.

## Counting

An added vertex has neighbors at at most $`14m`$ indices, since either
coordinate must be within three of its group label. Thus its degree is
at most $`126Lm`$. At an array vertex, at most $`28m`$ indices can supply
array neighbors, including its own index, and at most 14 groups can
supply added neighbors. The degree is at most

```math
 252Lm+14(n/m+1)\le D.
```

Indeed $`252Lm\le252\cdot57Ln/D\lt D/2`$, $`14n/m\le D/4`$ and $`14\le D/4`$.
The edge count is at most

```math
 126Lmn + \frac12(9Lm^2)(252Lm)
 \le252Lmn \le 30000\,Ln^2/D,
```

using independence of the added vertices and $`9Lm^2\le n`$.

Taking $`D=\lceil200\sqrt{Ln}\rceil`$ gives the upper bound for $`M_k(n)`$
if $`D\le n-1`$. Otherwise a complete $`(k-1)`$-partite graph with all parts
nonempty is saturated and has maximum degree at most $`n-1\lt D`$.
This finishes the proof.
