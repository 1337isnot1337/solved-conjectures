# Three coordinate patterns for an unmarked triangle at nine equal ports

Consider the [unmarked triangle alternative](THE-TRIANGLE-ALTERNATIVE-FOR-TWO-DISJOINT-ODD-CYCLES.md). The graph is simple, the root $`z`$ has nine distinct neighbors, every ordinary vertex has degree five, and every cut having at least two vertices on each side has size at least eight. The ordinary vertices split into $`A,B`$. Their only edges within either class form a triangle $`T=\{t_1,t_2,t_3\}\subset A`$. Exactly four vertices of $`A`$ own root ports, all outside $`T`$. Denote those four vertices by $`M=\{a,b,c,d\}`$, and put $`U=A\setminus(T\cup M)`$. All root edges must point outwards. In a modulo-three orientation each quintic vertex has outdegree one or four.

Write $`N`$ for the cross neighborhood in $`B`$ and put

```math
 R_i=N(t_i),\qquad R=R_1\cup R_2\cup R_3,\qquad
 \rho(L)=\min_{S\subseteq U}\bigl(|N(S)\cup L|-|S|\bigr).
```

**Suppose $`\rho(R)=6`$. If the root prescription fails, the four marked vertices have one of the following three patterns of coincident projected lines.** The columns can be reordered and the four marks relabelled. Within a column a slash separates distinct lines.

| First triangle coordinate | Second triangle coordinate | Third triangle coordinate |
| --- | --- | --- |
| a / b / cd | c / abd | abc / d |
| a / bcd | b / acd | ab / cd |
| ab / cd | ac / bd | bc / ad |

In each of the first two rows there are **two distinct cuts of size twelve**, each containing two triangle vertices, three marked vertices and all the cross neighbors of those five. In the second row there is also a nine-edge shore containing $`c,d`$ and their cross neighbors, with no triangle vertex. In the third row the three coordinates give the three perfect matchings of the four marks. The result restricts the matching ranks and does not assert realizability of any row by a failing graph. The case $`\rho(R)=5`$ remains separate. The [eleven-port sewing argument](SEWING-AN-ELEVEN-PORT-TRIANGLE-SHORE.md) already handles $`\rho(R)=4`$.

## How the planes and lines arise

Here $`|B|-|U|=6`$. Every nonempty $`S\subseteq U`$ has $`|N(S)|-|S|\ge2`$ since the cut of $`S\cup N(S)`$ has size five times this surplus. Thus every pair of distinct members of $`B`$ can be reserved while matching all of $`U`$. More generally, $`\rho(L)`$ counts the maximum number of extra slots with neighborhood $`L`$ that can be matched alongside $`U`$. For several groups of identical slots, Hall's theorem tests the total multiplicity of every collection of groups against the rank of their union.

Use the field of rational functions with one independent variable per ordinary $`U,B`$ edge. Let $`X`$ be the matrix with those variables in its adjacency positions and zeros elsewhere, with rows indexed by $`U`$. The rank of any submatrix equals its maximum matching size, because different matching terms in a determinant give different monomials. In the six-dimensional quotient $`V`$ of the coordinate space on $`B`$ by the row span of $`X`$, the images of the coordinate vectors indexed by $`L`$ span a space of dimension

```math
 |L|+\mathop{\mathrm{rank}} X_{U,B\setminus L}-|U|=\rho(L).
```

The equality follows from the matching deficiency formula on $`U,B\setminus L`$. For a set $`I\subseteq T\cup M`$ of named vertices, write $`F(I)=\rho(N(I))`$. A set $`S\subseteq U`$ attaining this rank gives a real vertex set $`Y=S\cup I\cup(N(S)\cup N(I))`$. With $`m=|I\cap M|`$ and $`k=|I\cap T|`$ its cut size is

```math
               |\partial Y|=5F(I)-3m-k^2 .                    \tag{TC1}
```

To see this, the numbers of cross edges from $`U`$, a mark, and a triangle vertex are five, four and three respectively, and the named vertices induce $`\binom{k}{2}`$ triangle edges. A nonempty $`I`$ puts several vertices inside $`Y`$. Its exterior contains the root, and even when it consists solely of that root its width is nine. Thus every such right-hand side is at least eight.

Orient $`B`$ with one outgoing edge per vertex. Match each vertex of $`U`$ to its incoming edge. A mark can take zero or three further incoming ordinary edges in addition to its root edge. If all six unmatched $`B`$ vertices send to the triangle and $`\rho(R_i)=3`$, Hall allows three of them to occupy all three distinct neighbors of $`t_i`$ and the other three to use $`R`$. This gives an orientation by the [triangle transfer criterion](THE-TRIANGLE-ALTERNATIVE-FOR-TWO-DISJOINT-ODD-CYCLES.md#matching-towards-the-triangle). Consequently in a failing graph all three $`R_i`$ span planes $`V_i`$ of dimension two. Their joint rank six gives $`V=V_1\oplus V_2\oplus V_3`$.

Each mark $`h`$ has $`F(\{h\})\ge3`$ by (TC1). Give it three incoming slots and give three to the union of any two triangle neighborhoods. If their joint rank is six, Hall matches them all; the triangle vertex omitted from the choice has all three spokes outgoing, which again suffices. In a failing graph this joint rank is at most five. Thus the projection of the span of $`N(h)`$ onto each plane $`V_i`$ has dimension at most one. Its own dimension is at least three, so its span is exactly the direct sum of a line $`\ell_{hi}`$ in each plane. If the spans for two marks have joint rank six, give each mark three incoming slots and send all triangle spokes outwards. This also extends. Therefore every two marks agree in at least one coordinate line.

## Completing a constant coordinate

Suppose all four marks agree in coordinate $`i`$. Their spans together with the other two triangle planes have rank five. Apply (TC1) with $`m=4,k=2`$ to obtain a nine-edge shore $`Q`$. Its only intraclass edge joins its two triangle vertices. Six ports have distinct owners in $`A\cap Q`$, the four root owners and the two triangle vertices. The other three lie in $`B\cap Q`$; their owners can repeat. The $`A`$ class inside $`Q`$ is larger by one.

All nine ports of $`Q`$ can point inwards by the [larger-class one-edge matching](BIPARTITE-INTERIORS-AT-NINE-EQUAL-PORTS.md#one-additional-edge-within-the-larger-class). Here every nontrivial ordinary cut of its cap still has width at least eight, since the opposite shore in the original graph contains the exterior of $`Q`$. The proof works unchanged for repeated owners among the three $`B`$ ports: choose a repeated owner as the exceptional $`v`$. Its quota $`1-u_v+3`$ is positive, all other quotas are nonnegative, and every set containing $`v`$ owns at least two ports. The only possible Hall failure in that argument had exactly one. All vertices of the larger class have ordinary cross neighbors: each has at most one port and at most one intraclass edge.

Put $`A'=A\setminus Q,\ B'=B\setminus Q`$. Their sizes are equal. Every neighbor of a $`B'`$ vertex lies in $`A'`$ or is the root. If $`X\subseteq B'`$ has fewer than $`|X|`$ ordinary neighbors, incidence counting forces all five $`B`$ root links to meet $`X`$, exactly $`|X|-1`$ neighbors, and all incidences of those neighbors to return to $`X`$. This is a cut of size five with at least five distinct vertices inside, and $`z,Q`$ outside. Hence the exterior classes have a perfect matching. Direct its edges out of $`B'`$, the other ordinary exterior edges out of $`A'`$, all root edges out of $`z`$ and all nine boundary edges into $`Q`$. These directions agree: each nonroot boundary edge has exterior endpoint in $`A'`$. Each $`A'`$ vertex now has outdegree four and each $`B'`$ vertex outdegree one. This completes the physical orientation whenever a coordinate is constant.

## A cut test for every set of independent increments

For the four labelled marks, one column of the table is a set partition of their four projected lines by equality. Once the three partitions are fixed, $`F(I)`$ is the sum of three integers: in coordinate $`i`$ use two if $`t_i\in I`$; otherwise use the number of different lines seen among the marks in $`I`$, truncated at two.

Take disjoint sets of labels $`D,I_1,\ldots,I_l`$, where $`l\ge2`$ and every $`I_j`$ is nonempty. Put $`r=F(D)`$ and $`d_j=F(D\cup I_j)-r`$. Suppose all $`d_j>0`$ and each pair has joint rank $`F(D\cup I_j\cup I_k)=r+d_j+d_k`$. Choose minimizing sets $`S_j\subseteq U`$ for the individual ranks and put $`B_j=N(S_j)\cup N(D\cup I_j)`$. Call $`|B'|-|S'|`$ the excess for any pair of such vertex sets. The intersection of two pairs has excess at least $`r`$, and their union at least $`r+d_j+d_k`$; since their excesses add to the sum of those two bounds, both are equalities. Every higher intersection also has excess $`r`$. Indeed, combine an intersection already known to have excess $`r`$ with the next pair; the new union has excess at least $`r+d_j`$ and the new intersection has excess at least $`r`$.

On each side take the vertices with at least two memberships among the chosen sets. This part has excess $`r`$ by inclusion–exclusion, and those with just membership $`j`$ have excess $`d_j`$. Add the labels $`I_j`$ to that exclusive part and call the resulting shore $`Y_j`$. Every edge from its $`A`$ vertices to a $`B`$ vertex outside $`Y_j`$ lands at a vertex with at least two memberships. Let $`e_j`$ count these edges and write $`m_J=|J\cap M|,\ k_J=|J\cap T|`$. Subtracting twice its internal edges as in (TC1) gives

```math
 |\partial Y_j|=5d_j-3m_{I_j}-k_{I_j}^2+2e_j\ge8 .
```

Both shores are nontrivial since $`d_j\ge1`$ and another arm and the root lie outside. The multiply covered $`B`$ vertices have only $`5r`$ incidences left after supplying all five ordinary edges of each multiply covered $`U`$ vertex. The labels in $`D`$ also send all their cross edges there. The disjoint exclusive parts therefore satisfy

```math
 \sum_j\max\left(0,\left\lceil
 \frac{8-5d_j+3m_{I_j}+k_{I_j}^2}{2}\right\rceil\right)
 \le 5r-4m_D-3k_D .                                         \tag{TC2}
```

The [standalone verifier](verify_three_triangle_patterns.py) enumerates the three partitions of four marks, retaining pairwise agreement and identifying permutations of the marks and coordinates. This gives 25 patterns. Testing (TC1) on all nonempty label subsets and (TC2) on the eligible choices among 14,820 labelled anchors and unordered collections of disjoint arms leaves 13. Excluding constant coordinates leaves the three displayed rows. The verifier requires only Python 3.10 or later.

Every triple of marks agreeing in coordinate $`i`$ gives a cut by choosing those three marks and the two triangle vertices other than $`t_i`$ in (TC1). Its width is $`25-9-4=12`$. Distinct coordinates give distinct shores since they contain different pairs of triangle vertices. In the second row, $`c,d`$ agree in all three coordinates; together they have rank three and alone give width $`15-6=9`$. In the last row the six distinct lines can be indexed by the six pairs of marks. Each plane is spanned by the two lines for its pair of opposite edges in the complete graph on four marks. Each marked space is spanned by its three incident edges.
