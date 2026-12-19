# Affine matchings cannot join eleven rook grids

**Partial theorem for [Conway's problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352).** Suppose an $\mathop{\mathrm{SRG}}(99,14,1,2)$ is partitioned into eleven induced three-by-three rook graphs. Label the rows and columns in each grid by the field with three elements. Then some matching between two grids is **not** affine in these coordinates.

This excludes even the mixed affine case, where the matchings can preserve zero, one or two of the rook directions. There is no conclusion yet for arbitrary permutations of nine sites or graphs without the partition. No symmetry of the whole graph is assumed. This is a written argument with a finite check by worker c9910 on 12 December 2026, without independent review or formal verification.

[Benjamin Baker, section 3.5](https://arxiv.org/abs/2610.22299) studies eleven grids. [Dilan Djematene, note 104](https://github.com/amazing-source/conway99-c1/blob/18d4c08187065dbde2c0707c5364734ee64c67de/notes/104_TISSU_DE_GRILLES.md) excludes the case of entirely isomorphic and anti-isomorphic interfaces. [Harrison Pedrero, section 2](https://github.com/harrisonpedrero/conway-99-graph/blob/d867fb0bc52dbcdeaf23a57020d141ae83391b4f/proofs/07_naked_squares_and_hexagons.md) bounds mutually anti-isomorphic grids by four. We use [Cinna Davis's invariant-direction obstruction and six switching classes](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/grids-and-triangles/affine_grids.md). The remaining finite step is in [check_affine.py](check_affine.py).

## 1. Paths between two grids

Assume all matchings affine. The two rook directions in a grid are called positive. The other two directions in the affine plane over $\mathbb F_3$ are negative. We can change charts by any affine map, carrying these signs along. Each pair of grids is joined by a perfect matching by the [one-neighbor property](README.md#counting-the-unselected-lines). Write $P_{ij}$ for the permutation matrix from grid $j$ to grid $i$, and $R_i$ for internal adjacency. The off-diagonal block equation is

```math
\sum_{k\ne i,j} P_{ik}P_{kj}
=2J_9-P_{ij}-R_i P_{ij}-P_{ij}R_j .
```

Identify $j$ with $i$ along the direct matching. The nine summands become permutations $h_k$ on the same plane. These are the maps around the triples of grids, also called holonomies. Starting elsewhere on a triple conjugates the map by transport along an edge. Reversing the circuit inverts it. Write $c$ for the number of shared positive directions of the two grids after identification. Call a pair **anti** when $c=0$. For each starting point $x$, the nine images $h_k(x)$ have the following multiplicities.

* The point $x$ occurs once.
* For $y\ne x$ the count is zero, one or two according as the direction of $y-x$ is positive in both, one or neither grid.

Thus the nine fixed-point counts sum to nine. For an anti pair every output occurs exactly once at each input.

Here are two consequences used throughout.

1. If the linear part of a triple has no eigenvalue one, its affine displacement as $x$ varies covers the whole plane. Thus all three edges of that triple are anti. Conversely, on an all-anti triple transport interchanges the positive and negative direction sets, so it fixes no direction and the affine map has exactly one fixed point.
2. For an anti pair the linear parts of any two of its nine paths must agree on a nonzero vector. Otherwise their difference is invertible and the affine maps agree at some point. In particular, their permutations on the four directions agree somewhere.

## 2. A local multiplicity restriction

Write $B_{ij}$ for the two-by-two linear part of $P_{ij}$. For each pair $ij$ consider the nine matrices $B_{ik}B_{kj}$. For any fixed nonzero **dual** vector, the multiplicities of its images under the inverse transposes of these matrices are divisible by three. Indeed, use the complex characters of the plane with cube-root values. A matching sends a character to the character indexed by the inverse transpose times a cube root of unity. Internal rook adjacency acts on a nonconstant character by $1$ or $-2$ according as its kernel is positive or negative. On the right of the block equation the only possible term thus has coefficient $-3,0$ or $3$ times a cube root. In each output character the number of terms on the left is divisible by three, since an integral combination of the three cube roots vanishes exactly when their three coefficients agree.

We claim that either each distinct matrix occurs a multiple of three times, or we have the following exception. On the three ways to split four directions into two unordered pairs, all six permutations occur, with one parity occurring twice each and the opposite parity once each.

To see this, work with the inverse transposes. Remove triples of identical matrices. In the residual multiset of size three, six or nine every matrix has multiplicity at most two. A singleton must agree with at least two other occurrences on each of four chosen input vectors, one per direction. Distinct linear maps can agree on at most one such vector. Consequently a singleton requires size nine, and then agrees with every other occurrence exactly once, in groups of three. A residue with only doubles is impossible since each fiber of images would have size divisible by six and all matrices would coincide.

Nine distinct invertible matrices cannot agree pairwise on nonzero vectors. Subtract one fixed matrix. The nonzero differences have rank one and pairwise differences have rank one. They must have a common kernel or a common image. Indeed for two rank-one matrices, different kernels and different images would give an invertible difference. Once two kernels differ their images coincide, and every other image must coincide with them. This forces a prescribed value on one common input vector or on one common output covector for all nine invertible maps. There are only six such maps.

If there are doubles, each double can agree with at most four singletons, one per direction. Thus there are at least three doubles. Four doubles would leave just one singleton. In each direction that singleton joins a different double, while the remaining three doubles agree. Two of these doubles would then agree in two directions. With three doubles and three singletons, the singletons must agree together on one input $v$ and meet one double apiece on the other three inputs. Indeed each singleton needs one group with the other two singletons. On $v$ the three doubles also agree. Write $a,b$ for the respective common images of $v$ in the double and singleton classes.

Take an independent input $w$. The two classes have the same three distinct images $Z$ on $w$ and on $w+v$ their image sets still coincide. Thus $Z+a=Z+b$. As $a\ne b$, the set $Z$ is a coset of the direction of $a-b$. It avoids the span of $a$ by invertibility, so $b=-a$. The six linear maps take $v$ to $\pm a$ and $w$ to one of the three elements of $Z$. On projective directions they all take the direction of $v$ to that of $a$, with all six bijections of the remaining three directions. Their actions on the three splits are therefore all distinct, with multiplicities two on one parity and one on the other. The dual directions correspond to physical directions by taking kernels, so this gives the claim.

The determinant sign over $\mathbb F_3$ equals the parity on the four directions and also the parity on the three splits. For example coordinate interchange and a shear generate the linear group and give a transposition and a three-cycle respectively. In either multiplicity case the number of negative-determinant triples through any edge is divisible by three.

## 3. Switching classes

Use the following result of [Davis](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/experiments/workspace/grid_signs.py). For symmetric edge signs on eleven labels, suppose each edge belongs to a multiple of three triangles of negative product. Up to relabelling and switches at individual vertices there are six possibilities. Write $D(X)$ for the triples containing at least two elements of a four-set $X$. Representatives of the negative triple systems are

```math
\varnothing,\qquad D(X),\qquad D(X)\cup D(Y)
```

and their complements, where $X,Y$ are disjoint four-sets. Indeed signing just the edges inside the indicated four-sets negatively realizes the first three, and reversing all signs realizes the complements. Each satisfies the divisibility condition. Their sizes $0,46,92,165,119,73$ distinguish the six classes in Davis's enumeration.

Apply this to the determinant signs. Also, if a common direction is preserved around all closed walks, the dual kernel direction is invariant, excluded by [Davis's character argument](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/grids-and-triangles/affine_grids.md). We will use both facts on root-normalized charts, meaning that all matchings to a chosen root are identity. A common direction in those charts is precisely one preserved by all transports.

One other special case can be dismissed directly. If every pair is anti, every transport preserves the split into positives and negatives as an unordered split. In root charts the linear parts therefore lie in a group of order 16, the preimage of the split stabilizer in $S_4$. On an anti pair two path matrices with equal determinant must then be equal. Their ratio has determinant one and eigenvalue one by Section 1, so is the identity or has order three. Only the first is possible. Among the ten nonroot labels find a triangle of edges with the same determinant by the two-color triangle Ramsey bound. For each of these labels the two maps from the others to that label have identical linear part, by applying the preceding observation on its pair with the root. Since reverse edges have inverse matrices, the common matrix must be an involution or identity. Over $\mathbb F_3$ it has an eigenline. This contradicts the absence of invariant directions around each triangle with the root.

## 4. Groups with anti pairs between them

We first handle a configuration that arises twice. Suppose the labels fall into at least two groups, every intergroup pair is anti, and every intragroup pair has $c=1$. Suppose further that each triple meeting exactly two groups has negative determinant. We show this is impossible.

For such a triple, its linear holonomy has eigenvalue one by the intragroup edge. Its determinant is $-1$, so it is a reflection $B$ with eigendirections $U$ for $+1$ and $V$ for $-1$. Across the intragroup edge the reflection must take one positive pair of directions to the other, since the other two matchings are anti. As a permutation of directions it swaps the two exclusive directions and fixes the common positive and common negative. These two fixed directions are $U,V$ in some order. The affine displacement set is a coset of $V$. If $V$ is the common positive, this coset must miss that direction and there are no fixed points. If $V$ is the common negative, only the coset through zero avoids the two forbidden nonzero vectors in the common positive direction. There are then three fixed points.

Consider an anti edge between groups of sizes $s,t$. Of its nine triples, $11-s-t$ are all-anti, giving one fixed point each. The others, $s-1$ from the first group and $t-1$ from the second, are of the reflection type just studied. Transport all these reflections to the first endpoint. The eigendirection $V$ is positive there for a zero-fixed-point triple from the first group or a three-fixed-point triple from the second. It is negative for the other two combinations, since transport to the other group interchanges signs.

All these reflections on the same anti edge have the **same sign** of $V$ at the first endpoint. Indeed any two agree on some nonzero vector by Section 1. As both are involutions, they also agree on its image. Hence they coincide or share an eigenvector of the same eigenvalue. Either possibility gives the claim, since $U$ and $V$ have opposite signs. Thus one group contributes only zero-fixed-point triples on this edge and the other only three-fixed-point triples. The fixed-point sum of nine forces

```math
s-1=2(t-1)\quad\text{or}\quad t-1=2(s-1).
```

If one group is a singleton all are, already excluded. Three positive numbers cannot be pairwise in ratio two, so there are just two groups, of sizes seven and four. On a pair within the smaller group each of the seven labels in the larger group now gives three fixed points, contradicting the sum of nine.

## 5. All 165 triangle determinants negative

On any non-anti pair every triple has affine displacement a coset of the negative-eigenvalue direction $V$ of a reflection. Two shared positive directions are impossible. Indeed a coset missing zero must hit a forbidden vector along at least one of the two directions. Every triple would have three fixed points. So every non-anti pair has just one common positive direction $D$. A displacement coset missing zero must be parallel to $D$. A coset through zero cannot be parallel to $D$. Thus there are exactly six zero-fixed-point and three three-fixed-point maps on this pair.

The latter three all have the same linear part by Section 2. The exception there requires both determinant signs, and none of the six others can have the same image direction $V$ of $B-I$. The three maps therefore have three distinct offsets in a common direction $V$, since the same map twice would repeat a fixed point. At each input their displacements are exactly $0$ and the two nonzero vectors of $V$.

In fact $V$ is the common negative direction. For any of the other six maps, changing the input by a nonzero vector $v$ in $D$ changes the displacement by $-2v=v$. Their displacement multiset is independent of the input after subtracting the three known values. It must therefore be constant on each coset of $D$. Before subtraction the three directions other than $D$ have nonzero-vector multiplicities one, one and two. Each coset off $D$ meets all three. Only subtracting from the common negative direction makes these multiplicities equal.

Consequently if two edges of a triple are non-anti, so is the third. The image direction of $B-I$ transports consistently around the triple by conjugacy and inversion. It is positive at both ends of each of the two edges in the zero-fixed-point case, and negative at both ends in the three-fixed-point case. The last edge cannot interchange signs. Hence non-anti adjacency with equality is an equivalence relation. Multiple classes are excluded by Section 4.

In the single-class case fix a grid $i$. Join two of the ten other labels if their triple with $i$ has zero fixed points. This graph is six-regular and therefore connected. Across each of its edges the common positive directions on the corresponding pairs at $i$ coincide by the same displacement argument. Thus at each grid a single direction is common to all its interfaces. These directions are carried to one another, contradicting Davis's invariant-direction obstruction.

## 6. An invariant split

Suppose a split of the four directions into two pairs is preserved by all transports in root charts. In this section the linear parts all belong to its order-16 stabilizer. In particular two equal-determinant paths across an anti pair have equal linear parts, as in Section 3. Also the six-permutation exception in Section 2 is impossible.

A grid is of the first kind if its positive pair is one of the two parts of the split, and of the second kind if it uses one direction of each part. A pair of different kinds always has $c=1$.

### Excluding all-anti triples

If every grid is of the first kind, pairs have $c=0$ or $2$. The pairs with $c=2$, together with equality, form equivalence classes. Indeed a triple with exactly one anti edge would interchange the split parts around the circuit, contradicting the non-anti edges. Suppose there are at least three classes and one has size at least two. Take an edge from this class to another. Among its nine triples there are both all-anti triples and triples involving just two classes. Their linear parts respectively interchange and preserve the split parts. Thus the two types must have opposite determinant signs, constant within each type by equality of equal-determinant paths. Each all-anti triple gives one fixed point. If the two-class triples have negative determinant, they are reflections with three fixed points each, since the edge with $c=2$ forbids a displacement coset missing zero. If positive, their linear parts are identity by the absence of elements of order three in the stabilizer, so they have zero or nine fixed points. Neither alternative can give a sum of nine. All singleton classes were excluded in Section 3. This leaves at most two classes and hence no all-anti triple.

If both kinds occur, record for each edge whether it swaps the two parts. Every triple containing an edge between different kinds has even swap parity by the required eigenvalue one. Every other triple also does, by adding its three triangles through a fourth vertex of the opposite kind modulo two. Thus there cannot be an all-anti triple of the first kind.

For the second kind, identify the charts so their positive directions are the same marked element of each part. The parity of a direction permutation on such an edge is odd exactly for $c=1$. Indeed swapping the two parts while matching the marks is even, and flips within the parts account for the parity. Every all-anti triple of this kind has positive determinant. On any of its edges, every other positive-determinant triple must also be all-anti, since its linear part agrees and fixes no direction. If a grid of the first kind were present, two of its edges into the triple would have equal determinant sign in these charts. This would give a positive-determinant triple with a non-anti edge, a contradiction.

We are left to consider an all-anti triple with every grid of the second kind. Each fourth label has equal edge signs to at least two of its three vertices. It must be anti to both by the preceding positive-determinant argument. If its remaining sign is positive it is anti there too. Thus all vertices lie on all-anti triples, no pair has $c=2$, and every anti edge lies on an all-anti triple. For the last assertion two vertices outside the original triple have a common anti neighbor in it. A pair with $c=1$ to a common label cannot be anti to one another, since that would give a positive triple on an anti edge without three anti edges. Hence $c=1$ pairs with equality are equivalence classes. Between classes the edges are anti, and triples meeting just two classes have negative determinant. Section 4 excludes this.

### Two disjoint systems of negative triples

Every triple now has eigenvalue one. Its linear part is identity for positive determinant and a reflection for negative determinant. No triple can swap the split parts, so in root charts each edge preserves each part separately. On each part take the edge sign recording whether the two directions are interchanged. The two systems of triples with negative product are disjoint, since a reflection interchanges just two directions and the identity none. Each has a multiple of three triples at every edge by Section 2. If one system is empty, root normalization makes every edge preserve each of the two corresponding directions, already excluded.

By Section 3 the only sizes for the two nonempty systems, up to interchange and excluding the total 165 treated in Section 5, are $(46,46)$ and $(46,73)$. In either case one system is $D(X)$ for a four-set $X$ and the other contains no triple with two points in $X$. In particular for distinct $i,j$ in $X$ every third label gives a reflection swapping the two directions of the first part. For $i$ in $X$ and $k$ outside $X$, precisely the three third labels $j$ in $X$ other than $i$ give such reflections. Their linear parts, based at $i$, agree by Section 2.

Normalize at a root outside $X$. Taking $k$ equal to this root shows that the matrices $B_{ij}$ for distinct $i,j$ in $X$ are a single reflection $L$, using also that inverse reflections equal themselves. For any $k$ outside $X$, the products

```math
B_{ij} B_{jk} B_{ki}=L B_{jk} B_{ki}
```

are independent of $j$ in $X$ other than $i$. Varying $i$ shows $B_{jk}$ is constant for $j$ in $X$. Thus for any pair within $X$ all nine holonomies have the same linear part $L$, using $L^3=L$ for triples inside $X$. The pair must be anti. Otherwise either the image of $L-I$ is a forbidden positive direction and no holonomy can have a fixed point, or a forbidden direction is different from that image and all nine holonomies must have three fixed points. This produces an all-anti triple inside $X$, the required contradiction.

## 7. Finite check for the remaining direction permutations

It remains to exclude transports with no common invariant split or direction and fewer than 165 negative-determinant triangles. This check involves only small permutations and modular linear algebra. It does not require the grid sites, a distinguished triangle of vertices, or a symmetry assumption.

Number the grids from zero to ten and normalize on grid 10. A permutation of four objects acts on their three splits. Label the splits by $\mathbb F_3$. The induced edge map from $j$ to $i$ takes the form

```math
b\longmapsto s_{ij} b+t_{ij},\qquad
s_{ij}=\det B_{ij}\in\{1,-1\}.
```

Indeed all six permutations are affine on three symbols, with slope equal to parity. Let $S,T$ have these entries off the diagonal and zero diagonal. The root signs are positive and the root row and column of $T$ vanish. Also $t_{ji}=-s_{ij}t_{ij}$. Use the signs in Section 3 with the root outside the indicated four-sets. For the complements reverse just the signs between nonroot labels. These are all needed choices because signing triangles determines the edge signs after normalization.

For each pair, the nine two-step translations are $t_{ik}+s_{ik}t_{kj}$ for $k\ne i,j$. The number with each value is divisible by three by Section 2, including the exception where each value occurs three times. Thus their sum and sum of squares vanish in the field. These tests give

```math
ST+T(J-I)=0,\qquad (T^T T)_{ij}+t_{ij}^2=0.
```

The first identity has automatic diagonal by reversal. For the second, using the root as an endpoint first gives zero sums of squares in each row and column. For a nonroot pair, omitting $i,j$ then subtracts $2t_{ij}^2$ from the two square sums, and the cross term is $-2(T^T T)_{ij}$ by reversal. We enumerate every vector in the ternary linear kernel and test the quadratic equations. A solution with one split fixed by all the maps is already excluded by Section 6.

For the other tables, lift the maps on three splits to maps on four directions. Identify the four directions with the vectors of $\mathbb F_2^2$. The three splits pair each vector with its translate by a nonzero vector. Every permutation of the four points has form $x\mapsto Mx+g$, since the affine group has order $4\cdot6=24$. Its action on splits is exactly the action of $M$ on the three nonzero vectors. Thus the table gives $M_{ij}$ and we need only the shifts $g_{ij}$. Root shifts vanish and $g_{ji}=M_{ji}g_{ij}$.

For a pair $ij$, group its nine paths by $M_{ik}M_{kj}$. The check verifies every group has size three, six or nine. In particular the exception in Section 2 does not occur on these tables. Within a group of three the three shifts

```math
g_{ik}+M_{ik}g_{kj}
```

must therefore agree. Solve these linear equations on the 90 binary coordinates. Enumerate the entire kernel and drop the connections with a common invariant direction by Section 3. For each remaining connection require that each distinct two-step permutation on the four directions occurs a multiple of three times at each edge.

Finally, if some path disagrees with the direct map on **all four directions**, that triple has no invariant direction. The pair must be anti. Thus all pairs of two-step maps there must agree somewhere by Section 1. Every remaining connection violates this necessary condition.

### Replay

Run `python3 check_affine.py` here with assertions enabled and NumPy. The [checker](check_affine.py) uses integer arithmetic. The full run on 12 December with Python 3.12.3 and NumPy 1.26.4 gave the following counts.

| Negative triples | Ternary dimension | Tables passing the quadratics | Of these with a fixed split |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 1 | 1 |
| 46 | 2 | 3 | 3 |
| 73 | 2 | 3 | 3 |
| 92 | 13 | 105 | 3 |
| 119 | 14 | 213 | 3 |

The last three columns below are **per table**. Lifts are counted after dropping those with an invariant direction, then after the path multiplicity test, then after the anti-pair test.

| Negative triples | Number of tables | Binary dimension | Lifts | Multiplicity | Anti pairs |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 92 | 96 | 6 | 60 | 12 | 0 |
| 92 | 6 | 10 | 1020 | 12 | 0 |
| 119 | 210 | 11 | 2044 | 12 | 0 |

Together with Sections 3–6 this exhausts the affine construction under the stated partition hypothesis. The computations exclude no non-affine matching assignment.
