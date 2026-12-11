# Parallel edges in a putative Conway graph

An edge in the graph can be moved to the opposite edge of any four-cycle containing it. Call the orbits of this move **classes**. We do not assume that the graph has any automorphisms.

**Theorem.** In a strongly regular graph with parameters $`(99,14,1,2)`$ the following hold.

* Any nonempty union of classes has a multiple of seven edges and has minimum degree at least two on the full vertex set. In fact there are at most two classes, and in the two-class case the degrees in either class have exactly two consecutive values.
* A triangle meets at most two classes. All the class Laplacians commute pairwise.
* If in addition to opposite edges we may move to either other edge of a triangle, there is only one orbit.

The last step of the two-class bound uses a small [integer enumeration](class_bound.py). These are necessary conditions. They leave the existence question open.

## 1. Transport across an edge

Write $`A`$ for adjacency, $`I`$ for the identity and $`J`$ for the all-ones matrix. We have

```math
A^2+A=12I+2J.
```

The graph is connected of diameter two. Its nonconstant eigenvalues are $`3,-4`$, and the projection on the latter is

```math
P=\frac17(3I-A+J/9).
```

The neighbors of each vertex are paired by the edges among them. Every edge is in one triangle, and every nonedge is a diagonal of one square. Every square is induced, since a chord would have two common neighbors.

Color any union of classes red. Use $`f_{xy}=1`$ on a red edge and zero elsewhere, $`d_x=\sum_y f_{xy}`$ and $`L=\mathop{\mathrm{diag}}(d)-f`$. For any triangle $`xyz`$,

```math
d_x-d_y=f_{xz}-f_{yz}. \tag{1}
```

Indeed, the twelve neighbors of $`x`$ outside the triangle match bijectively to the twelve neighbors of $`y`$ outside it. The partner of $`u`$ is the second common neighbor of $`u,y`$, and the reverse rule is the same. The corresponding edges at $`x,y`$ are opposite in a square. Thus adjacent degrees differ by at most one and any two by at most two.

We have $`AL=LA`$. At an adjacent pair this is (1). At a nonadjacent pair the two length-two paths use the same colors in reverse order, and the diagonals agree by symmetry. Conversely, a symmetric matrix supported on the diagonal and edges and commuting with $`A`$ is a scalar identity plus a real linear combination of these class Laplacians. Indeed its row sums are constant by connectedness. On the two diagonals of a square the commutation equations force equality of opposite edge entries by addition and subtraction.

If there are $`m`$ red edges then

```math
\mathop{\mathrm{tr}}(PL)=\frac{6m+2m}{7}.
```

The left side is the trace of $`L`$ restricted to an invariant subspace. Its eigenvalues there are algebraic integers since $`L`$ is an integer matrix. A rational algebraic integer is an integer, so $`7\mid m`$.

If the red edges are closed under the triangle move too, (1) makes $`d_x=d`$ constant. This degree is even and $`7\mid 99d/2`$. Hence $`d=0`$ or $`14`$, proving the last assertion.

## 2. Why a class cannot miss a vertex

Suppose some vertex $`o`$ has red degree zero. Call the seven pairs in its neighborhood axes. Select the axes whose pair edge is red, say $`k`$ of them, and put $`s=7-k`$.

Every vertex at distance two has as its label the two neighbors it shares with $`o`$. Every pair of points on distinct axes occurs exactly once, by the common-neighbor rule. The four labels using a fixed pair of axes make up a **cell**.

A first neighbor has red degree one or zero according as its axis is selected or unselected. Consider an outer vertex $`v`$ labeled by $`a,b`$. A red neighbor $`w`$ cannot be in the first layer. If $`w`$ misses $`a`$, matching across $`va`$ forces $`w`$ to see the mate of $`a`$ and forces the axis of $`a`$ to be selected. If $`w`$ sees $`a`$, that label is unchanged. Moreover there is exactly one red neighbor changing the $`a`$ label if its axis is selected, since the red mate edge at $`a`$ then has a unique opposite across $`av`$. Otherwise there is none. The same holds for $`b`$.

Thus all red edges off the first layer stay within their cells. With no selected axis a cell is isolated point by point. With one selected axis we get two disjoint edges. With both selected, we get either the two diagonals or the four sides of a square. In fact a diagonal uses up both changes at its endpoints, forcing the other diagonal. Without diagonals all four sides are compulsory.

Write $`t`$ for the number of four-side cells. The red graph consists of isolated points, isolated edges and squares. There are

```math
z=1+2s+4\binom{s}{2}=1+2s^2
```

isolated points. This determines the same $`k`$ at every isolated point. An isolated red edge has an isolated triangle apex by (1). Conversely each isolated point is the apex of exactly $`k`$ such edges by the preceding first-layer description. Hence

```math
k+2ks+2\left(\binom{k}{2}-t\right)=k(1+2s^2),
\qquad 2t=k(6+s-2s^2).
```

If $`k=0`$ there is no red edge. Otherwise $`s\le2`$. For $`s=1,2`$ the total $`kz+4t`$ is respectively $`78,45`$, both impossible by Section 1.

### The remaining signed matrix

For $`s=0`$ all 21 cells are squares in the red graph. Each cell with the root and its two axes forms an induced three-by-three rook graph. The two diagonals of the cell cannot be edges since their endpoints already have two common neighbors. All remaining adjacencies in the nine-set follow from the labels. Every outside point has exactly one neighbor in this grid. Two would violate the common-neighbor counts already attained inside it, and $`9(14-4)=90`$ edges go out to the 90 remaining points.

It follows that cells on disjoint pairs of axes have a perfect matching between them. Cells sharing an axis have no edge between them since each point already sees its first-layer label in the other grid.

The eigenvalue-four space of $`L`$ has dimension 21, with one alternating sign vector on each square, zero elsewhere. It is invariant under $`A`$. In the normalized basis of these vectors the matrix of $`A`$ has diagonal $`-2`$, entry zero for cells sharing an axis and entry $`1`$ or $`-1`$ on disjoint pairs. For the last assertion the matching permutes the four signs, and invariance forces the image on the target cell to lie in its alternating line.

Add $`4I`$ to this matrix. The resulting positive semidefinite matrix has eigenvalues in $`\{0,7\}`$ because the vectors are orthogonal to the constants. Its trace is $`42`$, so its rank is six. Realize it as a Gram matrix. The six vectors for the pairs containing axis 1 are orthogonal, of squared norm two, and form a basis. The vectors for the pairs $`23`$ and $`24`$ must be orthogonal. But in that basis their inner product is half the sum of three signs, from $`15,16,17`$. This is impossible.

## 3. Why degree one is impossible

Suppose now that the minimum red degree is one. The maximum is at most three. By (1), on a triangle the red degree at a vertex plus the indicator of the opposite edge is constant. A degree-one point must therefore lie in a red path of length two with both endpoints of degree one and center of degree two. Indeed its unique red edge cannot be the only red edge in its triangle, since the opposite vertex would have degree zero. The degree-one endpoint cannot support a second red edge. The two red edges exhaust the degrees of the three vertices. Call each such three-point component a **path**. The three vertices induce a triangle in the original graph.

Fix a path $`T`$. The vertices outside it seeing a point of $`T`$ split into three fibers of size twelve, one per point of $`T`$. They see just one point there. Write $`U`$ for their union and $`W`$ for the 60 other vertices. Within $`U`$ each point has one neighbor in each fiber, by the common-neighbor counts with $`T`$. Each point of $`U`$ has ten neighbors in $`W`$. Each point of $`W`$ has two neighbors in each fiber.

There are no red edges from $`U`$ to $`W`$. Indeed if $`u`$ sees $`a\in T`$ and $`w\in W`$, the other common neighbor of $`a,w`$ is in $`U`$, so $`uw`$ is opposite a nonred edge from $`a`$ to $`U`$. Further, a vertex in a leaf fiber has degree at most two by (1). A point $`w\in W`$ of red degree three would have four nonred edges to vertices of lower red degree in the leaf fibers. Each would require a red edge at $`w`$ in the same triangle by (1), and those edges must be distinct. This is impossible. Thus $`W`$ has no red degree three. The ten neighbors in $`W`$ now exclude red degree three in $`U`$ by the same argument. So every red degree is one or two.

### Common neighbors of centers

We claim that an outside point can be adjacent to at most one path center, unless it is itself a center. Between two different paths the only possible nonempty adjacency pattern is a perfect matching respecting centers. To see this, if $`u`$ sees $`a`$ in another path, every red edge $`ab`$ there has a red opposite from $`u`$ to the fiber of $`b`$, by the matching across $`au`$. Repeating in the connected path gives a matching. Applied in both directions the match takes the two red edges to the two red edges, so centers match to centers. In particular a path leaf sees only its own center.

Consider instead a red component $`K`$ other than a path which touches $`T`$. All its vertices are of red degree two, so it is a cycle. It lies wholly in $`U`$ since no red edges cross to $`T`$ or $`W`$. Projection onto $`T`$ maps its vertices into the three fibers equally often. In fact every vertex over the center has a red neighbor in each leaf fiber, and every vertex over a leaf has a red neighbor over the center. The other edge at the latter vertex must be in its own fiber. This follows from the same matching across $`au`$, since the only edge at $`u`$ missed by that matching is the one closing the triangle with $`a`$.

Consequently $`K`$ has length at least six, with $`|K|/3`$ red edges whose triangle apex is a leaf of $`T`$. Every edge of $`K`$ has a degree-one apex. The two endpoints have equal red degrees, so the other two edges of the triangle are either both red or both nonred. The former would give a three-cycle component, and the latter gives degree one at the apex by (1).

Apply this reasoning to every path touching $`K`$. Each edge counts for precisely one of those paths, according to its unique apex. There are thus exactly three paths touching $`K`$. At any vertex of $`K`$ its two incident edges give two different leaf neighbors in two distinct paths. They are different by uniqueness of the triangle on a given edge, and no vertex off a path sees two points of it. There is room for at most one center neighbor. This proves the claim.

### The count of paths

Let $`r`$ be their number. On the $`r`$ centers, every pair has all its common neighbors among the centers. Their induced adjacency matrix $`B`$ therefore satisfies

```math
B^2+B=2J+\mathop{\mathrm{diag}}(b_i-2),
```

where $`b_i`$ are its degrees. Commuting the right side with $`B`$ gives $`(2-B_{ij})(b_i-b_j)=0`$, so all degrees are $`b`$. Row sums give $`r=1+b^2/2`$.

There are $`2r`$ leaves, and all other red degrees are two. Thus $`m=99-r`$ is divisible by seven, so $`7\mid b`$. Also $`b`$ is even and $`r\le33`$. This forces $`b=0`$ and $`r=1`$. But then any vertex of $`U`$ lies in a cycle touching the path and hence touching three paths, a contradiction.

This proves the minimum degree bound. Each class has at least 99 edges, hence at least 105 by divisibility. There are at most six classes.

## 4. Three colors on a triangle are impossible

We first characterize a possible skew-symmetric matrix $`X`$ supported on edges and commuting with $`A`$. Its entries on any triangle are constant in cyclic order, by the commutation equations on the three edges. For a square, let $`u,v,w,z`$ be the entries in cyclic order. Commutation on the first diagonal gives

```math
u+w=v+z.
```

Sum $`(u+w)(v+z)`$ over all squares. Each product of consecutive entries can be assigned to its intervening vertex. At a fixed vertex $`x`$ the contribution is the negative of the sum of $`X_{xa}X_{xb}`$ over unordered neighbor pairs $`a,b`$ from different axes. Each such pair yields exactly one square. The two entries from each axis sum to zero by the triangle equation, so the contribution vanishes.

The total is a sum of squares by the displayed identity. Hence $`u=-w`$ and $`v=-z`$ in every square. In particular the absolute values propagate across squares and triangles. By Section 1 they are constant on all edges. Any nonzero $`X`$ therefore has full edge support and, up to a scalar, describes a cyclic orientation on each triangle with parallel orientations on opposite edges of every square. Such a matrix, if it exists, is unique up to scaling since one edge value determines all the others.

Now choose two distinct classes $`i,j`$ with Laplacians $`L_i,L_j`$. Their commutator

```math
X=L_iL_j-L_jL_i
```

is skew-symmetric and commutes with $`A`$. It vanishes on nonedges since opposite edges have the same class. On an edge $`xy`$ with third vertex $`z`$, write $`a,b,c`$ for the color vectors of $`xy,yz,zx`$, respectively, using distinct unit coordinate vectors for the classes. The entry $`X_{xy}`$ is

```math
\det\begin{pmatrix}
 (b-a)_i & (b-a)_j
 \\ (c-a)_i & (c-a)_j
\end{pmatrix}
```

up to sign. Indeed the off-diagonal products through $`z`$ give $`c_i b_j-c_j b_i`$, and (1) gives the diagonal contributions $`a_i(c_j-b_j)-a_j(c_i-b_i)`$. Thus the entry is nonzero precisely when the triangle uses three distinct colors including $`i,j`$.

If any triangle used three colors, applying full support to each of its three pairs of colors would force every triangle to use exactly the same three colors. This is impossible. Label them $`0,1,2`$ and give vertex $`x`$ the residue modulo three of the sum of the labels on its incident edges. Equation (1) makes this a proper three-coloring. But an independent set of size $`h`$ has indicator with adjacency quadratic form zero. Separating its constant part and using the lower eigenvalue $`-4`$ gives

```math
0\ge 14h^2/99-4(h-h^2/99),
```

so $`h\le22`$. This contradiction proves the two-color assertion and shows that the Laplacians commute pairwise.

### A further congruence

For two distinct classes write $`M`$ for the number of triangles using both and $`Q`$ for the number of squares using both. Then

```math
M\equiv Q\pmod7.
```

Indeed the number $`S=\sum_x d_i(x)d_j(x)`$ of mixed wedges is $`2M+4Q`$. We have $`\mathop{\mathrm{tr}}(L_iL_j)=S`$ by disjointness of the edge sets, and $`\mathop{\mathrm{tr}}(A L_iL_j)=-2S+2M`$ by expanding the two Laplacians. The two terms involving one diagonal factor give $`-S`$ each, and the remaining term counts the mixed wedges closed by a triangle. As before, the rational trace on the minus-four eigenspace must be integral. It equals $`(5S-2M)/7=(8M+20Q)/7`$, as claimed.

## 5. Transport of the fourteen neighbors

Here we allow the following precise choice. Across each edge $`xy`$ with triangle $`xyz`$, match the twelve outside neighbors as in Section 1. Complete the map from $`N(x)`$ to $`N(y)`$ by **either** bijection from $`\{y,z\}`$ to $`\{x,z\}`$, chosen separately at each step. Composing these maps around closed walks at any base vertex generates the full symmetric group on its fourteen neighbors.

First, this group is transitive. Regard a neighbor as an edge pointed out of the current vertex. Crossing that edge permits reversing it. We can also pass from an edge to either other edge of its triangle, or to any opposite edge in a square. Section 1 gives all edges, and we can choose the orientation at the end, returning to the base for any prescribed incident edge.

Going out along one edge and immediately back with different choices realizes the transposition of a mate pair. Transporting to another vertex, making this switch and returning by the inverse transport gives the transported transposition at the base. Make a graph on the fourteen neighbors with all these transpositions as edges. It is invariant under the closed-walk group by conjugation. Its components have equal order by transitivity and each is a union of mate pairs at the base. Hence either it is connected or its components are precisely those seven pairs.

In the latter case, transport along every path from the base takes the mate partition to the mate partition, by the definition of the transpositions. In particular every single step anywhere preserves mates. At any vertex consider distinct axes $`\{a,a'\},\{b,b'\}`$. Crossing to $`a`$ takes $`b,b'`$ to the outer labels $`ab,ab'`$ in the notation of Section 2. These must be mates and hence adjacent. The same argument for the other three points gives all four sides of the cell. Thus every pair of axes at every vertex forms a three-by-three rook graph. This contradicts [Kovaľ, Theorem 3.1](https://doi.org/10.5281/zenodo.23281435), which forbids even two nonadjacent vertices with this property. Only this last corollary uses that external exclusion.

The transposition graph is therefore connected. Transpositions on the edges of a connected graph generate its full symmetric group, proving the assertion. The choice of the two extensions at each step matters. This statement makes no claim for a single predetermined rule.

## 6. The degrees have only two levels

Consider any nonempty proper union of classes. At a point of red degree $`d`$, at most $`d`$ neighbors have lower degree and at most $`14-d`$ have higher degree. Indeed in a mixed triangle the two levels differ by one by (1). A point on the higher level sees as many lower neighbors in the triangle as it has red edges there. At a point on the lower level use the blue edges instead.

The degrees cannot be constant. Constant degree would be even by the odd order, and the edge divisibility from Section 1 would force it to be zero or fourteen.

Suppose the levels run from $`m`$ to $`m+2`$. Interchanging red and blue if necessary gives $`2\le m\le6`$. At least $`m+1`$ points attain the minimum, since a minimum point has at least $`m`$ neighbors at its level. Let $`n`$ be the number of maximum points. Count paths of length two from a minimum point to that set. Every maximum point is nonadjacent to the chosen point. An intermediate point has degree $`m+1`$. Hence

```math
2n\le (14-m)(13-m).
```

For the maximum-set indicator $`v`$, the vector $`(A-3I)v`$ has sum $`11n`$ and vanishes at the minimum points. Also $`v^t A v\ge(14-m-2)n`$. Thus

```math
\begin{aligned}
121n^2 &\le (98-m)\|(A-3I)v\|^2
\\ &= (98-m)(21n-7v^t A v+2n^2)
\\ &\le (98-m)(2n-77+7(m+2))n .
\end{aligned}
```

After division by $`n`$, the right side grows faster in $`n`$ than the left side does. At the upper bounds $`66,55,45,36,28`$ respectively, the left side still exceeds the right. This leaves exactly two consecutive levels.

## 7. Counting the possible two-level profiles

Use the union or its complement so that its minimum degree $`m`$ is at most six. Write $`h=m+1`$. Let $`a,b`$ be the numbers of low and high points and $`s`$ the number of edges between the two levels. We have

```math
m+1\le a\le9h,\qquad b=99-a,\qquad a\equiv h\pmod{14}.
```

The lower bound is as above. For the upper bound, the high set has internal minimum degree at least $`14-h`$. Separating the constant part of its indicator and bounding the rest by eigenvalue three gives $`(14-h)b\le 3b+11 b^2/99`$. The congruence follows because the red degree sum $`99h-a`$ is a multiple of fourteen.

Every mixed triangle contributes two edges across the levels. Every monochromatic triangle stays within a level. In Section 4, take the two colors to be the union and its complement. The same wedge and trace computation applies because both Laplacians commute with $`A`$. With

```math
W=am(14-m)+bh(14-h),
```

the number of mixed triangles is $`s/2`$, and that of mixed squares is $`(W-s)/4`$. Consequently $`4\mid W-s`$ and $`7\mid W-3s`$.

Write $`r_x`$ for the number of neighbors of $`x`$ on the other level. At a low point this is $`14-m-2u_x`$ where $`u_x`$ counts incident monochromatic blue triangles. At a high point it is $`h-2v_x`$ where $`v_x`$ counts incident monochromatic red triangles. Each side has sum of the $`r_x`$ equal to $`s`$. Moreover

```math
\sum_x r_x^2=29s-2ab.
```

Indeed this is the squared norm of $`(14I-A)`$ applied to the low-set indicator. Use $`(14I-A)^2=29(14I-A)-198I+2J`$.

For a side of size $`n`$ with $`r_x=k-2u_x`$, the nonnegative integers $`u_x`$ sum to $`(nk-s)/2`$, a multiple of three, and are at most $`\lfloor k/2\rfloor`$. The minimum sum of squares of the $`r_x`$ occurs by distributing these integers as evenly as possible, and the maximum by filling them to the upper bound one at a time. This follows by transferring one unit between two entries. The sums of squares all have the same residue modulo eight since the sum of the $`u_x`$ is fixed and $`u_x^2\equiv u_x\pmod2`$.

### One more trace

Let $`R,V`$ count monochromatic red triangles on the low and high levels respectively. Let $`X,Y`$ count triangles with two red edges and one red edge respectively. Then

```math
V=(bh-s)/6,\qquad X=(am-6R)/2,\qquad Y=s/2-X .
```

Here each low point has as many red cross edges as its red degree minus twice the number of its monochromatic red triangles. Similarly, $`b(14-h)-2Y`$ is six times the high blue triangle count. These per-point identities also give $`2X\ge a(m\bmod2)`$ and $`2Y\ge b((14-h)\bmod2)`$.

Put $`d_j=am^j+bh^j`$. For the red Laplacian,

```math
\begin{aligned}
\mathop{\mathrm{tr}}(L^3)&=d_3+3d_2-6(R+V),
\\ \mathop{\mathrm{tr}}(AL^3)&=-3d_3+(6m+4)X+18(mR+hV)-3d_2+3d_1-s .
\end{aligned}
```

Here are details of the second expansion, with $`L=D-f`$ as in Section 1.

* The three terms linear in $`f`$ total $`-3d_3+2X`$. For the middle term use $`\sum_{x,y} f_{xy}d_xd_y=d_3-2X`$ by subtracting the sum of squared degree differences over the red edges.
* The three terms quadratic in $`f`$ count closed red wedges, weighting the three positions by their degrees. They give $`18(mR+hV)+2(2m+h)X`$ since a two-red triangle has two low endpoints and a high center.
* For $`\mathop{\mathrm{tr}}(Af^3)`$ the paths with an immediate reversal contribute $`2d_2-d_1`$. Every other path counted here completes a square with three red edges and hence four. If $`q`$ counts all-red squares, then $`4q+2(W-s)/4=12d_1/2`$ by counting incidences of red edges with squares. Thus $`2d_2-d_1+8q=3d_2-3d_1+s`$. This term is subtracted.

Section 1 applied to $`L^3`$ gives $`7\mid 3\mathop{\mathrm{tr}}(L^3)-\mathop{\mathrm{tr}}(AL^3)`$.

### Exhausting the small arithmetic ranges

The [integer calculation](class_bound.py) loops over $`m=2,\ldots,6`$, the indicated $`a`$, positive even $`s\le\min((14-m)a,hb)`$, and $`0\le R\le am/6`$. It applies exactly the preceding necessary tests. The retained rows, summarized by the largest $`X`$ for each profile, are

| Edges | Low degree | Low points | High points | Cut size | Largest X |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 182 | 3 | 32 | 67 | 256 | 36 |
| 189 | 3 | 18 | 81 | 186 | 15 |
| 231 | 4 | 33 | 66 | 282 | 51 |
| 238 | 4 | 19 | 80 | 184 | 23 |
| 315 | 6 | 63 | 36 | 252 | 105 |
| 329 | 6 | 35 | 64 | 280 | 105 |

In particular there cannot be four classes. With three, any class containing more than half the edges would have at least $`693-329`$ edges. That and the two smallest possible classes already exceed 693. Hence all three must appear in the table. Their sizes must be one of

```math
(182,182,329),\qquad(189,189,315),\qquad(231,231,231).
```

By Section 4 each nonmonochromatic triangle uses exactly two classes. It contributes four to the sum of the three cut sizes and one to the sum of the three $`X`$ values. In the first two cases this requires totals of $`198,156`$ for $`X`$, whereas the upper bounds are $`177,135`$. In the last case the cut sum $`846`$ is not divisible by four.

**Therefore the opposite-edge graph is either connected or has exactly two components.** In the latter case the table restricts the smaller component. The six profiles are necessary candidates, with no assertion that any is realizable.
