# Every edge of a Conway graph is reachable by opposite-edge moves

**Theorem.** Suppose $`G`$ is a strongly regular graph with parameters $`(99,14,1,2)`$. Start at an arbitrary edge. At each step move to the opposite edge of a four-cycle. Then one can reach **every** edge of $`G`$.

Equivalently, the graph on the 693 edges joining opposite sides of quadrangles is connected. In matrix terms the real symmetric matrices commuting with adjacency and supported on the edges and diagonal form exactly the span of adjacency and the identity. Section 5 gives a consequence for transport of the fourteen neighbors.

The proof makes no assumption of symmetry. It gives a necessary condition for a graph whose existence is open. The [finite checks](check.py) are optional.

## 1. Degrees of a union of components

Let $`A`$ be the adjacency matrix. Counting common neighbors gives

```math
A^2+A=12I+2J,
```

where $`I`$ is the identity and $`J`$ is the all-ones matrix. In particular the nonconstant eigenvalues are $`3,-4`$. The graph has diameter two. Every edge lies in a unique triangle, and each pair of distinct nonadjacent vertices is the diagonal of a unique square. A square cannot have a chord, since then an adjacent pair would have at least two common neighbors.

Suppose the conclusion fails. Color a nonempty proper union of components of the opposite-edge graph red, and the remaining edges blue. Write $`f`$ for red adjacency, $`d_x`$ for the red degree at $`x`$ and $`L=\mathrm{diag}(d)-f`$ for the red Laplacian.

On every triangle $`xyz`$,

```math
d_x-f_{xy}-f_{xz}=d_y-f_{yx}-f_{yz}=d_z-f_{zx}-f_{zy}. \tag{1}
```

Indeed, the twelve neighbors of $`x`$ outside the triangle match bijectively to the twelve neighbors of $`y`$ outside it. The mate of $`u`$ is the second common neighbor of $`u,y`$, and the reverse rule is the same. The matched edges at $`x,y`$ are opposite in a square, so have the same color.

It follows that $`AL=LA`$. At adjacent entries this is (1). At a nonadjacent pair the two paths of length two use the same colors in reverse order, and the diagonal entries of the products agree by symmetry.

If there are $`e`$ red edges then

```math
7\mid e. \tag{2}
```

In fact $`P=(3I-A+J/9)/7`$ is the projection onto the minus-four eigenspace and $`\mathrm{tr}(PL)=(6e+2e)/7`$. This is the trace of $`L`$ on an invariant subspace. Its eigenvalues are algebraic integers since they occur among the eigenvalues of the integer matrix $`L`$. A rational algebraic integer is an integer, giving (2).

A constant degree would now be zero or fourteen by $`14\mid99d`$. Adjacent degrees differ by at most one by (1), so any two differ by at most two. We call the possible values **levels**. A monochromatic triangle has constant level. On a mixed triangle the levels are consecutive, with the following two patterns.

| Red edges | Higher vertices | Lower vertices | Edge between equal levels |
| ---: | ---: | ---: | --- |
| 2 | 1 | 2 | blue |
| 1 | 2 | 1 | red |

At a vertex of level $`d`$ the number of lower neighbors is at most $`d`$ and the number of higher neighbors is at most $`14-d`$. Indeed in each triangle containing a lower neighbor the number of such neighbors equals the number of red edges at the vertex in that triangle. For higher neighbors count blue edges instead. Interchanging the colors if necessary, write $`m\le6`$ for the minimum level.

## 2. Only one possible pattern on three levels

Suppose the levels are $`m,m+1,m+2`$. Let $`a,n`$ denote the numbers of minimum and maximum points respectively. Fix a minimum point $`x`$. Since it has at most $`14-m`$ higher neighbors, $`a\ge m+1`$.

There are exactly $`2n`$ paths of length two from $`x`$ to maximum points. Their intermediate points are middle neighbors $`y`$ of $`x`$. Each $`y`$ has at most $`13-m`$ higher neighbors. If $`xy`$ is blue, that blue edge is in a triangle with a lower neighbor and cannot count toward higher neighbors. The upper bound then drops to $`12-m`$. At most $`m`$ of the edges $`xy`$ are red. Thus

```math
2n\le (14-m)(12-m)+m. \tag{3}
```

Let $`v`$ be the indicator of the maximum set. The vector $`(A-3I)v`$ has sum $`11n`$ and vanishes at all minimum points. Also $`v^t A v\ge (14-(m+2))n`$ by the bound on lower neighbors. Cauchy–Schwarz gives

```math
\begin{aligned}
121 n^2 &\le (99-a)\|(A-3I)v\|^2
\\ &= (99-a)(21n-7v^t A v+2n^2)
\\ &\le (98-m)n(2n-77+7(m+2)).
\end{aligned}
```

After dividing by $`n`$, the right side grows faster in $`n`$ than the left side. At the largest integers allowed by (3) the differences are

| Minimum $`m`$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Upper bound on $`n`$ | 84 | 72 | 61 | 51 | 42 | 34 | 27 |
| Right minus left | 126 | −176 | −373 | −471 | −476 | −394 | −231 |

Thus $`m=0`$ and $`75n\ge6174`$, so $`n=83`$ or $`84`$. All fourteen neighbors of $`x`$ must be middle points, since thirteen could supply only $`13\cdot12`$ paths. If $`n=83`$ the red degree sum is $`180`$ or $`181`$, both impossible by (2). Thus there is just one minimum point $`x`$, its fourteen neighbors have degree one and all 84 outer points have degree two.

## 3. The exceptional three-level pattern is impossible

Call the seven pairs in the neighborhood of $`x`$ **axes**. The edge on each axis is red by (1). Each outer vertex has two labels, its common neighbors with $`x`$. Every pair of labels from distinct axes occurs exactly once by the square rule. The four choices on two given axes form a **cell**.

Consider an outer vertex $`v`$ with labels $`p,q`$. Its red neighbors are outer since the red degree of each label is exhausted by its axis. Exactly one red neighbor of $`v`$ misses $`p`$. Indeed matching across $`vp`$ pairs the red axis edge at $`p`$ with a red edge at $`v`$ whose other endpoint sees the mate of $`p`$. Conversely any red edge at $`v`$ whose other endpoint misses $`p`$ participates in that matching, so is the same one. The other red neighbor of $`v`$ retains $`p`$. The same holds for $`q`$. Since each of the two red neighbors must change a label, they change one each. Every cell is therefore a red square.

Each cell with the root and its two axes forms an induced three-by-three rook graph. The two diagonals of the cell cannot be edges since their endpoints already have two common neighbors. All remaining adjacencies in the nine-set follow from the labels. Every outside point has exactly one neighbor in this grid. Two would violate the common-neighbor counts already attained inside it, and $`9(14-4)=90`$ edges go out to the 90 remaining points.

It follows that cells on disjoint pairs of axes have a perfect matching between them. Cells sharing an axis have no edge between them since each point already sees its first-layer label in the other grid.

The eigenvalue-four space of $`L`$ has dimension 21, with one alternating sign vector on each square, zero elsewhere. It is invariant under $`A`$. In the normalized basis of these vectors the matrix of $`A`$ has diagonal $`-2`$, entry zero for cells sharing an axis and entry $`1`$ or $`-1`$ on disjoint pairs. For the last assertion the matching permutes the four signs, and invariance forces the image on the target cell to lie in its alternating line.

Add $`4I`$ to this matrix. The resulting positive semidefinite matrix has eigenvalues in $`\{0,7\}`$ because the vectors are orthogonal to the constants. Its trace is $`42`$, so its rank is six. Realize it as a Gram matrix. The six vectors for the pairs containing axis 1 are orthogonal, of squared norm two, and form a basis. The vectors for the pairs $`23`$ and $`24`$ must be orthogonal. But in that basis their inner product is half the sum of three signs, from $`15,16,17`$. This is impossible.

## 4. A parity obstruction on two levels

Suppose the levels are $`m`$ and $`h=m+1`$, with $`a`$ low and $`b=99-a`$ high vertices. We work over the field of two elements and form

```math
Q=L^2+L .
```

**Off the diagonal, $`Q`$ marks just the minority edge of each mixed triangle.** On a nonedge the two paths contribute equal products and cancel. On an edge $`xy`$ with third vertex $`z`$ the entry is

```math
Q_{xy}=(1+d_x+d_y) f_{xy}+f_{xz} f_{zy} \pmod{2}.
```

On a monochromatic triangle it vanishes. On a mixed triangle it vanishes on the two cross edges and is one on the edge between equal levels, by the table in Section 1. Thus the only marked edges are blue between low vertices and red between high vertices. Their colors are essential in the next step.

**Each low vertex has at most one red neighbor across the cut.** In fact suppose $`z`$ is low with a red edge to a high vertex. Its triangle supplies a marked blue edge $`xz`$ with $`x`$ low. Let $`y`$ be *any* high vertex joined to $`z`$ by red. If $`x,y`$ were nonadjacent, their two common neighbors would be $`z`$ and some $`w`$, with the colors

```math
x \ \xrightarrow{\mathrm{blue}}\ z\ \xrightarrow{\mathrm{red}}\ y,
\qquad
x \ \xrightarrow{\mathrm{red}}\ w\ \xrightarrow{\mathrm{blue}}\ y .
```

Here the arrows only indicate traversal. Then $`(QL)_{xy}=1`$ from the first path, and $`(LQ)_{xy}=0`$ since $`wy`$ is blue at a high vertex and so cannot be marked. The unknown diagonal entries of $`Q`$ make no contribution on a nonedge. This contradicts $`QL=LQ`$. Consequently $`y`$ is adjacent to $`x`$ and is forced to be the unique apex on $`xz`$, as asserted.

Interchange the colors and repeat with the blue Laplacian. Each high vertex has at most one blue neighbor across the cut. At a low vertex each red edge staying low lies in a monochromatic red triangle and these edges occur in pairs. Likewise at a high vertex the internal blue edges occur in pairs. Therefore the red cross degree at each low point is exactly $`m\bmod 2`$, and the blue cross degree at each high point is exactly $`(14-h)\bmod 2`$. Exactly one of these numbers is one. The cut size $`s`$ is $`a`$ for odd $`m`$ and $`b`$ for even $`m`$.

For the low-set indicator $`u`$, separating the constant part and applying the upper nonconstant eigenvalue gives

```math
ab/9=11\|u-(a/99)\mathbf 1\|^2\le u^t(14I-A)u=s
\le \min\{(14-m)a,hb\}.
```

If $`s=a`$, then $`b\le9`$ and $`a\ge90`$, yet $`a\le7b\le63`$. If $`s=b`$, then $`a\le9`$. By (2), $`14\mid99h-a`$, so $`a=h`$ since $`1\le h\le7`$. But $`b=99-h\ge92`$ while $`b\le(15-h)h\le56`$. This final contradiction proves connectivity.

## 5. Two consequences

### Sparse symmetric matrices

Suppose a real symmetric matrix $`M`$ supported on the edges and diagonal commutes with $`A`$. On a square let the four successive entries of $`M`$ be $`p,q,r,s`$. Applying commutation on the two diagonals gives $`p+s=q+r`$ and $`p+q=r+s`$, so $`p=r`$ and $`q=s`$. By connectivity the edge entries are all equal. After subtracting a multiple of $`A`$, the remaining diagonal matrix commutes with $`A`$. It is scalar by connectedness of the original graph. Conversely every such linear combination commutes.

### Transport of the fourteen neighbors

Here we allow the following precise choice. Across each edge $`xy`$ with triangle $`xyz`$, match the twelve outside neighbors as in Section 1. Complete the map from $`N(x)`$ to $`N(y)`$ by **either** bijection from $`\{y,z\}`$ to $`\{x,z\}`$, chosen separately at each step. Composing these maps around closed walks at any base vertex generates the full symmetric group on its fourteen neighbors.

First, this group is transitive. Regard a neighbor as an edge pointed out of the current vertex. Crossing that edge permits reversing it. We can also pass from an edge to either other edge of its triangle, or to any opposite edge in a square. The connectivity theorem gives all edges, and we can choose the orientation at the end, returning to the base for any prescribed incident edge.

Going out along one edge and immediately back with different choices realizes the transposition of a mate pair. Transporting to another vertex, making this switch and returning by the inverse transport gives the transported transposition at the base. Make a graph on the fourteen neighbors with all these transpositions as edges. It is invariant under the closed-walk group by conjugation. Its components have equal order by transitivity and each is a union of mate pairs at the base. Hence either it is connected or its components are precisely those seven pairs.

In the latter case, transport along every path from the base takes the mate partition to the mate partition, by the definition of the transpositions. In particular every single step anywhere preserves mates. At any vertex consider distinct axes $`\{a,a'\},\{b,b'\}`$. Crossing to $`a`$ takes $`b,b'`$ to the outer labels $`ab,ab'`$ in the notation of Section 2. These must be mates and hence adjacent. The same argument for the other three points gives all four sides of the cell. Thus every pair of axes at every vertex forms a three-by-three rook graph. This contradicts [Kovaľ, Theorem 3.1](https://doi.org/10.5281/zenodo.23281435), which forbids even two nonadjacent vertices with this property. Only this last corollary uses that external exclusion.

The transposition graph is therefore connected. Transpositions on the edges of a connected graph generate its full symmetric group, proving the assertion. The choice of the two extensions at each step matters. This statement makes no claim for a single predetermined rule.
