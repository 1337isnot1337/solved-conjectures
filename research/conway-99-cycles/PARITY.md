# An even number of odd triangle transports

**Theorem.** Let a finite simple $k$-regular graph have one common neighbor on every edge and two on every nonedge. For a triangle $T=xyz$ let $X,Y,Z$ be the respective neighborhoods of $x,y,z$ with $T$ removed. Consecutive sets are joined by perfect matchings. Following these from $X$ through $Y,Z$ back to $X$ defines a permutation $h_T$. Then

```math
\prod_T \mathop{\mathrm{sgn}}(h_T)=1.
```

The matchings exist because each point in $X$ has exactly one common neighbor with $y$ besides $x$, and that neighbor lies in $Y$. The same holds in reverse. Changing the start or direction does not change the sign. We impose no graph automorphism or prism restriction.

[Anton Kovaľ, Remark 3.12](https://doi.org/10.5281/zenodo.23281436) discusses the question of an invariant for the matching permutations. This identity fixes their overall sign product. Individual triangle signs may vary.

In the terminology of [YesterdaysLemon, Wave 133](https://github.com/YesterdaysLemon/conway-99-research/blob/2b9e52cc7346847a8e071f4f0406eeaaaf1a7787/attempts/wave133-triangle-holonomy-topology/README.md), the total $H$ of the cycle counts of the $h_T$ is even, since $k-2$ is even. Thus in the all-222 case of [Wave 40](https://github.com/YesterdaysLemon/conway-99-research/blob/2b9e52cc7346847a8e071f4f0406eeaaaf1a7787/attempts/wave40-edge-type-coupling/README.md) at least one component of the normalized surface must be nonorientable. Its total Euler characteristic is $H-4158+2079$, which is odd. The abstract nonorientable example from Wave 133 is consistent with the theorem. **Existence of the 99-graph is still open in this work.**

## 1. Two signs on the same paths

Order the $n$ vertices arbitrarily and place them in that cyclic order on a circle. Count unordered pairs of edges with interleaving endpoints, calling their number $c$. Write $s$ for the number of squares, and $u$ for the number of squares whose four vertices in increasing order form the square in sequence, including the closing edge. We first show that the product in the theorem is $(-1)^{c+u}$.

Orient every triangle cyclically in either direction. Each edge has a unique triangle. At a vertex $y$ the neighbors are paired by the edges in its neighborhood. Call the partner of $z$ there its mate. On the set of ordered induced paths $(x,y,z)$ take two perfect matchings:

1. $R$ replaces $z$ by its mate at $y$.
2. $S$ sends $(x,y,z)$ to $(w,z,y)$ where $xyzw$ is the unique square.

Call a path positive when $y$ points to $z$. Both matchings interchange the two signs. Order all paths in consecutive two-element blocks by their ordered pair $(x,z)$, with $y$ increasing inside each block. For a matching, list each pair positive first and take the sign of this list relative to the path order. The order of whole pairs or whole two-element blocks is immaterial.

The ratio of the two list signs is the sign of the permutation on positive paths obtained by applying $S$ then $R$. Indeed, order both lists by identical positive entries and compare their negative entries. The permutation moves the base edge $yz$ one step around its oriented triangle, transporting $x$ across that edge. On the three fibers over a triangle, its cycles have lengths three times the cycle lengths of $h_T$, with the same signs. This proves the claimed interpretation of the ratio.

### The square matching

Regroup the blocks by squares. In cyclic coordinates modulo four on a square, use within each block the order

```math
a_i=(i,i+1,i+2),\qquad b_i=(i,i-1,i+2).
```

This reverses exactly one of the two blocks for each diagonal, so the total sign is unchanged. The matching takes $a_i$ to $b_{i-1}$. The resulting four-cycle of the second entries contributes $-1$, with another minus for each square edge directed against the cyclic traversal. The product of the latter factors over the squares is unchanged if a single graph edge is reversed, as it lies on $k-2$ squares. We may therefore count these factors with all edges directed in increasing order. A cyclic sequence of four distinct vertices has an odd number of descents exactly when it is increasing or decreasing up to cyclic shift. This gives the sign $(-1)^{s+u}$ for $S$.

### The mate matching

At each $x$ choose a local order of its neighbors with mates consecutive, the outgoing one of each pair first. Reorder the two entries of each $(x,z)$ block by this local order of the middle points. The blocks at $x$ correspond bijectively to all pairs of nonmates in its neighborhood. The parity of the reordering is thus the parity of inversions between different mate pairs. Two pairs contribute odd parity just when their original endpoints interleave.

The sum of these parities over $x$ equals $c$ modulo two. Group crossing pairs of graph edges by their two triangles. Disjoint triangles give an even number, since every edge of one cuts the boundary of the other according to whether its endpoints lie on different sides of that boundary, modulo two. Equivalently count crossings between the two closed polygonal curves after a generic perturbation. Triangles meeting at $x$ contribute odd parity exactly when the opposite edges interleave. Indeed their four arms at $x$ alternate in that case. Directly, each opposite edge is crossed by an odd number of the other triangle's arms precisely when the two opposite edges cross. Crossings between edges sharing an endpoint are never counted.

Now order the paths beginning at $x$ lexicographically by $(y,w)$ in the local order, with $w$ the other middle point. This is the change from paired incidences to vertex order for the complete graph on $k$ points minus the consecutive mate pairs. Its sign is $(-1)^{\binom{k}{4}}$. To see this, each unordered pair of incidences from an edge is already in increasing order. Two such pairs contribute odd parity exactly when interleaved. For disjoint edges there is one interleaving on each four-set, because a missing consecutive edge could not cross. For edges sharing a point, interleaving occurs if the common point is smallest or largest among the three. The counts of earlier and later neighbors are identical for the two points of each deleted mate pair, so the total contribution from shared points is even.

Finally at fixed $(x,y)$ reorder by $z$ in the local order at $y$ instead of by $w$ at $x$. These two lists omit the base triangle. The change is exactly the matching between the outside fibers on $xy$. Its sign occurs twice overall, once in each direction. In the resulting order all $R$ pairs are consecutive and positive first. Its list sign is therefore

```math
(-1)^{c+n\binom{k}{4}}=(-1)^{c+s}.
```

Indeed $k=2d$ by the mate partition, and $s=nk(k-2)/8=n\binom d2$. Modulo two, $\binom{2d}4=\binom d2$ by expanding $(1+X)^{2d}$. Taking the ratio proves the first step.

## 2. The two crossing parities agree

Work over $\mathbb F_2$. The adjacency matrix $A$ satisfies $A^2=A$. Let $L$ be the strictly lower triangular all-ones matrix and $U$ the strictly upper triangular part of $A$. For a matrix $B$ let $e_2(B)$ be the sum of its principal minors of order two, and let $m$ be the number of graph edges. We claim

```math
e_2(LA)=\binom m2+c,\qquad e_2(UA)=\binom m2+u.
```

Write $d_i^-$ and $d_i^+$ for the numbers of earlier and later neighbors of point $i$. Put $B=LA$. Then $B_{ij}$ counts neighbors of $j$ before $i$. For $i\lt j$ the neighbors of $i$ after $j$ have parity $B_{ji}+A_{ij}$, by even degree. Thus

```math
c=\sum_{i\lt j} B_{ij}(B_{ji}+A_{ij})
 =\sum_{i\lt j}B_{ij}B_{ji}+\sum_j\binom{d_j^-}2.
```

The diagonal contribution to $e_2(B)$ is $\sum_{i\lt j}d_i^-d_j^-=\binom m2-\sum_j\binom{d_j^-}2$. This proves the first formula.

For the second, use $e_2(UA)=e_2(AU)$ by the determinant identity for reversed products. Now $AU=U^2+U^tU$. The strictly upper triangular part $U^2$ contributes only the mixed term $\mathop{\mathrm{tr}}(U^3U^t)=u$. This counts increasing three-edge paths whose endpoints are adjacent, necessarily forming induced squares. The diagonal entries of $U^tU$ are $d_i^-$. Its off-diagonal contribution to the sum of minors is the parity of the pairs of later neighbors of a common point. Hence

```math
e_2(U^tU)=\binom m2+\sum_i\left(\binom{d_i^-}2+\binom{d_i^+}2\right)=\binom m2.
```

The last sum vanishes because it equals $n\binom k2-\sum_i d_i^-d_i^+$ and both terms have parity $m$.

### Compression to the binary adjacency code

The image $C$ of $A$ is even-weight and the dot product restricts to a nondegenerate alternating form, since $A$ is a symmetric idempotent. For $X=L,U$ compress to the endomorphism $D_X=AX|_C$. We have $e_2(XA)=e_2(D_X)$ by reversing the factors and using $\mathop{\mathrm{im}}(AX)\subseteq C$.

For $v\in C$, both $v^tD_Xv$ equal half the Hamming weight of $v$ modulo two. For $L$ this is immediate by counting pairs of ones. For $U$ use $Av=v$. The weight of the binary sum of selected columns, modulo four, is the sum of their weights minus twice the sum of their pair overlaps. Adjacent pairs overlap once and nonadjacent pairs twice. Dividing by two, the single-column term vanishes since an even number of columns is selected. The result is $v^tUv$. This uses the binary form also studied by [Kovaľ, Section 5.2](https://doi.org/10.5281/zenodo.23281436). Its Arf sign is unnecessary here.

For completeness, if $D$ is either compression, the polar form of the quadratic function $v^tDv$ is the dot product. In symplectic coordinates of dimension $2r$ this gives

```math
D=\begin{pmatrix}P&Q\\ R&I+P^t\end{pmatrix},\qquad Q=Q^t,\quad R=R^t.
```

Indeed the dot product in these coordinates has off-diagonal identity blocks and zero diagonal blocks. The function is $x^ty+\mathop{\mathrm{diag}}(R)^tx+\mathop{\mathrm{diag}}(Q)^ty$, so the diagonals of $R,Q$ are determined. Summing the principal minors gives

```math
e_2(D)=\binom r2+\mathop{\mathrm{tr}}(QR)
      =\binom r2+\mathop{\mathrm{diag}}(Q)^t\mathop{\mathrm{diag}}(R).
```

The two appearances of $e_2(P)$ cancel. The trace terms from the diagonal blocks cancel because $(r-1)\mathop{\mathrm{tr}}P+\mathop{\mathrm{tr}}P(r+\mathop{\mathrm{tr}}P)=0$ in the binary field. Thus the two compressions have equal $e_2$, proving $c=u$ modulo two. The sign product in the theorem is positive.

## Checks

[The checker](parity.py) computes both list signs directly, follows the three matchings at each triangle, counts crossings and increasing squares, and compares the two sums of binary minors. It uses the rook graph by default. Pass the [Djematene ZIP](https://zenodo.org/records/25077279/files/srg243_eight_supplement.zip) to add all eight order-243 examples. These are controls at other degrees. The argument is an unreviewed written proof, without a Lean check.
