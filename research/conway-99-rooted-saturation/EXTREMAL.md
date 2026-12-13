# A spectral order problem with three possible boundaries

**Research result, 12 December 2026.** This extends the [unlabelled criterion](README.md). The [classical spectral Moore problem](https://arxiv.org/abs/1503.06286v2) bounds order for fixed valency and an upper bound on the second eigenvalue. See also [Gupta](https://arxiv.org/abs/2611.00591). Here we bound both ends of the nonprincipal spectrum and assume only the presence of a triangle at the lower degree.

**Theorem.** Let $B$ be the adjacency matrix of a simple $k$-regular graph on $n$ vertices. Suppose

```math
n\ge84,\qquad 12\le k\le(n-1)/2,\qquad
-4I\preceq B\preceq 3I \quad\text{on }\mathbf1^\perp .
```

If $k=12$, assume also that the graph has a triangle. Then the only possibilities are

| Order | Degree | Graph |
| --- | --- | --- |
| 84 | 12 | A Conway graph with one closed neighborhood removed |
| 90 | 13 | A Conway graph with one induced three-by-three rook grid removed |
| 99 | 14 | A Conway graph |

Every listed deletion in any Conway graph gives an example satisfying the hypotheses. Each graph on the list determines its completion up to renaming the deleted points. The second row requires a grid. The first and third require only the Conway parameters.

Thus one could rule out Conway graphs by proving an order bound of 83 at degree 12 for graphs containing at least one triangle. Even the weaker target of an order bound of 89 at degree 13 would exclude **all** grids in Conway graphs. We have neither bound. The degree restriction to half the available neighbors picks the sparser of the graph and its complement, since complementation preserves the interval.

## The two diagonal inequalities

Write

```math
T=B^2+B-12I,\qquad \beta=(k^2+k-12)/n,\qquad U=\beta J-T.
```

Then $U$ kills constants and $`0\preceq U\preceq (49/4)I`$. This follows by completing the square in $`12-\theta-\theta^2`$. In particular $`U_{ii}=\beta+12-k\ge0`$, or

```math
(k-12)(n-1)\le k^2 .
```

Since $`n-1\ge 2k`$, we get $`k\le24`$. For $`15\le k\le24`$ we would have $`n-1\le k^2/(k-12)\le75`$. This leaves $12,13,14$.

On distinct vertices put $t_{ij}=T_{ij}$. These are nonnegative integers summing to $k^2$ over each off-diagonal row. From $`\lvert U_{ij}\rvert\le U_{ii}`$ and $`U^2\preceq (49/4)U`$ we get

```math
k-12\le t_{ij}\le 2\beta+12-k,
\qquad
\sum_{j\ne i} t_{ij}^2 \le n\beta^2+(49/4)(\beta+12-k)-(k-12)^2.
```

### Degree 14

Here $`\beta=198/n`$, so $`2\le t_{ij}\le 396/84-2\lt 3`$. Every entry is two. The row sum gives $`2(n-1)=196`$ and we have $`B^2+B=12I+2J`$.

### Degree 12

Here $`\beta=144/n`$. A triangle has $`t_{ij}\ge2`$ on its three pairs. Its indicator gives $`9\beta\ge 12`$ by positivity of $U$. So $`n\le108`$.

Summing $`(t_{ij}-1)(t_{ij}-2)\ge0`$ over the row and applying the second inequality yields

```math
434-2n\le\sum_{j\ne i}t_{ij}^2\le22500/n.
```

Among integers from 84 through 108 this leaves only 84 and 85. The [interval theorem](README.md) handles 84. At 85 the slack is $12/17$, less than two, so all the off-diagonal entries are one or two. Write $`C=2J-T=2I+E`$. This time $E$ is a simple 24-regular graph. Set

```math
H=(49/4)C-C^2+\alpha J,\qquad
\alpha=26(26-49/4)/85.
```

This matrix kills constants and is positive semidefinite by the interval condition. Its diagonal entries equal $12/17$. For $`i\ne j`$ we have $`H_{ij}=\alpha+(33/4)E_{ij}-(E^2)_{ij}`$. Bounding its absolute value by $12/17$ forces four common neighbors on nonedges and 12 or 13 on edges. In every row the adjacent pairs account for $`24\cdot23-60\cdot4=24\cdot13`$, so they all have 13. On the space of sum zero this gives $`E^2=9E+20I`$. Its two roots have irrational difference $`\sqrt{161}`$ and must occur equally often since the trace is rational. The resulting trace $`24+42\cdot9`$ is impossible.


### Degree 13

Now $`\beta=170/n`$. Write $`Y=2J-T`$. Its diagonal entries are one and its row sum is $`s=2n-170`$. We have

```math
U=Y-(s/n)J,\qquad
1\le t_{ij}\le 340/n-1 .
```

Suppose first that $`n=84`$. Off the diagonal $Y$ has entries among $`-1,0,1`$ and $`U=Y+J/42`$. Whenever $`Y_{ij}=1`$, the quadratic form of $U$ vanishes on $`e_i-e_j`$, so rows $i,j$ are identical. Collapse these equal-row classes. On representatives, $Y$ is $I-F$ for a simple graph $F$. No three representatives span two or more edges of $F$, since the indicator of such a triple would give at most $`3-4+9/42\lt0`$ for $U$. Thus $F$ has maximum degree one. An isolated class has positive row sum in $Y$. Two joined classes have opposite row sums, given by the differences of their sizes. Neither is compatible with the constant row sum $-2$.

For $`n=85`$, $Y=U$ is positive semidefinite with diagonal one and entries among $`-1,0,1`$. Its unit Gram vectors are parallel, opposite or orthogonal, and their sum vanishes. Each direction must occur equally often with both signs, impossible at odd order.

For $`n\ge86`$, $Y$ is positive semidefinite and binary. Its ones indicate equality of unit Gram vectors, so $Y$ is a union of all-ones blocks of common size $s$. A single block would give $`n=s=170`$ and $`Y=J`$. This case must be treated separately. The equation would be $`B^2+B=12I+J`$, giving eigenvalues 3 and $-4$ on the 169-dimensional space of sum zero. The trace would require $`7m=4\cdot169-13=663`$ for the multiplicity $m$ of 3, impossible.

With two or more blocks, $s$ is a nonprincipal eigenvalue of $Y$ and thus of $U$. Hence $`s\le49/4`$. Since $s$ divides $n$, only $`(n,s)=(86,2),(90,10)`$ survive.

Let $N$ be the block incidence matrix with blocks as rows, so $`N^\mathsf{T}N=Y`$ and $`NN^\mathsf{T}=sI`$. Since $B$ commutes with $Y$, the partition is equitable. More explicitly, on the block-constant subspace write

```math
BN^\mathsf{T}=N^\mathsf{T}Q,\qquad
Q^2+Q=(12-s)I+2sJ .
```

The quotient $Q$ counts neighbors in each block, so it is integral, nonnegative, symmetric by equal block sizes and has row sum 13. At order 86 its nonprincipal eigenvalues solve $`q^2+q=10`$. They are irrational conjugates and thus have equal multiplicities 21. The resulting trace $`13-21`$ is negative.

At order 90 the nonprincipal eigenvalues of the nine-by-nine quotient are in $`\{1,-2\}`$. The matrix $`Q+I/2-3J/2`$ kills constants and has norm $3/2$ on their orthogonal complement. Each entry is bounded in absolute value by $`(3/2)(1-1/9)=4/3`$ by projecting both coordinate vectors. Off the diagonal $Q$ therefore takes values one or two. Its diagonal entries are at most two and are odd, since $`(Q^2)_{ii}\equiv\sum_jQ_{ij}=13\pmod2`$ and $`(Q^2+Q)_{ii}=22`$. Hence all are one.

Set $`R=2J-I-Q`$. This is a simple four-regular graph on nine vertices with $`R^2+R=2I+2J`$. It is the rook graph. Indeed the four neighbors of a point form two disjoint edges. The four remaining vertices are indexed by the choices of one endpoint of each edge. The graph on the four choices is a cycle by degree. A pair sharing an endpoint cannot be opposite on the cycle, as this would supply two further common neighbors. Hence its edges are exactly the pairs sharing an endpoint.

Now $`R^2+R+NN^\mathsf{T}=12I+2J`$ and $`RN+NB+N=2J`$. Thus

```math
A=\begin{pmatrix}
R&N
\\ N^\mathsf{T}&B
\end{pmatrix}
\quad\text{satisfies}\quad A^2+A=12I+2J .
```

It is simple and 14-regular, and the blocks and $R$ were intrinsic.

Conversely, every two vertices of an induced rook grid in a Conway graph already have all their common neighbors in that grid. Each exterior point therefore sees at most one grid point. The 90 edges leaving the grid force equality for all 90 exterior points. Deletion leaves degree 13 and the interval follows by extending sum-zero vectors by zeros. The other two converses follow from the [rooted proof](README.md) and the full graph equation respectively.

The [exact arithmetic check](extremal.py) covers the finite inequalities and the normalized nine-point calculation. It does not test existence at any of the three orders.
