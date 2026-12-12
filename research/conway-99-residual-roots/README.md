# Recovering a graph from the common exterior of two vertices

**Partial structural result, 12 December 2026.** [Conway’s 99-graph problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352) remains open. [Sources and verification](SOURCES.md) · [Reconstruction](reconstruct.py) · [Control graphs](check.py)

[Modular edge ranks and integral classes](EDGE.md) · Added tests on all edge types at primes at least seven.

[Nonedge rank, transfer for both kinds of pairs and triangle indices](NONEDGE.md)

[Restoring two more deleted sites](SEVENTY.md) · [Modular and integral tests on 70 vertices](WINGS.md)

[Height four and the common exterior of four triangles](WINDMILL.md)

**Theorem.** Suppose a finite simple graph is regular of degree $k\ge14$, and distinct vertices have one common neighbor if adjacent and two otherwise. Pick two distinct vertices $p,q$. Delete both closed neighborhoods, keeping just the induced graph on the vertices left. Every isomorphism between two such remaining graphs extends **uniquely** to an isomorphism of the full graphs carrying one unordered pair of roots to the other. The extension can be computed in polynomial time.

In particular the graph on the **71 common nonneighbors of a nonedge** or the **72 common nonneighbors of an edge** would determine a Conway graph. No labels, contacts, symmetry or choice of a lattice minimum are part of the input. This only reduces the search. It does not provide or exclude an admissible graph on either number of points.

## 1. The visible and missing vertices

Let $a$ be the adjacency indicator of $p,q$. Write $C$ for their $2-a$ common neighbors and $X,Y$ for their private neighbors, omitting the roots themselves. Both private sets have size $k-2$. Call $C\cup X\cup Y$ the boundary. Write $T$ for the remaining vertices and $F$ for their adjacency. The full graph has order $1+k^2/2$ by counting length-two walks from one vertex. So

```math
n=\lvert T\rvert=1+k^2/2-2k+a,\qquad b=\lvert C\cup X\cup Y\rvert=2k-2-a.
```

This determines both $k$ and $a$ from $n$ in the stated range. In the order roots, boundary, exterior the adjacency matrix is

```math
A=\begin{pmatrix}0&a&R_p^{\mathsf T}&0
\\ a&0&R_q^{\mathsf T}&0
\\ R_p&R_q&D&E
\\ 0&0&E^{\mathsf T}&F\end{pmatrix}.
```

Here $R_p,R_q$ are the indicators of $C\cup X,C\cup Y$ on the boundary. All steps below take only $F$ as input. We prove that each step is forced on a true input. On other inputs one can reject a failed step and check the final matrix directly.

Every neighborhood is a matching. For adjacent roots, the remaining neighbors of the single point of $C$ all lie in $T$, and each private set is internally matched. The edges between $X,Y$ form a perfect matching. Indeed a private neighbor of $p$ needs two common neighbors with $q$, one of which is $p$.

For nonadjacent roots the two points of $C$ are nonadjacent and already share both roots. Each has one mate in $X$ and one in $Y$. Call the four mates marked. The other private points are ordinary and are internally matched in their own side. A marked point has one neighbor on the opposite private side and an ordinary point has two, by counting common neighbors with the opposite root. Thus $D$ has maximum degree three. Its degree-three vertices are precisely the ordinary private points in the nonedge case.

For each $c\in C$ put $S_c=N(c)\cap T$. These sets are disjoint, of size $k-4+2a$. Each point in their union $S$ has one neighbor in each of $X,Y$. Each point of $T\setminus S$ has two in each. Hence $S$ is exactly the set of points of degree $k-3$ in $F$, and the others have degree $k-4$. A private point meets each $S_c$ at most once, since it shares its own root with $c$. Its row in $E$ has weight $k-3$ for an edge, and for a nonedge has weight $k-3$ if marked and $k-4$ otherwise.

## 2. Splitting the contact sums

Compute the overlap matrix

```math
K=(k-2)I+2J-F-F^2=E^{\mathsf T}E.
```

The equality is the exterior block of $A^2+A=(k-2)I+2J$. If there are two sets $S_c$, the graph on $S$ joining distinct points with $K_{uv}=0$ is bipartite with those parts. Each point misses at most two points of the opposite part, one through each of its two private contacts. Thus its minimum degree is greater than half a part, so it is connected. This recovers the two sets up to interchange. With one set there is nothing to split.

Subtract the outer products of the recovered indicator rows from $K$ to obtain $K'$, the Gram matrix for contacts in $X\cup Y$ alone. For $u\in S$ let $i\in X,j\in Y$ be its private contacts. We know the **sum** $K'_{u,\cdot}=E_i+E_j$. On entries equal to two both rows are one. Let $Z$ be the set of coordinates where the sum is one.

**Claim.** The graph on $Z$ joining distinct points of zero $K'$ overlap is connected and bipartite. Its two parts are the coordinates seeing just $i$ and just $j$, respectively.

The indicated parts are independent. Each has size at least $k-6\ge8$, since the two rows share at most two entries. Fix a point $z$ on the $i$ side. It has at most two contacts in $Y$ other than $j$. Each can occur with $j$ in at most one exterior point, since they already have the root $q$ in common. Its possible other contact in $X$ occurs with $j$ at most twice. Thus $z$ misses at most four opposite points. This also holds with the sides exchanged.

In a disconnected graph each part of each component must therefore have at least four points, and each part outside each component has at most four. More precisely, for part sizes $m,n'$ every component uses at least $m-4,n'-4$ points on the respective sides. Two components imply $m,n'\le8$. Disconnection forces two parts of size eight, all points missing exactly four across. This requires $k=14$, nonadjacent roots, two ordinary contacts $i,j$, and two exterior points common to them. In particular $i,j$ are nonadjacent. Each of the eight points on the $i$ side now needs a second $X$ contact $w$, occurring twice with $j$ in $T$. The eight choices of $w$ are distinct since $i,w$ already share $p$.

There are only seven possible choices. In $X$ exclude $i$ and its mate, since the mate cannot occur with $i$ outside the root. Exclude the two $X$ neighbors of $j$, since an adjacent pair cannot share two points in $T$. At least one of these neighbors is ordinary. Indeed $u\in S_c$ for some $c$, and $j,c$ already share $q,u$, ruling out the marked mate of $c$ in $X$. Exclude also the mate of an ordinary $X$ neighbor of $j$, as that mate already has a boundary point in common with $j$. The five exclusions are distinct. The mate of $i$ cannot neighbor $j$ since $i,j$ have both common neighbors in $T$, and the two neighbors of $j$ cannot be mates since they already share $p,j$. This leaves $12-5=7$, a contradiction. The claim follows.

The connected bipartition recovers the two rows up to order. Repeat at all $u\in S$, keeping each distinct row just once. Different private points cannot have the same row, since its weight exceeds two. At most four of the $2(k-2)$ private rows have been missed. Indeed each row meets $S$ at most twice and there are $2\lvert S\rvert$ contacts in total. Subtract the known private outer products from $K'$. Every missed row has a coordinate unique among the missed rows, since it has weight at least ten and at most two entries in common with each of at most three others. The rows of the remaining Gram matrix at diagonal entries equal to one are exactly the missed rows, allowing repetitions. This finishes the recovery of $E$ up to boundary ordering.

## 3. The only relation among the boundary rows

Put $h=R_p-R_q$ and $r=R_p+R_q=\mathbf1+\mathbf1_C$. We have $E^{\mathsf T}h=0$ and $E^{\mathsf T}r=4\mathbf1$. We show the kernel of $E^{\mathsf T}$ is exactly the line of $h$.

Take $z$ in this kernel perpendicular to $h$, and write $s=\mathbf1^{\mathsf T}z$, $t=\mathbf1_C^{\mathsf T}z$. The boundary block of the graph equation gives

```math
0=z^{\mathsf T}EE^{\mathsf T}z
=(k-14)\lVert z\rVert^2+z^{\mathsf T}(3I-D)(4I+D)z
+2s^2-\tfrac12(s+t)^2.
```

The last two terms equal $3(s-t/3)^2/2-2t^2/3$. Since all eigenvalues of $D$ are between $-3$ and $3$, the product term is at least

```math
z^{\mathsf T}(3I-D)z
=\sum_{uv\in E(D)}(z_u-z_v)^2+\sum_v(3-\deg_D v)z_v^2 .
```

This is at least twice the sum of the squares on $C$. For an edge the single common neighbor is isolated in $D$. For a nonedge each common neighbor $c$ has degree two and two distinct marked neighbors $v$ of degree two, private to $c$. Each gives $(z_c-z_v)^2+z_v^2\ge z_c^2/2$ in addition to the diagonal contribution at $c$. As $t^2$ is at most twice the sum of squares on $C$, the displayed equality forces $z$ to vanish on $C$, with $s=0$. It also forces $z=0$ if $k>14$.

At $k=14$ the energy must vanish. So $z$ is constant on each component of $D$, and zero except possibly on cubic components. For an edge there are none. For a nonedge such a component consists only of ordinary points, with the same even number on each side by the cross degrees and mate edges. Two per side are impossible as each side would see both mates across. Four per side are impossible too. For the indicator $w$ of these eight points let $d=E^{\mathsf T}w$. We have $\sum d_i=80$ by the row weights. As $Dw=3w$, the boundary equation gives

```math
\sum_i d_i^2 = 2\cdot8^2-4^2-4^2=96.
```

Yet $d_i^2\ge3d_i-2$ for integers, giving at least $240-142=98$ on the 71 exterior coordinates. Thus each cubic component uses at least six of the ten ordinary points on each side. There is at most one, so $s=0$ finishes the kernel proof. Stronger connectivity of the ordinary points is also known, as discussed in the [source notes](SOURCES.md).

## 4. Completing the extension

The kernel line recovers $X,Y$ from the signs, up to swapping the roots. The private cross degrees show $Dh=(a-1)h$. The boundary-to-exterior block gives $DE=2J-E-EF$, so the nonsingular system

```math
D(EE^{\mathsf T}+hh^{\mathsf T})
=(2J-E-EF)E^{\mathsf T}+(a-1)hh^{\mathsf T}
```

recovers $D$. This determines $A$. All steps are invariant under relabeling $T$, up to ordering the reconstructed rows and ordering the two roots. A pointwise stabilizer of $T$ fixes every boundary vertex since the rows of $E$ are distinct. It then fixes both roots because their private sets are nonempty. This proves uniqueness of the extension. Computing overlaps, bipartitions, a kernel and an exact rational solution takes polynomial time, including bit complexity by the determinant bounds for matrices with entries polynomial in $n$.

## 5. The residual spectrum at two roots

For the Conway parameters let $L=r\mathbf1^{\mathsf T}/2-I-D$ on the boundary. The exterior operator on the row space is given by $FE^{\mathsf T}=E^{\mathsf T}L$, and $Lh=-ah$. On $\ker E$ we have $F^2+F=12I$ since the space is perpendicular to the constants. The dimensions on this kernel are forced. The trace of $L$ is $(14-a)-b$ because the two roots each have $14-a$ boundary neighbors. Subtract the eigenvalue $-a$ on the kernel line to get the trace $14-b$ on the row space. Consequently the remaining multiplicities $f,g$ satisfy

```math
f+g=n-b+1,\qquad 3f-4g=b-14.
```

This gives the characteristic polynomial

```math
\det(tI-F)=(t-3)^{54-b}(t+4)^{44-b}
\frac{\det((t+1)I+D-r\mathbf1^{\mathsf T}/2)}{t+a}.
```

The indicated multiplicities are exact. For any of $3,-4$, an exterior eigenvector perpendicular to the constants extends by zero to a full eigenvector. This follows from extremality of its Rayleigh quotient on the full centered space. Thus it is killed by $E$. A $-4$ vector is automatically centered since $-4$ is the absolute lower endpoint for $A$. For $3$, the top eigenvalue of $F$ exceeds three by its minimum degree. If a $3$-eigenvector were not centered, a linear combination with a nonzero top eigenvector coefficient could be centered and would have Rayleigh quotient greater than three. This is impossible.

Thus the common exterior of a nonedge has eigenvalue $3$ with multiplicity 28 and $-4$ with multiplicity 18. For an edge the respective multiplicities are 29 and 19. These are necessary conditions only. Reconstruction still requires finding a simple $F$ for which the recovered matrix passes the full graph equation.
