# Recovering the graph from overlapping triangle exteriors

[Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Sources and limits](overlap_sources.md) · [Three-exterior reconstruction](check_overlap.py)

**Partial result, 12 December 2026.** Fix three distinct triangles through a point of a putative Conway graph. Keep the three induced graphs on the points outside their respective closed neighborhoods, with the identifications of shared points. These data determine the **entire graph uniquely**, with no symmetry, connected-shell or rank hypothesis. In particular an isomorphism of these aligned data extends uniquely, carrying the distinguished triangles along with it.

For **two** such triangles the common 40 points satisfy an arithmetic compatibility test below. A nonsingular shift of their adjacency suffices for unique reconstruction. Neither result supplies the required exteriors or decides whether any exist.

## Three exteriors

We prove the three-exterior statement for every strongly regular graph with parameters $`(1+k^2/2,k,1,2)`$, $`k\ge14`$. For the opening question $k=14$. All stars, counts and unknown edges below refer to simple undirected graphs.

At the common root $o$ the $k$ neighbors, called anchors, are paired by a perfect matching. Its pairs are the axes. Each point in the second neighborhood $`\Omega`$ carries two nonmate anchors as its label. Indeed any two nonmate anchors have one common neighbor besides $o$, while mates already have their unique one. Thus the outer points are precisely the edges of a complete multipartite graph with parts of size two. We use the [rooted equations](../conway-99-rooted/README.md).

Let $B$ be adjacency on $`\Omega`$ and let $N$ have the label indicators as rows. With $J$ denoting all ones,
```math
B^2+B+NN^{\mathsf T}=(k-2)I+2J.
```
Every row of $B$ has sum $k-2$. Among the outer neighbors of a point, an axis in its label occurs twice and an absent axis occurs four times. For an anchor already in the label there is one common neighbor with the point. For the mate of that anchor, one of two common neighbors has already been used inside the root neighborhood. For any other anchor both are outer points.

An axis gives the triangle consisting of $o$ and the two paired anchors. Its exterior consists precisely of labels avoiding that axis. For three selected axes, the three exteriors cover $`\Omega`$. From their memberships alone we distinguish the following classes.

| Class | Selected axes used | Size at $k=14$ |
|---|---|---:|
| $W$ | none | 24 |
| $X_i$ | only $i$ | 12 each |
| $C_i$ | both axes other than $i$ | 4 each |

Two outer points have known adjacency precisely when their labels together miss some selected axis. In particular every row at $W$ is known, and a row at $X_i$ lacks only the entries at $C_i$. Put $`U=W\cup X_1\cup X_2\cup X_3`$.

**Recovering stars.** On any set of complete rows of $B$, the displayed identity recovers the corresponding Gram matrix of labels. If the graph of labels on its used anchors has minimum degree at least four, this determines the individual anchor stars up to ordering. Two meeting label edges have as common incident edges, including themselves, their full shared star and possibly one edge joining their other ends. Within this set the possible extra edge meets just three edges counting itself. Every star member meets at least four. This recovers the star at each anchor.

### Complete the rows at the single-axis classes

The stars at $W$ recover the $k-6$ ordinary anchors. Each occurs $k-8$ times there. For $x\in X_i$, let $s$ be the indicator on $W$ of its ordinary anchor, and let $p$ record its neighbors in $C_i$. The sum of $p$ is known from the degree. The equations between $W$ and $x$ give
```math
s+B[W,C_i]p
=2\mathbf1-B[W,x]-\sum_{v\in\Omega\setminus C_i} B[W,v]B_{vx}.
```

Two possible distinct stars differ on at least $k-9\ge5$ positions in each direction. But changing $p$ of fixed weight on four points adds at most two columns, each covering at most two positions of any such star by the common-neighbor bound for its anchor and the corner. Thus $s$ is forced.

A corner $c\in C_i$ has at least $k-10\ge4$ neighbors in $W$, by subtracting at most $2+2+4$ selected-axis occurrences from $k-2$. A change of one selected corner to another cannot cover that column. In a change of two to two, each deleted corner has a label sharing an anchor with at least one of the two added corners. That pair can have at most one common neighbor in $W$, since the anchor already counts. Thus at most three of the four required positions can be covered. This forces $p$.

### Complete the four-point classes

The rows at $U$ now recover all $k$ stars. Ordinary anchors occur $k-2$ times on $U$, and selected ones occur $k-6$ times there, all in the corresponding single-axis class. This distinguishes the three pairs.

For $c\in C_i$ write $j,h$ for the other two selected axes. It remains to find one anchor on each of $j,h$ and the neighbors of $c$ in $C_j,C_h$. There are at most two such neighbors per class since each class uses one of the axes of $c$. The equations between $U$ and $c$ give the sum of the two anchor stars and the columns on $U$ of all these unknown neighbors, after subtracting the known contributions just as above.

Suppose two choices differ in an anchor. Its $k-6\ge8$ star positions on $U$ must be covered by the other choice. Other selected stars are disjoint from it. A corner using this axis covers at most one star position. If adjacent to the anchor this follows from the common-neighbor count, and otherwise the anchor's mate already supplies one common neighbor. Any other corner covers at most two positions. Thus the new corners can cover at most $2+4=6$ positions.

Finally each corner has at least $k-6\ge8$ neighbors in $U$. Indeed every outer neighbor in the three four-point classes uses one of its two axes, with at most four such occurrences in total. Covering the column of a deleted corner now needs four added corners, two in each of the other classes under consideration. In the deleted corner's own class at least one added corner shares an anchor with it. The four can therefore cover at most seven positions. This forces every entry.

Complete the matching by taking the absent pairs of labels, then adjoin $o$. The steps are intrinsic and each star is distinct. This proves unique extension. For arbitrary proposed inputs the final graph still has to pass all parameter checks.

## Two exteriors and their shared determinant

Here $k=14$. Choose distinct triangles $T,T'$ on $o$ and put $R=T\cup T'$. Write $W$ for the intersection of their two exteriors, $Z$ for its adjacency and $M=3I-Z$. There are 40 points in $W$, using only the ten ordinary anchors. Write $X,Y$ for the 20 points in each of the two set differences. Write $C$ for the four outer points using both selected axes.

**Theorem.** Let $r$ be the rank modulo seven of $27I-9A+J$ for the full graph. Then
```math
3I-Z+J/20\succeq0,\qquad
\det(3I-Z+J/20)=0,\qquad
-\det(3I-Z)=64\cdot 7^{44-r} h^2
```
for a nonnegative integer $h$. For a triangle $T$ let $E_T$ denote its exterior adjacency. Write $`\delta(F)`$ for the product of the nonzero Smith factors of an integral matrix $F$, and put
```math
\delta_T=\delta(3I-E_T),\qquad
K_T=\ker_{\mathbb Z}(3I-E_T).
```
The two anchors of $T'$ outside $T$ split the 20 points seen in the exterior of $T$ but missing from $W$ into their two ten-point neighbor sets. Restrict $K_T$ to these 20 coordinates. Its image lies in the lattice of vectors summing to zero on each ten-set. Write $e_{T,T'}$ for its index in that rank-18 lattice, **setting the index to zero if the rank is deficient**. Then
```math
\delta_T=16\cdot7^{44-r}h_T^2,\qquad
-\det M=4\delta_T e_{T,T'}^2=4\delta_{T'} e_{T',T}^2 .
```
Here $h_T$ is a positive integer. The indices $e_{T,T'}$ can be computed without the split, by the gcd of the order-18 minors of the restriction of a lattice basis. In particular, if the determinants are nonzero, the two indices determine the ratio of the two integers $h_T,h_{T'}$. The same $h_T$ must work for all eighteen triangles meeting $T$.

### Proof

The eigenvalues of $A$ are $`14,3,-4`$ with multiplicities $`1,54,44`$. The matrix $3I-A+J/9$ is positive semidefinite of rank 44. The block $D_R=3I-A[R]$ is positive definite with determinant 64. On deleting the center its block consists of two copies of $3I$ minus a single edge, each of determinant eight. The center then has Schur complement one. The solution of $D_R u=\mathbf1$ is three at the center and two elsewhere. Since there are no edges from $R$ to $W$, eliminating $R$ in the positive semidefinite matrix on $R\cup W$ gives $3I-Z+J/(9+11)$. Its rank is at most 39.

Use the integral lattice
```math
L=\mathbb Z^{99}/\ker_{\mathbb Z}(3I-A)
```
with form induced by $3I-A$. It has rank 45 with one negative direction and absolute determinant $`7^{44-r}`$. Indeed the product of the absolute nonzero eigenvalues is $`11\cdot7^{44}`$. The kernel lattice in the usual dot product has determinant $`11\cdot7^r`$ by the [positive-lattice calculation](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/positive_lattice.md). To see the quotient rule, project an integral basis extending a primitive kernel basis orthogonally off the kernel. The projected complementary basis has ordinary Gram determinant the reciprocal of the kernel determinant. Applying the restricted form multiplies this by its signed eigenvalue product. This also explains why the absolute determinant of the nonsingular lattice quotient of any integral symmetric matrix equals its product of nonzero Smith factors, by using an integral basis extending the kernel and dropping the zero block.

Identify each vertex with its coordinate class in $L$. For $S=T$ or $R$, let $U_S$ be the perpendicular lattice in $L$ to its vertices, and let $V_S$ be the lattice generated by its exterior points. Then $V_S\subseteq U_S$. Pairing $L$ against the $|S|$ vertices surjects onto $`\mathbb Z^{|S|}`$, because each has a private neighbor. Therefore
```math
[L:\langle S\rangle\oplus U_S]=\det D_S,\qquad
\lvert\det U_S\rvert=(\det D_S)7^{44-r},
\qquad D_S=3I-A[S].
```
The triangle determinant is 16. Its exterior matrix $3I-E_T$ has rank 42 by [spectral transfer](https://github.com/1337isnot1337/conway-99/blob/142736721631af16126eda0ad5b97322f12685f9/research/grids-and-triangles/triangle-exterior.md), also for disconnected shells. Thus $V_T$ has full rank in $U_T$, its relations are exactly $K_T$, and its determinant in absolute value is $`\delta_T`$. Set $h_T=[U_T:V_T]$. If $M$ is nonsingular the same reasoning at $R$ gives $h=[U_R:V_R]$, with negative determinant for $M$ by inertia. Otherwise set $h=0$.

For the comparison, pairing against the two extra anchors maps $V_T$ onto $`\mathbb Z^2`$. Its two coordinate functionals on exterior generators are the negatives of the two contact sums. Hence $U_R/(V_T\cap U_R)$ has order $h_T$. Moreover
```math
(V_T\cap U_R)/V_R
\simeq
\{x\in\mathbb Z^{20}:\text{both contact sums vanish}\}
/(K_T\vert_{20}).
```
This follows by quotienting first by the 40 shared generators, then by the restrictions of all relations. The lattice of zero contact sums is primitive, giving the minor formula for $e_{T,T'}$. If $M$ is nonsingular we obtain $h=h_T e_{T,T'}$. If singular, the exterior span contains a negative vector since the degree inside $W$ is at least $12-4-4=4$, so the all-ones coefficient vector has negative norm. A subspace containing a negative vector in signature $`(44,1)`$ is nondegenerate. Therefore the span of the 40 generators has rank exactly $`\mathop{\mathrm{rank}}M`$, strictly below 40. The displayed quotient has positive free rank equal to the nullity of $M$. This proves the zero convention from both sides and completes the calculation.

### Reconstruction when the determinant is nonzero

In $3I-A$ the 45 points of $R\cup W$ now give a nonsingular principal block of full rank. The inverse of $D_R$ between leaves on different axes is $1/4$ by elimination of the center. Every point of $X$ or $Y$ sees one leaf, and the two classes see opposite axes. The vanishing Schur complement therefore gives the only missing edges on $F=W\cup X\cup Y$ as
```math
A[X,Y]=-J/4-A[X,W]M^{-1}A[W,Y].
```
No choice of signs on the axes is needed.

From the induced adjacency $B_F$ on these 80 points obtain
```math
12I+2J-B_F^2-B_F=NN^{\mathsf T}+PP^{\mathsf T},
```
where here $N$ records the two anchors of each point of $F$, and $P$ its contacts with $C$. The diagonal identifies the rows with no contact. On them the star procedure recovers all anchors. Indeed an ordinary anchor has twelve rows in $F$ and at most eight contacts with $C$ across these rows by the common-neighbor cap. A selected anchor has ten rows and at most four contacts, since the two corners on the other side of its axis already share its mate with it. Thus each star retains at least four rows. An arbitrary row of $F$ has positive inner product with every retained row of a star precisely if it uses that anchor. Otherwise its two anchors could meet only two members.

The two selected pairs are identified by the stars confined to $X$ and $Y$. The missing ordinary pairs are the five remaining mate pairs. Index the corners in a two-by-two array by their two anchors. The equations with the four selected anchors give every row and column sum of each point's contact array. Ambiguity requires both row and both column sums to be one. Now $PP^{\mathsf T}$ is known. Every corner has at least ten neighbors in $F$ and shares at most two with each other corner. Consequently each has a neighbor with a single contact, whose contact is identified by the sums. Inner products with these rows recover all of $P$. Its columns are independent by these same witnesses. The equations between $F$ and $C$ determine $P A[C]$ and hence the last edges. This proves uniqueness.
