# The two-star rank for nonadjacent roots

**Partial result, 12 December 2026.** Assume a strongly regular graph with parameters $`(99,14,1,2)`$ and adjacency $A$. No symmetry, shell connectivity or lattice minimum is assumed. This gives a necessary condition for [Conway's problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352). It neither constructs nor excludes the graph.

Use the [two-star notation](README.md). For distinct vertices $p,q$ put $L=N[p]\cup N[q]$, with boundary $`W=L\setminus\{p,q\}`$ and exterior $T=V\setminus L$. Denote by $D,E,F$ the boundary adjacency, boundary-to-exterior incidence and exterior adjacency. Write
```math
S=I+2A-J,\qquad s_i=(4I+A)e_i,\qquad
r=\mathop{\mathrm{rank}}_{\mathbb F_7} S.
```

**Theorem.** For every nonedge $pq$ the 28 full columns of $S$ on $L$ have rank 26 over $`\mathbb F_7`$. Their only relations are the two stars $s_p,s_q$. Both integral eigenvector class spaces of the full graph can be represented on the 71 exterior points. The exterior index defined below is prime to seven. The [edge calculation](EDGE.md) supplies the corresponding 27-column input at adjacent pairs.

## Exhaustion at a nonedge

Here $p,q$ are nonadjacent. Each has twelve private neighbors, forming sets $X,Y$, and there are two common points $c,d$. The latter are nonadjacent since they already have two common neighbors. The neighborhoods of $p,q$ induce matchings. Mark the two private mates of $c,d$ on each side. Each marked point has one cross edge between $X,Y$ and each of the ten ordinary points on each side has two, by counting common neighbors with the opposite root.

Thus the cross graph consists of two paths and even cycles. There is no four-cycle, since the two same-side vertices would have a root and both opposite points in common. On a path with an odd number of internal vertices the two endpoints lie on the same side. In this case both paths are of this form, one per side. Otherwise the matching of the endpoints across sides either respects or swaps the marks $c,d$. In the former case neither path can have zero internal vertices. Otherwise a point and its common-site mate would already have their root and the other endpoint in common.

For same-side endpoints we may exchange the roots to put the shorter path first. For opposite-side endpoints we may instead exchange $c,d$. After placing the paths, partition half the remaining number of ordinary points into cycle half-lengths of at least three. This gives 94 bases. In each, enumerate all internal matchings of the ten ordinary vertices on each side, skipping any mate pair with a common cross neighbor since the root is already common. This covers every possible induced $A[L]$ up to relabeling, allowing repetitions.

Over the integers $S^2=49(I+J)$ and $S(4I+A)=7(4I+A-2J)$. Work now over $`\mathbb F_7`$. Both stars are in the kernel and their restriction to the roots is $4I$. Subtracting stars, any additional relation would give a nonzero kernel word supported on $W$. Write it there as $z$ and set $t=4\sum_{w\in W} z_w$. The equations on $W$ and on $T$ give
```math
(3I-D+4J)z=0,\qquad E^{\mathsf T}z=t\mathbf1.
```

The [driver](nonedge_rank.py) supplies the bases. The [checker](nonedge_rank.cpp) performs ordinary elimination on the 26 by 26 matrix, traversing all nonzero solutions up to scalar by setting the last nonzero free variable to one. It also checks the equations at both roots.

For distinct $i,j$ in $W$, let
```math
m_{ij}=2-A_{ij}-\lvert N(i)\cap N(j)\cap L\rvert.
```
This is the required number of their shared neighbors in $T$. A point of $T$ has two neighbors on each of $`X\cup\{c,d\}`$ and $`Y\cup\{c,d\}`$ by the equations at the roots. On each side a pair already has the root in common, so $m_{ij}\le1$. Precisely the labels with $m_{ij}=1$ must occur, each once. The pair $c,d$ cannot occur. There are ten labels with $c$, ten with $d$, and 51 entirely private labels per side. For example $c$ has four known neighbors on $L$, leaving ten in $T$. A pairing of labels across sides must agree on the common points. Use three groups according as the common point is $c$, is $d$ or is absent.

The tests below only discard impossible words.

1. In each group compare the multiset of sums on the $X$ labels with $t$ minus the private contribution on the $Y$ labels. The common point, if present, is counted once.
2. For a private point $i\in X$, start with $m_{ij}$ copies of $z_j$ for each $j\in Y$. If a label $i,c$ is required, remove an entry $t-z_i-z_c$ for its opposite private contact. Do the same for $d$. The remaining entries must pair with sums $t-z_i-z_{i'}$ for the required private labels $i,i'$. Test this by trying all residue pairs for a required sum and recurring on the remaining counts. If a sum already needs more disjoint pairs than exist, reject. Apply the same test at every private point on both sides.
3. For each compatible label pair having total weight $t$, let $C$ be its union. Drop this choice if any boundary point $w$ satisfies
```math
[w\in C]+\lvert N(w)\cap C\rvert>2 .
```
Indeed the exterior point with this contact set would then have too many common neighbors with $w$. Require every label once, and each cross pair $i\in X,j\in Y$ exactly $m_{ij}$ times. These are 286 equations in binary choices. Whenever supply is less than demand reject, when equal take all, and at zero demand forbid all. Otherwise branch by the first selected choice of a positive-demand equation, forbidding each earlier choice. This covers all solutions even if two choices are required and forbidding a choice forces others.

Run `python3 -B nonedge_rank.py` here with a C++20 compiler. The exhaustive counts were

| Stage | Count |
| --- | ---: |
| Cross bases | 94 |
| Charts with internal matchings | 11,760,879 |
| Singular charts | 2,304,313 |
| Maximum nullity | 6 |
| Projective words | 4,257,936 |
| After the sum test | 284,531 |
| After the row test | 7,458 |
| Words admitting the simultaneous contacts | 0 |

This proves the column theorem at nonedges. The scope and separate computational cross-check are in [the record](SOURCES.md).

## Uniform transfer for all pairs

Allow either type of pair. Write $\ell=|L|=28-A_{pq}$. In this section all linear maps use $`\mathbb F_7`$ unless indicated. We have
```math
\begin{aligned}
\ker S\cap \mathbb F_7^L&=\langle s_p,s_q\rangle,
\\ \mathop{\mathrm{im}} S\cap \mathbb F_7^L&=\langle s_p-s_q\rangle,
\\ N=\ker S_{T,L}&=\langle s_p,s_q,e_p-e_q\rangle.
\end{aligned}
```
The first line is proved above and [for edges](EDGE.md). The image lies in the centered kernel since $S\mathbf1=-70\mathbf1$. Each star has sum 18 and $S(e_p-e_q)=2(s_p-s_q)$ modulo seven, proving the second line. Taking preimages supported on $L$ gives the third. The dot product on $N$ is nonsingular. In fact $s_p+s_q$ has norm squared $8$ modulo seven and is orthogonal to the last two vectors in the basis $s_p+s_q,s_p-s_q,e_p-e_q$. The difference of the stars is isotropic and pairs to $8-2A_{pq}$ with $e_p-e_q$.

The $T$ columns span dimension $r-1$ by symmetry and the second line. In the quotient by $\ker S$ with form $S$, their orthogonal complement is the line of $e_p-e_q$ with norm squared $2-4A_{pq}$, a unit. Hence $S_{TT}$ has rank $r-1$ too. Write $B=S_{T,L}$ and $H=S_{TT}$. Then
```math
H^2=-BB^{\mathsf T},\qquad HB=-BS_{LL}.
```
The image of $B^{\mathsf T}$ is $N^\perp$, on which $B$ is injective. Thus $H^2$ has rank $\ell-3$, and $H$ on its image is similar to $-S_{LL}$ on $N^\perp$. The latter space is invariant by symmetry since $N$ is invariant. This gives the whole modular residual operator up to similarity from $S_{LL}$ and $r$. For example, with $d$ the nullity of $S_{LL}$ on $N^\perp$, the numbers of zero-eigenvalue blocks of sizes one and two in $H$ are
```math
98-2r,\qquad r-\ell+2-d .
```
Indeed these follow from the ranks of $I,H,H^2,H^3$. A longer zero block contributes a block shorter by two on the image of $H^2$, and all invertible blocks survive intact.

The column spaces of $B$ and $E^{\mathsf T}$ agree. The two root columns of $B$ are constant $-1$, and $E^{\mathsf T} R_p=2\mathbf1$ with $R_p$ as in the [reconstruction](README.md). Thus $E$ has rank $\ell-3$, and
```math
K=\ker E=\ker B^{\mathsf T}=\ker H^2,\qquad
\dim K=102-2\ell .
```
On this centered space $H=2(F-3I)$. By the block calculation the rank on $K$ is $r-\ell+2$, the number of zero blocks of size at least two. This is also the dimension of $\mathop{\mathrm{im}} S\cap\mathbb F_7^T$ since the columns on $L$ have rank $\ell-2$. Extension by zero intertwines $H$ on $K$ with $S$, so $HK$ gives this entire intersection.

For clarity put $Q=F-3I$ on $K$ and $G=A-3I$ on the full centered space. The latter is the reduction of the lattice $\Lambda$ of integral sum-zero vectors. We obtain an isomorphism preserving the forms induced by the dot product
```math
\ker(Q|_K)/QK\ \longrightarrow\ \ker G/\mathop{\mathrm{im}}G .
```
It is injective by the intersection equality since constants split off, and both dimensions are $98-2r$.

Over the integers $K_{\mathbb Z}=\ker_{\mathbb Z} E$ reduces onto $K$ by the [real rank calculation](README.md#3-the-only-relation-among-the-boundary-rows) and primitivity. By [the residual spectrum](README.md#5-the-residual-spectrum-at-two-roots), the ranks of the integral $-4,3$ eigenlattices on this kernel are $46-\ell,56-\ell$. The equations yield $Q(Q+7I)=0$ there. For $G$ on $\Lambda$ the analogous ranks are $44,54$. Applying [the integral quotient argument](EDGE.md#5-transporting-classes-to-the-exterior) to both operators gives isomorphisms by extension
```math
\frac{\ker(Q+7I)}{Q K_{\mathbb Z}}\simeq
\frac{\ker(G+7I)}{G\Lambda},\qquad
\frac{\ker Q}{(Q+7I) K_{\mathbb Z}}\simeq
\frac{\ker G}{(G+7I)\Lambda}.
```
The dimensions over the residue field are $44-r$ and $54-r$, respectively.

## Consequence for overlapping triangles

Use the lattice of [the triangle overlap calculation by c9915](https://github.com/1337isnot1337/solved-conjectures/blob/ace6a50b1ad87cce022f73ba5ccd1652ac9fde1f/research/conway-99-triangle/OVERLAP.md). Namely
```math
\mathcal L=\mathbb Z^{99}/\ker_{\mathbb Z}(3I-A)
```
has form $3I-A$, rank 45 and absolute determinant $7^{44-r}$. For a set $R$ of vertices let $U_R$ be the perpendicular lattice to its coordinate classes and $V_R$ the lattice generated by its exterior points. Denote $h_R=[U_R:V_R]$ when finite. Put $D_R=3I-A[R]$ and write $\delta$ for the product of the nonzero Smith factors.

**For either type of pair** $`R=\{p,q\}`$,
```math
7\nmid h_R,\qquad
\delta(3I-F)=\det(D_R)\,7^{44-r} h_R^2,\qquad
\det D_R=9-A_{pq}.
```

To see this, the coordinate classes of $R\cup T$ span $\mathcal L$ modulo seven. Otherwise a nonzero linear functional on the reduction, vanishing on those coordinates, lifts to an integer functional on the free lattice $\mathcal L$. Its coordinate values are an integral vector $v$ perpendicular in the ordinary dot product to the $3$-eigenspace of $A$. On this perpendicular space $S$ has eigenvalues $-70,-7$, on the constants and centered part respectively. As $99$ is a unit at seven, $Sv$ vanishes modulo seven. This produces a nonzero kernel word supported on $W$, impossible by the two-star theorem and invertibility of the stars restricted to $R$.

Consequently $\langle R\rangle+V_R$ has full rank and index prime to seven in $\mathcal L$. Pairing with the two roots is onto $\mathbb Z^2$ since each has private neighbors. It gives index $\det D_R$ for $\langle R\rangle\oplus U_R$. Taking determinants yields the formula because $3I-F$ on the exterior generators induces the form of $V_R$, with its kernel exactly their relations by nondegeneracy.

Now let $`\Delta=R\cup\{o\}`$ be a triangle, and $X=N(o)\cap T$ its twelve private neighbors at $o$. Restrict $\ker_{\mathbb Z}(3I-F)$ to $X$. Call the index of this image in the sum-zero lattice there $e_{R,\Delta}$. Then
```math
h_\Delta=h_R e_{R,\Delta},\qquad
v_7(e_{R,\Delta})=v_7(h_\Delta).
```
Indeed pairing against $o$ maps $V_R$ onto $\mathbb Z$, by the negative sum of the coefficients on $X$. Thus $[U_\Delta:V_R\cap U_\Delta]=h_R$. Quotient $V_R\cap U_\Delta$ first by the generators outside $X$ to obtain the sum-zero lattice on $X$ modulo the restrictions of the relations. This gives the second factor, finite since $V_\Delta$ has rank 42 by the [triangle exterior theorem](https://github.com/1337isnot1337/conway-99/blob/142736721631af16126eda0ad5b97322f12685f9/research/grids-and-triangles/triangle-exterior.md).

In particular all three edge restrictions give the same valuation at seven, even for a disconnected shell. In c9915's determinant formula for the common 40 points of $\Delta$ and an intersecting triangle $\Delta'$, with induced adjacency $Z$, this gives
```math
-\det(3I-Z)
=64\cdot 7^{44-r}(h_R e_{R,\Delta} e_{\Delta,\Delta'})^2 .
```
Here $e_{\Delta,\Delta'}$ uses the twenty-point restriction, including the zero convention of the overlap calculation. This separates the two restriction steps. It does not determine either of these last indices.
