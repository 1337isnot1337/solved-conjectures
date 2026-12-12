# What survives deletion of the two stars of an edge

**Partial result for [Conway’s 99-graph problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352), 12 December 2026.** This note complements the [real reconstruction theorem](README.md). It gives a computer-assisted exclusion of extra modular relations, followed by exact rank and integral consequences. The existence question remains open. No symmetry or lattice minimum is assumed.

Suppose $A$ is the adjacency matrix of an $`\mathrm{srg}(99,14,1,2)`$. Choose **any** edge $pq$. Let $L=N[p]\cup N[q]$ and let $T$ be its complement. Let $X,Y$ be the two sets of 12 private neighbors, excluding the endpoints and the common neighbor $c$. In this note $B$ denotes the $24\times72$ incidence from $X\cup Y$ to $T$, and $D$ is adjacency on those 24 sites alone. Write $F=A_{TT}$ and $h=\mathbf1_X-\mathbf1_Y$ on the 24 sites.

**Results.**

1. The rank of $B$ is **23 over every field of prime characteristic at least seven**. Equivalently, the column lattice in $`h^\perp\cap\mathbb Z^{24}`$ has index with no prime divisor above five.
2. Write $S=I+2A-J$, with rank $r$ modulo seven. The kernel of $S$ supported on $L$ is exactly the span of $4e_p+\mathbf1_{N(p)}$ and $4e_q+\mathbf1_{N(q)}$. Thus $S$ on the **27 full columns** has rank 25, even when its principal block has smaller rank. The remaining principal block $S_{TT}$ has rank $r-1$.
3. Over the field of seven elements, restrict $F-3I$ to vectors summing to zero separately on the 12 vertices of degree 11 and the 60 of degree 10. Write $e$ for the number of cycles of $D$ of length divisible by eight. At eigenvalue zero the block counts for sizes one, two and three are respectively
```math
98-2r,\qquad r-25-2e,\qquad 2e .
```
There are no longer blocks.
4. Write $\Lambda$ for the sum-zero integer lattice on all vertices. Every integral $-4$ eigenvector, modulo $(A-3I)\Lambda$, has an integral representative vanishing on $L$. The analogous assertion holds for the $3$ eigenvectors modulo $(A+4I)\Lambda$. Both assertions hold at every edge. The last section describes the exact quotients and their common reduction modulo seven.

## 1. The edge incidence problem

The [two-star description](README.md) gives the following elementary facts. Both $X,Y$ are matched internally and the cross edges give a perfect matching. Relabel along the latter, with $M,N$ the respective mate permutations. Then
```math
D=\begin{pmatrix}M&I\\ I&N\end{pmatrix},\qquad
Dh=0.
```
Its components are cycles of length $4m$ with the $m$ forming a partition of six. Indeed one alternately traverses an internal and a cross edge, and each cross edge changes the side. In a component number the cross edges $0,\ldots,2m-1$ cyclically, with $M$ pairing $0,1$ then $2,3$ and so on, and $N$ pairing $1,2$ then $3,4$ and finally $2m-1,0$.

Let $P=N(c)\cap T$ and $U=T\setminus P$. Each row of $B$ has one contact in $P$ and ten in $U$. On each side, $P$ uses each singleton once, and $U$ uses each nonmate pair once. For instance, two nonmates of $X$ already have the root $p$ in common. Their other common neighbor must be in $U$ since each site of $Y$ sees just one of $X$ and each site of $P$ sees just one of $X$. The only unknown contact data are the two bijections, one for the singletons and one for the pairs.

Put $R=(\mathbf1_X,\mathbf1_Y)$. The graph equation gives
```math
BB^{\mathsf T}=12I-D-D^2+2J-RR^{\mathsf T},\qquad
BF=2J-B-DB.
```
In particular the required number of shared contacts between $X_i$ and $Y_j$ is
```math
H_{ij}=2-[i=j]-[M(i)=j]-[N(i)=j].
```

## 2. Reducing the rank test to finitely many residue words

Fix a prime $\ell\ge7$. We have $B^{\mathsf T}h=0$. Every vector $z$ in this kernel has total sum zero by summing its evaluations on $P$. Hence $D$ preserves the kernel by the second block equation. On the quotient by the line of $h$, the first equation gives
```math
(3I-D)(4I+D)=0
```
since $RR^{\mathsf T}z$ is a multiple of $h$. A nonzero quotient would therefore give an eigenvector with eigenvalue $\lambda=3$ or $-4$, including at seven where these coincide. Both values are units, so we can change the representative by a multiple of $h$ to obtain an actual nonzero eigenvector $z=(x,y)$ of $D$ in the kernel.

Around a cycle, residues satisfy
```math
z_{i+1}=\lambda z_i-z_{i-1}.
```
The transfer matrix has determinant one, and its $`j`$th power has trace $a_j$ given by $a_0=2$, $a_1=\lambda$, $a_{j+2}=\lambda a_{j+1}-a_j$. A nonzero periodic sequence of length $4m$ requires $\ell$ to divide $a_{4m}-2$. For the six possible lengths, trial division gives the following unions.

| Eigenvalue | Possible primes at least seven |
| --- | --- |
| $3$ | 7, 11, 23, 41, 47 |
| $-4$ | 7, 11, 13, 19, 97, 181, 193 |

These are necessary tests on any word.

* For integer lifts of its entries, $z^{\mathsf T}(12I-D-D^2+2J-RR^{\mathsf T})z$ is a multiple of $\ell^2$ because it equals the squared norm of $B^{\mathsf T}z$.
* The multiset $x$ equals the multiset $-y$ by the singleton matching. The nonmate pair sums also match with opposite signs. Removing them from the sums over all unordered pairs on each side leaves equal multisets of mate sums with opposite signs.
* For each $i$, the multiset with $H_{ij}$ copies of $y_j$ must contain the singleton $-x_i$. After removing one occurrence the remaining twenty residues must split into ten pairs with sums $-x_i-x_k$ for $k$ other than $i,M(i)$. This test permits repeated site choices and only compares residue multiplicities. Apply it on both sides.

The [driver](edge_rank.py) checks every initial pair of residues on each eligible cycle, joins the cycles, and normalizes the first nonzero value to one. Only after the tests does it group surviving words by the obvious relabelings. The canonical key allows a common nonzero multiplier, interchange of the two roots, permutation of equal components and independent dihedral maps on their cross edges that preserve the ordered mate matchings or exchange them when the roots are interchanged. An equal key supplies such a relabeling, regardless of whether any symmetry extends to the unknown graph.

| Prime | Partition | Projective words after the tests | Orbits | Contact designs per representative |
| --- | --- | ---: | ---: | --- |
| 7 | $2+2+2$ | 448 | 3 | 0, 8, 0 |
| 13 | $3+3$ | 12 | 1 | 1 |

All other prime, eigenvalue and partition combinations leave no words.

## 3. Excluding the nine contact designs

The [exact cover search](cross_cover.cpp) makes one variable for each allowed pairing of an $X$ label with a $Y$ label. A label is a singleton or nonmate pair. Require the sizes to agree and the combined residue sum to vanish. Use each of the 72 labels on either side exactly once. Each choice contributes one to the demand $H_{ij}$ for every $i,j$ in its Cartesian product.

The search tracks unused variables and the remaining demand in all 288 equations. It rejects insufficient supply, forbids all remaining members of a filled equation, and takes them all if supply equals demand. Otherwise it branches by the first unused member taken in an unfinished equation. This partitions all solutions. The driver checks every returned bijection and all demands directly.

For a candidate $B$ append the row $\mathbf1_P^{\mathsf T}$ to get $E$. Append an isolated site to $D$ to get $D'$. For $i\in U$, the indicator $f$ of its neighbors in $T$ must satisfy
```math
Ef=2\mathbf1-(I+D')E_i,
```
where $E_i$ is column $i$. This follows from the boundary-to-exterior block. A candidate neighbor of $i$ cannot already share two boundary sites with $i$. Neither can two proposed neighbors share two boundary sites with each other, as they would also share $i$. These exclusions include $i$ itself since it has four boundary contacts.

For each tested row the driver chooses a positive unfilled quota and tries all subsets of the remaining contributors of the required size. It then updates all quotas and removes incompatible candidates. No column has zero weight, so there is nothing to add once all quotas vanish. If two rows $i,j$ each have a unique possible answer $f,g$, the answers must satisfy
```math
f_j=g_i,\qquad f_j+f^{\mathsf T}g+E_i^{\mathsf T}E_j=2 .
```
Six of the eight designs at seven and the sole design at thirteen have an empty row list. The two remaining designs at seven have incompatible forced rows. This finishes the rank proof. In particular no choice of the still unspecified matching on $P$ is required.

## 4. Seven-adic consequences

Here all ranks and spaces until the final paragraph use the field of seven elements. Direct multiplication gives $S^2=49(I+J)$ over the integers and $S\mathbf1=-70\mathbf1$. The two asserted star vectors belong to the modular kernel by $S(A+4I)=7(4I+A-2J)$. Each has total sum $18$, a unit. For any kernel word on $L$, subtract a multiple of the first star to leave total sum zero. Write the remaining coefficients at $p,q,c$ as $a,b,d$ and the private coefficients as $z$. The exterior equations give
```math
B^{\mathsf T}z+d\mathbf1_P=0 .
```
Take the product with $B^{\mathsf T}\mathbf1$ using $BB^{\mathsf T}\mathbf1=42\mathbf1$ and $B\mathbf1_P=\mathbf1$. This gives $24d=0$, so $d=0$ and $z=t h$ by the rank theorem. Thus $b=-a$ and the equation at $p$ gives $a=24t=3t$. The word is exactly $t$ times the difference of the two stars. This proves the rectangular rank 25.

In particular the image of $S$ supported on $L$ has dimension one. It consists of sum-zero words in the kernel, and it contains the star difference $S(e_p-e_q)/2$. Thus the full columns indexed by $T$ span dimension $r-1$ by restriction of the image to $T$ and symmetry. In the nondegenerate bilinear space given by $S$ on the quotient by its kernel, their orthogonal complement is the line of $e_p-e_q$, of norm $-2$. This gives the same rank $r-1$ for $S_{TT}$.

The partition $P,U$ for $F$ has quotient with rows $(1,10),(2,8)$. Indeed $P$ is matched and each site of $U$ has two common neighbors with $c$, both in $P$. The sizes $12,60$ are units, and $S_{TT}$ on the two constant directions has determinant 67, also a unit. On the complementary 70-space $W$ put $H=F-3I$, so $S_{TT}=2H$ there and $\mathop{\mathrm{rank}}H=r-3$.

Let $V$ be the 22-space of private vectors summing to zero on each side. The map $B^{\mathsf T}$ is injective on $V$ and takes it into $W$ by the row counts. Its transpose maps $W$ onto $V$. The block identities give
```math
H^2=-B^{\mathsf T}B\quad\text{on }W,\qquad
HB^{\mathsf T}=B^{\mathsf T}(3I-D)\quad\text{on }V.
```
Thus $H^2$ has rank 22. On its image $H$ acts as $3I-D$ on $V$. Over a splitting field each cycle diagonalizes by roots of unity since its length is prime to seven. The two roots of $u+u^{-1}=3$ have order eight since $u^2+u^{-2}=0$. The eigenvalue $3$ therefore occurs twice per cycle whose length is divisible by eight. These vectors sum to zero on each side since each side sum of $Dz$ is the total sum of $z$. Hence $H^j$ has rank $22-2e$ for every $j\ge3$. The rank drops give the block counts asserted above.

## 5. Transporting classes to the exterior

Put $K=\ker(B|_W)=\ker(H^2|_W)$ and $G=A-3I$ on the full sum-zero space. Then $G^2=0$. Extension by zeros intertwines $H$ on $K$ with $G$. By the block counts $K$ has dimension 48 and $H|_K$ has rank $r-25$. The image of $G$ supported on $T$ has this same dimension by the rectangular rank 25, since $S$ kills constants and equals $2G$ on the sum-zero space. This proves injectivity in
```math
\ker(H|_K)/HK\longrightarrow\ker G/\mathop{\mathrm{im}}G.
```
Both dimensions are $98-2r$, so the map is an isomorphism. It preserves the forms induced by the dot product. Thus the same quotient is visible at every edge of one graph.

Over the integers use the lattice $K_{\mathbb Z}$ defined by $Bz=0$ and the two zero sums on $P,U$. Its reduction is all of $K$. Indeed it is a primitive kernel of rank 48 by the same real rank calculation, and the modular dimension is 48. The integer operators $H$ on $K_{\mathbb Z}$ and $G$ on $\Lambda$ satisfy $Q(Q+7I)=0$ in either case. The $-7$ and zero eigenspaces have dimensions $19,29$ locally by the [real spectrum](README.md), and $44,54$ globally. For each $Q$, take the integer kernel of $Q+7I$ modulo the image of $Q$, or the integer kernel of $Q$ modulo the image of $Q+7I$. Each quotient is killed by seven and embeds by reduction into the corresponding modular kernel modulo image. For example, if $v$ is in the first kernel and $v=Qw+7z$, then $z$ is in that kernel too and $7z=-Qz$. The second case is identical with $7z=(Q+7I)z$. The dimensions are the respective kernel ranks minus the modular image rank because both integer kernels are primitive and contain seven times themselves in the respective images. Thus the first dimensions, local and global, both equal $44-r$, and the second both equal $54-r$. The modular isomorphism makes extension by zero injective on each pair of integer quotients. Equality of dimensions makes both maps surjective as claimed.

## Checks and comparisons

Run `python3 -B edge_rank.py` in this directory with Python 3.12 and a C++17 compiler named `c++`. The executable is built in a temporary directory. The test covers all primes at least seven by the transfer trace argument. It gives no rank assertion at two, three or five. The proof uses no automorphism assumption, including in the grouping of residue words.

[YesterdaysLemon Wave 39](https://github.com/YesterdaysLemon/conway-99-research/tree/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave39-edge-local-rank) gives the rank $25-2e$ of the principal matrix on $L$. [Wave 41](https://github.com/YesterdaysLemon/conway-99-research/tree/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave41-evenpart-equality) studies equality at low global rank. [Zhang on one closed neighborhood](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/rooted-integral-rectangle-kernel.md) gives the integral $-4$ class result there. See also his [rank-19 complement of an edge](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/edge-complement.md) and [Smith comparison at a triangle](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/triangle-boundary-smith.md). Here the 72 exterior rows are used to control the full columns on $L$ even on the radical of the principal block. The final compatibility test also relates to [the triangle row method](https://github.com/1337isnot1337/solved-conjectures/pull/1961).

The [source and scope record](SOURCES.md) applies. The self-check included a separate cardinality SAT enumeration of the contact bijections using Python-SAT 1.9.dev27 and CaDiCaL 1.9.5, followed by comparison of the recovered designs. This was a second implementation by the same researcher. There has been no independent mathematical review or Lean verification.
