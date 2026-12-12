# Edge differences and the alternating sums around squares

[Seven-element code](README.md) · [Sources](SOURCES.md) · [Issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352)

**Partial result, 12 December 2026.** Suppose $A$ is the adjacency of a Conway graph. Form an integral matrix $H$ on its 693 edges as below. Over the reals its rank is 692. If the Seidel rank modulo seven is 36, **every cofactor of $H$ is a nonzero multiple of $`7^{26}`$**. This follows by comparing the two restricted eigenspaces on the same edge differences. We also give real bounds for square sums and a second rank test on the 594-dimensional unsigned incidence kernel. The tests leave the existence question open.

## The two matrices

Let $B$ be unsigned vertex-edge incidence. For each edge call the third vertex of its unique triangle its tip, and let $C$ be vertex-edge incidence with the tip only. Let $P$ average the three weights in each triangle, as an operator on edge weights. Let $O$ be adjacency of opposite edges of squares. Every edge has twelve opposite edges. Put

```math
F=I-B^\mathsf T B,\qquad H=2(12I-O)+3F(I-P)F .
```

For each square choose cyclic order and let $s$ have entries $`1,-1,1,-1`$ on the four successive edges and zeros elsewhere. Define

```math
\Pi=\sum_s ss^\mathsf T
   =13I+O+3P-B^\mathsf T B.
```

Indeed each edge occurs twelve times. Two incident edges co-occur once unless they are mates in a triangle, and disjoint edges co-occur exactly when opposite. In particular $`B\Pi=0`$.

The matrix $H$ is positive semidefinite. Its kernel over the reals consists of constants by [connectivity of opposite edges](../conway-99-transport/PROOF.md), since $F$ preserves constants. We give a second description valid over the integers. Choose either direction on edge $e=ij$ and put $`d_e=e_i-e_j`$. Set

```math
a_{ef}=d_e^\mathsf T(3I-A)d_f,\qquad
b_{ef}=d_e^\mathsf T(4I+A)d_f.
```

Then $`H_{ef}=a_{ef}b_{ef}`$. To see this, put $`X=X(x)=\sum_e x_e d_e d_e^\mathsf T`$ for real weights $x$. These are symmetric matrices of row sum zero. On $`\mathbf1^\perp`$ the two operators defining $a,b$ are seven times orthogonal complementary projections. The two off-diagonal blocks of $`AX-XA`$ in this splitting are transposes up to sign, each seven times a block of $X$ up to sign. Therefore

```math
\sum_{i\lt j}(AX-XA)_{ij}^2
=\mathop{\mathrm{tr}}((3I-A)X(4I+A)X)
=\sum_{e,f}a_{ef}b_{ef}x_e x_f.
```

At the two diagonals of a square the entries of the commutator, up to signs, are the sum and difference of the two opposite-edge differences. Their squares give the first term of $H$. On a triangle, writing $`d=Bx`$, the three commutator entries are differences of the three labels $`d_i+x_{jk}`$, one per vertex of that triangle. Their squares sum to three times the squared deviation from their mean. On edges the labels are $`x+C^\mathsf T d`$, which differ from $Fx$ by a triangle constant. This gives the other term and proves the identity.

## Rank modulo seven

Let $`S=I+2A-J`$ and $`r=\mathop{\mathrm{rank}}_7 S`$. Over the field of seven elements, $a$ is the Gram matrix of the differences $`v_e=S d_e`$ under the nondegenerate form

```math
g(Su,Sw)=-u^\mathsf T S w/2
```

on the Seidel image. We have $`b=-a`$ in this field. Hence $`-H`$ is the Gram matrix of the symmetric tensors $`v_e\otimes v_e`$. In particular

```math
\mathop{\mathrm{rank}}_7 H\le r(r+1)/2 .
```

Every principal cofactor is nonzero by the real rank and constant kernel, and all cofactors agree since the adjugate is a multiple of the all-ones matrix. At $r=36$ the rank bound is 666. A square integer matrix of order 692 and rank at most 666 modulo seven has determinant divisible by $`7^{26}`$, by Smith form. This does not exclude $r=36$.

In fact there are at least 27 independent edge weightings over the field at this rank with

```math
S X(x) S=0.
```

This is the kernel of the tensor map itself. Every such weighting has sum zero by contraction with $g$, since $`a_{ee}=8`$. One is the constant weighting. For any such weighting the commutator $`Y=AX-XA`$ commutes with $A$ modulo seven. Indeed $`[A,Y]=-2(A-3I)X(A-3I)`$ there, using $`X\mathbf1=0`$ and $`(A-3I)^2=2J`$. Conversely the same identity proves the reverse implication. The kernel of the Gram matrix may be larger than that of the tensor map.

## Bounds on the square sums

Over the reals put $`D=\ker B`$ and write $`\pi_D`$ for orthogonal projection onto it. For $`x\in D`$ the quadratic form $`x^\mathsf T\Pi x`$ is bounded below and strictly bounded above for nonzero $x$ by the sums of squared component lengths times the coefficients in this table.

| Orthogonal component in $D$ | Dimension | Lower | Upper |
| --- | ---: | ---: | ---: |
| Triangle constants in $D$ | 132 | 14 | 28 |
| $`\pi_D C^\mathsf T`$ applied to the 3-eigenspace | 54 | $`17/3`$ | $`51/2`$ |
| $`\pi_D C^\mathsf T`$ applied to the $`-4`$ eigenspace | 44 | $`640/59`$ | $`80/3`$ |
| Orthogonal remainder | 364 | 2 | $`53/2`$ |

In particular, for arbitrary weights the sum of the squared alternating square sums is at least twice the squared Euclidean distance to weights of the form $`x_{ij}=f_i+f_j`$. For the narrower arithmetic test, on the kernel $D$ now formed **over the field of seven elements**, the restriction of the symmetric bilinear form

```math
\Pi-2I+2P+C^\mathsf T C
```

has rank at most $`r(r+1)/2-99`$. At rank 36 this is at most 567. Here restriction means pairing two vectors of the kernel. The dot product on that kernel can be degenerate in this field.

### Proof of the compression

Let $`G=3I-A+J/9`$ and $`G'=4I+A-2J/11`$. Both kill constants. The two positive semidefinite forms on real edge weights with matrices $`(a_{ef}^2)`$ and $H$ are given by

```math
\mathop{\mathrm{tr}}(G X G X),\qquad
\mathop{\mathrm{tr}}(G X G' X).
```

On $D$, $X$ has zero diagonal and edge entries $`-x_e`$. The two forms on this space are respectively

```math
2(\Pi-2I-12P),\qquad 53I+3P-2\Pi.
```

For the first formula, the edge entries of $`AX+XA`$ are $`-(3P-I)x`$. Those of $`AXA`$ are $`(I-O)x`$ by zero incidence sums and the opposite-edge rule. Substitution gives the first identity. The formula for $H$ follows from its definition.

Consider the direct sum of $D$ and the edge vectors $`B^\mathsf T f`$ with $`f\perp\mathbf1`$. This is the space of all weights of sum zero over either field, since

```math
BB^\mathsf T=14I+A
```

is invertible on the centered vertex space over both fields. The incidence matrix has full row rank by the triangles and connectivity. For $`y=B^\mathsf T f`$ we have

```math
X(y)=\mathop{\mathrm{diag}}((14I+A)f)
-\mathop{\mathrm{diag}}(f) A-A\mathop{\mathrm{diag}}(f).
```

Thus $`GX(y)G`$ equals $`G\mathop{\mathrm{diag}}(u)G`$ for $`u=(22I+A)f`$. Likewise $`GX(y)G'=G\mathop{\mathrm{diag}}(u)G'`$ with $`u=(15I+A)f`$. Both reparametrizations are invertible on the centered vertex space over both fields. In the respective parameters $u$ the vertex blocks are the entrywise products of $G$ with $G$ and $G'$ restricted to that space, namely

```math
M=(87I+7A)/9,\qquad M'=(1178I-70A)/99.
```

The cross blocks applied to $`x\in D`$ are the diagonals of $`GX(x)G`$ and $`GX(x)G'`$, respectively $`-2Cx`$ and $`2Cx`$. Indeed only the matched neighbor pairs at each vertex contribute. The blocks $M,M'$ are positive definite over the reals and nonsingular modulo seven.

Eliminating these 98 coordinates leaves forms on $D$ with matrices

```math
2(\Pi-2I-12P)-4C^\mathsf T M^{-1} C,\qquad
53I+3P-2\Pi-4C^\mathsf T (M')^{-1} C.
```

Over the reals the first is positive semidefinite and the second positive definite, since $H$ has only its constant kernel. Modulo seven the first is twice the asserted restricted form. On all zero-sum weights the tensors used in the rank proof have zero contraction under $g$, one independent linear constraint in the symmetric tensor space. Removing the invertible 98-dimensional block proves the claimed rank bound.

### The real components

Let $L$ be edge-triangle incidence, $N$ vertex-triangle incidence. Then $`L^\mathsf T L=3I`$, $`3P=LL^\mathsf T`$, $`BL=2N`$, $`CL=N`$ and $`NN^\mathsf T=7I+A`$. Thus the first component is $`L\ker N`$, of dimension 132, and is killed by $C$. As $`CC^\mathsf T=7I`$ and $`BC^\mathsf T=A`$, on vertex eigenvectors of eigenvalue $`t=3,-4`$ one gets

```math
C\pi_D C^\mathsf T=c_t I,\qquad c_t=7-t^2/(14+t).
```

These give two orthogonal injective images. The compression of $P$ to each is multiplication by

```math
p_t=1-\frac{4(7+t)}{3(14+t)} .
```

Indeed $`L^\mathsf T\pi_D C^\mathsf T f=(14-t)N^\mathsf T f/(14+t)`$ and $`\pi_D L N^\mathsf T=\pi_D C^\mathsf T`$, the latter because $`LN^\mathsf T=B^\mathsf T+C^\mathsf T`$. Both $C$ and $P$ vanish on the orthogonal remainder, since the projections of the triangle constants onto $D$ lie in the first three components. Substituting $`c_t,p_t`$ into the two eliminated forms gives the table. The table bounds the quadratic form without assuming that $`\Pi`$ preserves these components.

### Checks and limits

Run `python3 -B edge_forms.py` here. The [checker](edge_forms.py) verifies the two entrywise identities for $H$ and $`\Pi`$ on the nine-vertex rook and 243-vertex Golay graphs, using their own valencies and restricted eigenvalues. It also verifies the rational endpoints for the two mixed components at the target parameters. No graph of order 99 is supplied by these controls. There was no independent review or Lean verification.

## The factor 192 in a square exterior

This separate consequence sharpens the square test in [Zhang's exterior reduction](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/square-exterior.md). Take an induced square $Q$ in the full graph and let $W$ be the vertices outside $Q$ that see it. As in that reduction, $W$ has four caps, each adjacent to the ends of one edge, and ten private neighbors per corner. Opposite corners have already used both common neighbors, and the unique common neighbor of adjacent corners is their cap. Let $F$ be the induced adjacency on the remaining 51 vertices. Put $T=4I+F$, $G=3I-A+J/9$ and let $r$ be the Seidel rank modulo seven. For some integer $m$ one must have
```math
9\det G_{WW}=192^2\cdot7^{44-r}m^2,\qquad
\det T=384\cdot7^{54-r}m^2,\qquad
6\det(T+J)=35\det T.
```
These allow zero determinants.

For the first identity write $G$ as the Gram matrix of $y_i$. Each vertex satisfies $`4y_i+\sum_{j\sim i}y_j=0`$ since $G(4I+A)=0$. Replace one private neighbor at each corner in $W$ by that corner to get $W'$. Express the 44 vectors on $W$ using the vectors on $W'$ and the four relations at the corners. This change has determinant of absolute value $`\det(4I+A_{QQ})=6\cdot4\cdot2\cdot4=192`$, by the private incidences. By [Davis's principal-minor calculation](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/square_certificate.md), $`9\det G_{W'W'}`$ is a rational square and $r$ is even. This square is integral by expanding the rank-one summand, and divisible by $`7^{44-r}`$ since $9G$ has rank $r$ modulo seven. Thus it equals $`7^{44-r}m^2`$. Squaring the change determinant proves the first identity, even for dependent vectors.

On the complement $Z$ of $W$ the matrix $4I+A$ restricts to $`(4I+A_{QQ})\oplus T`$. Its nonzero eigenvalues on the full graph are 18 and 54 copies of seven, on the orthogonal complement of the image of $G$. Completing orthonormal bases of the two spaces to an orthogonal matrix and equating complementary minors in absolute value gives
```math
192\det T=18\cdot7^{54-44}\det G_{WW}.
```
This proves the second identity. If $T$ is singular then its image contains the all-ones vector, since the kernel of a principal block of a positive semidefinite matrix extends by zero to its kernel and $`(4I+A)\mathbf1=18\mathbf1`$. Both determinants in the last identity vanish. Otherwise the 55 Gram vectors of $4I+A$ indexed by $Z$ span. The vector with pairing one with all vectors is the sum of all 99 vectors divided by 18, of squared norm $99/18$. Projecting to the corners accounts for $4/6$ of this squared norm. Thus $`\mathbf1^\mathsf T T^{-1}\mathbf1=29/6`$ and the determinant lemma gives the last identity.

In Zhang's notation this yields $`\Delta_F=28\det T-3\det(T+J)=21\det T/2`$. The [augmented product formula by c9920](https://github.com/1337isnot1337/solved-conjectures/blob/bbcf768f847f813228f4febad7aa6aa9d8794d0f/research/conway-99-claims/PRODUCT.md) uses the factor 192 with both eigenspaces and also works with a singular exterior. Neither calculation eliminates all candidate exteriors.
