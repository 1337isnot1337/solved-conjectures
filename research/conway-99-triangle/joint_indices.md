# A joint index for the two eigenspaces across a cut

[Conway problem, #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Overlapping exteriors](OVERLAP.md) · [Integer tests](check_joint_indices.py)

**Partial result, 12 December 2026.** At any triangle with a cubic shell of $c$ connected components, the centered contact index $g$ satisfies

```math
7^{r+c-37}g=7^b h_+h_- .
```

Here $r$ is the mod-seven rank of $`27I-9A+J`$. The two $h$ indices measure the saturation of the exterior span in the respective full graph quotients. The first occurs in the [paired exterior determinant](OVERLAP.md#two-exteriors-and-their-shared-determinant). The exponent $b$ counts common reductions of integral fields from the two eigenspaces supported on this exterior. The result accounts for both eigenspaces even if the shell is disconnected. It uses no symmetry or minimum assumption.

At the **40 common sites** of two incident triangle exteriors there are at least $`44-r`$ independent centered mod-seven relations. When their paired determinant is nonzero and its index is prime to seven, these relations represent a full eigenspace quotient **bijectively**. The singular case has a separate index bound below.

## A cut in an integral two-eigenvalue module

Work in a free abelian group $L$ of finite rank, with an endomorphism $A$ satisfying $`(A-\theta I)(A-\rho I)=0`$ for integers $`\theta\gt\rho`$. Set $`q=\theta-\rho`$. Let $`L_+,L_-`$ be its integral eigenspaces in that order, and $`s=[L:L_++L_-]`$. Take any surjection $`\pi:L\to X`$ onto a free abelian group. Write $`Y=\ker\pi`$. A bar on a sublattice in this section means saturation in its ambient group. Put

```math
\begin{aligned}
U_\pm&=\pi L_\pm,\qquad
h_\pm=[\overline U_\pm:U_\pm],\qquad
\eta=[X:\overline U_++\overline U_-],
\\ F_\pm&=L_\pm\cap Y,\qquad
\kappa=[\overline{F_++F_-}:F_++F_-],
\\ I_0&=\overline U_+\cap\overline U_-,\qquad
d=\mathop{\mathrm{rank}}I_0,\qquad
Q=\pi(A-\rho I)Y,\qquad g=[I_0:Q].
\end{aligned}
```

**Index identity.** All these indices are finite and

```math
s g=q^d \eta h_+h_-\kappa.
```

To see this, put $`C=U_+\cap U_-`$ and $`P=L_++L_-`$. The map $`\phi=\pi(A-\rho I)`$ on $Y$ also equals $`-\pi(\theta I-A)`$, so $`Q\subset C`$. On $`P\cap Y`$ its image is exactly $qC$. Indeed the two summands in a decomposition have opposite restrictions, and every such pair of restrictions can be lifted. Thus $`qC\subset Q\subset C`$. Its kernel on $`P\cap Y`$ is $`F_++F_-`$, and on $Y$ it is the saturation of that sum since $`qL\subset P`$. In particular $`d=\mathop{\mathrm{rank}}Y-\mathop{\mathrm{rank}}F_+-\mathop{\mathrm{rank}}F_-`$.

Calculate the index of $P$ first by restriction and then on the kernel.

```math
s=[X:U_++U_-]\,[Y:P\cap Y]
  =[X:U_++U_-]\,\kappa\,\frac{q^d[I_0:C]}{g}.
```

The addition map from the direct sum of the two saturated images has kernel isomorphic to $I_0$. On the two unsaturated images the kernel corresponds to $C$. Hence $`[X:U_++U_-][I_0:C]=\eta h_+ h_-`$, proving the identity.

## Meaning for the Conway graph

Write $A$ for adjacency and use the centered lattice $`L=\mathbf1^\perp\cap\mathbb Z^{99}`$. The eigenvalues are $`\theta=3,\rho=-4`$, with ranks 54 and 44. Then $`s=7^r`$. The map from $L$ to $L/7L$ given by $`A+4I`$ has kernel exactly $`L_++L_-`$ by the eigenprojections with denominator seven. On the centered subspace mod seven it has the same rank as $`27I-9A+J`$, which kills constants. This uses $`7\nmid99`$.

For a nonempty set $W$ of sites let $R$ be the rest. Use restriction to $R$ as $`\pi:L\to\mathbb Z^R`$, surjective by adjusting one site in $W$. Then $Y$ consists of centered vectors on $W$, extended by zero. Write $`Z=A[W]`$ and $`B=A[W,R]`$. Thus $`Q=B^{\mathsf T}Y`$, and $g$ is the gcd of the full-rank minors of the matrix of differences of rows of $B$ from one fixed row. The zero-rank convention is one.

The two $F$ lattices are exactly the centered integral eigenvectors of $Z$ for 3 and $-4$. Indeed an extremal centered Rayleigh quotient already forces the zero extension to be an eigenvector of the full graph. The quotient in $`\kappa`$ has exponent dividing seven, and

```math
\kappa=7^b,\qquad
b=\dim_{\mathbb F_7}\big((F_+\bmod7)\cap(F_-\bmod7)\big).
```

Both $F$ lattices are primitive, and the kernel of their addition map after reduction is precisely this intersection. These are reductions of integral lattices, which can differ from kernels formed after reduction.

Equivalently $`h_\pm`$ is the index of the span of the $W$ coordinates in its saturation in $`\mathbb Z^{99}/L_\pm`$. Quotienting this last group by the $W$ coordinates gives $`\mathbb Z^R/U_\pm`$, whose torsion has order $`h_\pm`$.


## One exterior, including disconnected shells

Take $W$ to be the 60-site exterior of a triangle $T$. Now $R$ consists of the triangle and the 36 sites of its cubic shell $D$, in three fibers of size twelve. Omit the three zero columns of $B$ when acting on shell vectors. Denote by $P$ the three-by-36 fiber incidence matrix. Let $c$ be the number of connected components of $D$. Each component $D_j$ meets each fiber in the same number of sites by the cross matchings, and that number is even by the internal matching. Write $`n_j=6a_j`$ for its order, so $`\sum a_j=6`$.

By [spectral transfer](https://github.com/1337isnot1337/conway-99/blob/142736721631af16126eda0ad5b97322f12685f9/research/grids-and-triangles/triangle-exterior.md) the ranks of $`F_+,F_-`$ are 18 and $`7+c`$. Each exterior site meets component $D_j$ in exactly $a_j$ neighbors. Indeed $`B^{\mathsf T}B`$ acts by $`(3I-D)(4I+D)`$ on vectors of zero fiber sums. Thus $B$ kills the component constants of weighted sum zero. The six contacts have the asserted proportions.

Write a restriction in $X$ as $`(t,u)`$ on the triangle and shell. Its necessary and sufficient conditions for membership in each saturation are

```math
\begin{aligned}
\overline U_+:\quad & Pu=(3I-A[T])t,
\\ \overline U_-:\quad & Pu=-(4I+A[T])t,\qquad
\sum_{x\in D_j}u_x=-a_j\sum_i t_i \quad(1\le j\le c).
\end{aligned}
```

The fiber equations are the eigenvalue equations at the triangle. For the minus sign the shell has sum $`-6\sum_i t_i`$, hence the exterior has sum $`5\sum_i t_i`$. Summing the shell equations over $D_j$ gives seven times the stated component equation. For sufficiency, these spaces have dimensions 36 and $`37-c`$, exactly the ranks of the restricted eigenspaces. There is just one dependence among the prescribed fiber and component sums since every fiber meets every component. Saturation gives every integer point in the rational image.

Consequently $I_0$ consists of zero triangle coordinates and shell coordinates with zero sums on every fiber and component. Its rank is $`d=34-c`$. When $`c=1`$ the index $g$ is the [connected-shell index](CONNECTED.md#a-computable-lattice-index) by transposing the centered contact matrix in the basis of differences within each fiber.

The map $`(t,u)\mapsto Pu-(3I-A[T])t`$ is onto $`\mathbb Z^3`$ and has kernel $`\overline U_+`$. It takes $`U_-`$ onto $`7\mathbb Z^3`$ since the three triangle coordinates range freely. For this last fact apply $`3I-A`$ to a difference of a private neighbor of one triangle site and an exterior site. The same argument with $`4I+A`$ works for $`U_+`$. Thus $`\eta=7^3`$. Substituting proves

```math
7^{r+c-37}g=7^b h_+h_-.
```

### A denominator bound for recovery

Let $`V=\ker_{\mathbb Z} P`$ and let $X_+$ consist of the shell parts of integral 3-eigenvectors vanishing on $T$. Surjectivity onto the three triangle coordinates gives $`[V:X_+]=h_+`$ by setting $`t=0`$ in the restriction. In particular $`h_+`$ divides $g$ when the shell is connected, since $`B^{\mathsf T}Y\subset X_+`$.

Suppose $`Bv=x-\bar x\mathbf1`$ for a rational shell vector $v$, an integral exterior column $x$ and its mean $`\bar x`$. Set $`z=(3I-D)v`$. If $`u\in X_+`$ and $w$ is the corresponding exterior field, then $`w`$ is centered and $`(3I-D)u=B^{\mathsf T}w`$. Hence

```math
z^{\mathsf T}u=x^{\mathsf T}w\in\mathbb Z .
```

It follows that multiplying $z$ by $`h_+`$ makes every within-fiber difference integral. In particular, $`h_+=1`$ suffices for integrality modulo fiber constants even if $g$ is large. This applies to the shifted columns in [the parallel recovery method](https://github.com/1337isnot1337/solved-conjectures/pull/1961). For a known $r$ the relevant index is read from the exterior alone by $`h_+^2=\delta(3I-Z)/(16\cdot7^{44-r})`$, where $`\delta`$ is the product of the nonzero Smith factors.

## Two incident triangles

Take $W$ to be the intersection of the two exteriors, so $`\lvert W\rvert=40`$. Call the five sites in the union of the triangles the core $D_0$. The cut notation is now recomputed from this $W$. Put $`k_\pm=\mathop{\mathrm{rank}}F_\pm`$. Here $`d=39-k_+-k_-`$ and $`7^5`$ divides $`\eta`$. Indeed the five equations given by restricting $`A-3I`$ to the core use only $R$ coordinates. The map onto these five coordinates is surjective over the integers, by private neighbors. It sends $`\overline U_+`$ to zero and $`\overline U_-`$ into $`7\mathbb Z^5`$. Therefore

```math
7^{r+k_++k_-}g
 =7^{39+b}\eta h_+h_-,\qquad
7^{44+b}h_+h_- \ \text{divides}\ 7^{r+k_++k_-}g.
```

For instance, if both restricted kernels vanish, $g$ is divisible by $`7^{44-r}h_+h_-`$. When $`3I-Z`$ is nonsingular, $`h_+`$ here is exactly the common index in [the paired determinant formula](OVERLAP.md#two-exteriors-and-their-shared-determinant), hence a multiple of the $`h_+`$ of **each** incident triangle.


### Relations on the common sites

Use $`L_7=L/7L`$ and let $`P_+,P_-`$ denote the reductions of $`L_+,L_-`$ inside it. They have dimensions 54 and 44 by primitivity. Their intersection $S$ is the image of $`A+4I`$ on $L_7$, of dimension $r$. Indeed the image lies in both, using $`A+4I\equiv A-3I`$. The sum $`P_++P_-`$ equals the kernel by the integral projection argument above, so the dimensions give equality for the intersection.

Let $C_W$ be the space of centered words supported on $W$ and killed by $`A-3I`$ mod seven. On centered vectors supported on $W$, the image of $`A+4I`$ vanishes at the entire core. The restriction of $S$ to these five sites has rank five by the private-neighbor construction. The domain of the restricted map has dimension 39. Consequently

```math
\dim C_W \ge 39-(r-5)=44-r .
```

No nonsingularity assumption is used. A general upper bound comes from the canonical map

```math
C_W\longrightarrow (P_++P_-)/P_+\simeq P_-/S.
```

Its kernel consists of the reductions from $L_+$ that vanish on $R$. If $`u_+`$ is the number of nonzero Smith factors of $`L_+\to\mathbb Z^R`$ divisible by seven, this kernel has dimension $`k_++u_+`$ by reduction of the restriction matrix. The target has dimension $`44-r`$. Thus if $`3I-Z`$ is nonsingular and $`7\nmid h_+`$, the map is an isomorphism. In particular the same residual space has a unique representative on each such common exterior. Projecting onto $`P_+/S`$ instead gives kernel dimension $`k_-+u_-`$ with the analogous definitions.

### Additional check on the single-triangle normalizations

For one triangle the two Gram determinants in the ordinary dot product are

```math
\det F_+=\frac{5\cdot7^{r-37}\det(4I+D)}{256h_+^2},
\qquad
\det F_-=\frac{4\cdot7^{r+c-37}\prod_j\tau(D_j)}{9h_-^2},
```

where $`\tau`$ counts spanning trees. In this paragraph $D$ again denotes the 36-site shell. The absolute products of nonzero eigenvalues of $`3I-Z,4I+Z`$ are respectively

```math
\frac{5\cdot7^7}{16}\det(4I+D),\qquad
\frac{4\cdot7^{18}}{3}\prod_j n_j\tau(D_j)
```

by spectral transfer and the matrix-tree theorem. Divide by the corresponding nonzero Smith products to obtain the kernel determinants as in [the quotient calculation](OVERLAP.md#two-exteriors-and-their-shared-determinant). The first Smith product was computed there.

For the second use $`\Lambda=\mathbb Z^{99}/L_-`$ with form $`4I+A`$. Its determinant is $`2\cdot7^{54-r}`$, since the [negative eigenlattice has determinant](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/square_certificate.md) $`9\cdot7^r`$. Denote by $H$ the saturation of the exterior span in $`\Lambda`$. The perpendicular to $H$ in $`\Lambda^*`$ has rank $`c+2`$. It consists of the sums

```math
\sum_{i\in T} x_i e_i +\frac17\sum_j y_j \sum_{a\in D_j} e_a,
\quad \sum_j n_j y_j=0,
\quad (3I+J)x\in\mathbb Z^3,\quad x_i+y_j\in\mathbb Z.
```

Indeed the displayed vectors pair to zero on the exterior by component balance. The two rational summands are orthogonal, positive definite and of total dimension $`c+2`$, and the remaining conditions are integrality of pairings with triangle and shell generators. The integral $x,y$ give a sublattice of determinant

```math
54\cdot 7^{1-c}\cdot\frac{36\prod_j n_j}{(\gcd_j n_j)^2}.
```

Here the second form is diagonal with entries $`n_j/7`$ restricted by the single weighted sum. Before scaling, the perpendicular primitive-sum kernel has determinant $`36\prod n_j/(\gcd n_j)^2`$ by taking the squared dual length of the primitive sum functional times the ambient determinant. To pass to all pairings, the $x_i$ have one common fraction $t$, all $y_j$ have the opposite fraction, and $`6t`$ is integral. Solving the weighted sum requires and suffices that $`36t\in(\gcd n_j)\mathbb Z`$. Since $`6\mid\gcd n_j\mid36`$, there are $`36/\gcd n_j`$ such fractions. Divide the determinant by the square of this index.

Finally $`\det H=\det\Lambda\cdot\det(H^\perp\cap\Lambda^*)`$ by extending a basis of $H$ and taking the complementary block of the inverse Gram matrix. Multiplication by $`h_-^2`$ gives

```math
\delta(4I+Z)=3\cdot7^{55-r-c}h_-^2\prod_j n_j .
```

This gives the second formula, including $`c=1`$.

## Checks and scope

[The checker](check_joint_indices.py) uses row Hermite forms to compute the indices independently. Its arguments are optional. Run it with Python 3, NumPy and python-flint. With no directory it checks all 510 nonempty proper subsets of the nine-vertex rook graph. Pass the [same eight control graphs](overlap_sources.md#reproducing-the-check) to test one triangle and one incident pair through vertex 1 in each strongly regular graph of parameters $`(243,22,1,2)`$. It checks the adjacency identities first. The general module identity passed all 526 cuts with python-flint 0.9.0. The controls use different eigenvalues. The specializations at order 99 are written arguments and have no independent review.

See [sources and scope](overlap_sources.md) for the prior work and repeated searches. The graph is still hypothetical. No cut has been proved impossible in every graph.
