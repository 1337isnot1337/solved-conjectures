# Selective pinching for two-row Schatten compression

**Partial theorem, 12 December 2026.** This is work on [Audenaert, Conjecture 1, p. 2](https://arxiv.org/pdf/math/0702186v2#page=2), tracked in [issue 213](https://github.com/1337isnot1337/solved-conjectures/issues/213). The restriction below is on a sum over selected columns. The other columns need no simultaneous choice of bases. In particular the full row Gram can fail to have a paired decomposition.

## Statement

Let $`1\lt p\lt2`$, $`b=p/2`$, $`s=b/(1-b)`$. Let $T$ be any complex matrix partitioned into two block rows and finitely many block columns $F_j$. Write

```math
 C_{ij}=\|T_{ij}\|_p,\quad S_j=F_jF_j^*,\quad
 S=\sum_j S_j=TT^*,\quad J=(CC^T)^{b-1} C .
```

Negative powers are taken on the support and are zero on the kernel. We assume $C$ has rank two. Rank at most one is covered by [Audenaert, Section 4](https://arxiv.org/abs/math/0702186v2). Zero entries of $C$ are allowed.

Pick numbers $`0\le t_j\le1`$. The only requirement is

```math
 t_j=1 \quad\text{if}\quad
 C_{1j},C_{2j},J_{1j},J_{2j}\ \text{are all strictly positive}.
```

Set $`H=\sum_j t_j S_j`$. Choose orthonormal bases in the two row spaces. Pair axes from different rows, allowing singletons, and let $E$ erase the entries between different pairs or singletons. Thus $`E(R)=\sum_k P_k R P_k`$ for the corresponding projections. Call $H$ paired if some such $E$ fixes it.

**Theorem.** The selective pinching bounds are

```math
\begin{aligned}
 \|C\|_p^p-\|T\|_p^p
 &\le b\,\mathrm{Tr}\, H\left[(E(S^b))^{-1/s}- S^{b-1}\right]
 \\ &\le b\,\mathrm{Tr}\,(E(H)-H)S^{b-1}.
\end{aligned}
\tag{1}
```

The first bound always holds. Use the second bound only if $`\ker S\subseteq\ker E(H)`$, in particular if $S$ is invertible or $`E(H)=H`$.

Consequently, **one paired choice of $H$ suffices for the lower inequality**, regardless of the other columns. More generally it suffices that the first or second upper bound in (1) be nonpositive. A strict counterexample would have to make both bounds strictly positive for every allowed choice.

For example, for two columns with $`J_{21}\le0`$ one may take $`H=F_2 F_2^*`$. It suffices that

```math
 [T_{12}^*T_{12},T_{22}^*T_{22}]=0.
 \tag{2}
```

Indeed, in a common right eigenbasis the images are orthogonal within each row. Pair the two images of each basis vector, keeping any nonzero image by itself if the other vanishes. Complete the unused spaces with singletons. Applying the same argument to $`T^*`$ gives the alternative condition $`[T_{11}T_{11}^*,T_{12}T_{12}^*]=0`$, since the scalar gradient matrix then transposes by singular value decomposition. In particular, a multiple of an isometry or of a coisometry at the opposite corner $T_{12}$ works. These tests do not require any commutation in the column or row containing the nonpositive coefficient.

## Dependencies and the new step

[Yicen Ma, *Diagonal Blocks and Paired Row Gram Matrices*](https://doi.org/10.5281/zenodo.24859002), Theorems 1–2 and Sections 5–7, proves scalar support, the signed-column formula and separation over pairs. Ma's paired hypothesis uses $S$. We keep the **full powered test matrix** variable in the Epstein argument for a signed column. Its resulting concavity allows separate treatment of those columns before pinching. Only $H$ then appears in the error. We include the needed arguments to specify the powers, directions of comparison and boundary conventions.

## Scalar support and column values

For $`C_{ij}\gt0`$ define $`w_{ij}=J_{ij}/C_{ij}^{p-1}`$. On a zero cell set the weight to zero and **require that cell to stay zero in every test**. Write $`L_j(F)=\sum_i w_{ij}\|F_i\|_p^p`$ for a test column on the two rows. By Ma's Theorem 1, $`B\mapsto\|B^{\circ 1/p}\|_p^p`$ is convex on nonnegative two-row tables, with the power entrywise. On the relative interior of the face of $`C^{\circ p}`$, its derivative is $w$ by differentiation of the trace power. By homogeneity and continuity to the boundary of that face,

```math
 \sum_j L_j(F_j)=\|C\|_p^p,\qquad
 \sum_{ij} w_{ij} D_{ij}^p \le \|D\|_p^p
 \tag{3}
```

for every nonnegative scalar table $D$ with the prescribed zero cells.

For $`W\succ0`$ on the row space put $`Z=W^{1/s}`$ and define

```math
 h_j(W)=\sup_F\left((s+1)L_j(F)-s\,\mathrm{Tr}\,Z^{-1}FF^*\right).
 \tag{4}
```

The column width is unrestricted and finite. The value is finite by $`p\lt2`$, since the Gram determines all terms and the quadratic term is coercive. The trace identity used below is

```math
 (s+1)\mathrm{Tr}\,R^b
 =\inf_{V\succ0}\left(s\,\mathrm{Tr}\,V^{-1}R+\mathrm{Tr}\, V^s\right)
 \qquad (R\succeq0).
 \tag{5}
```

In a basis diagonalizing $V$, scalar minimization bounds the right side below by $s+1$ times the sum of the $b$-powers of the diagonal entries of $R$. Concavity bounds that sum below by $`\mathrm{Tr}\,R^b`$. Use $`V=R^{1/(s+1)}`$ on the support and let the other eigenvalues decrease to zero for equality.

On a single pair of axes, the two rows of a column are vectors. For fixed lengths the minimum of the cost in (4) is obtained with collinear rows and suitable phases by Cauchy–Schwarz. The optimal relative phase is common to every column because the off-diagonal coefficient comes from the same $Z^{-1}$. Thus their combined scalar matrix differs from its nonnegative table by a row unitary and column phases. Equations (3) and (5) give $`\sum_j h_j(W)\le\mathrm{Tr}\,W`$ on a pair, and also on a singleton by a zero row. We next extend this bound to a direct sum of pairs.

## Columns that can be omitted

Suppose $t_j$ can be below one. If both effective weights are nonpositive the value is zero. If there are two allowed cells with signs $`(u,-v)`$, $`u,v\gt0`$, exchange rows if necessary and write

```math
 Z=\begin{pmatrix}X&K\\K^*&Y\end{pmatrix}.
```

Then Ma's equation (8) gives

```math
 h_j(W)=\sup_{D\succ0}
 \left\{u^{s+1}\mathrm{Tr}\big[X-K(Y+D)^{-1}K^*\big]^s
       -v^{s+1}\mathrm{Tr}\,D^s\right\}.
 \tag{6}
```

Indeed apply (5) to the negative term, using $`V=vD`$ before multiplication by $-v$. The two suprema commute. Minimizing the quadratic cost over the second row leaves the inverse of $`X-K(Y+D)^{-1}K^*`$ on the first row by the Schur complement. Optimizing its Gram by (5), or directly in this latter matrix's eigenbasis, gives (6).

The expression in (6) is jointly concave in **both** $W$ and $`U=D^s`$. In fact its first trace is

```math
 \inf_L \mathrm{Tr}\left[
 \begin{pmatrix}I\\L\end{pmatrix}^* W^{1/s}
 \begin{pmatrix}I\\L\end{pmatrix}
 + L^* U^{1/s} L \right]^s.
 \tag{7}
```

Completing the square gives the infimum in matrix order at $`L=-(Y+D)^{-1}K^*`$, which suffices by eigenvalue monotonicity. For fixed $L$ this is [Epstein's trace concavity theorem](https://arxiv.org/pdf/1210.7524v2#page=2) on $`W\oplus U`$ with the map $`x\mapsto (x,Lx,Lx)`$ and exponent $`1/s\in(0,1)`$. A pointwise infimum preserves concavity, and the subtracted trace in (6) is linear in $U$. Taking the supremum over $U$ leaves a concave function of $W$, by mixing two near-optimizers together with the two arguments.

For a free second cell with weight zero, use $`v\downarrow0`$ in (4). The limit is the value at zero by testing each fixed column. For a forced zero second cell use (7) with $U=0$, since the remaining quadratic coefficient is the first diagonal block of $Z^{-1}$. These arguments also establish concavity in the boundary cases.

Every $h_j$ is invariant under block-diagonal unitary conjugation of its argument. The pinching $E$ averages such conjugations by independent signs on the pairs. Therefore

```math
 h_j(W)\le h_j(E(W)) \qquad\text{if } t_j\lt1.
 \tag{8}
```

## Separation and error estimate

If $`W=E(W)`$, then $h_j(W)$ is the sum of its values on the pairs. For nonnegative weights the quadratic cost splits and the $p$-power of a block norm is at most the sum of the $p$-powers of its row lengths by diagonal concavity as in (5). For opposite signs, average $U$ in (6) by those same pair signs on the second row space. The value at the average is at least the original value by joint concavity and invariance with $W$ fixed. This restricts $U$ to direct sums and gives separation. The forced-zero formula splits directly and zero weights follow as above. In all cases the separated values can also be approached by placing the input coordinates on mutually orthogonal summands. It follows from the single-pair bound that for every $`W\succ0`$,

```math
 \sum_j h_j(E(W))\le\mathrm{Tr}\, E(W)=\mathrm{Tr}\, W.
 \tag{9}
```

For each actual column use (4) with $E(W)$ for fraction $t_j$ and with $W$ for fraction $1-t_j$. This is a convex combination of two inequalities about the very same column. Summing (3), (8) and (9) now yields

```math
 (s+1)\|C\|_p^p
 \le \mathrm{Tr}\,W+
 s\,\mathrm{Tr}\,W^{-1/s}(S-H)+
 s\,\mathrm{Tr}\,(E(W))^{-1/s} H .
 \tag{10}
```

Take $`W=S^b+\varepsilon I`$ and let $`\varepsilon\downarrow0`$. As $`0\preceq H\preceq S`$, the kernel of $S$ is killed by both $H$ and $S-H$. The kernel of $`E(S^b)`$ lies in the kernel of $S$ because each pair component of a kernel vector is killed by $`S^{b/2}`$. Thus the limit is finite with the stated support convention. Use $`b/s=1-b`$ and $`s/(s+1)=b`$ to obtain the first bound in (1). For the second, apply

```math
 (E(W))^{-1/s}\preceq E(W^{-1/s})
```

before the limit. This follows from operator convexity of the inverse and the positive integral representation of $`x^{-1/s}`$ by resolvents, since $`0\lt1/s\lt1`$. Equivalently, apply the inverse Schur-complement bound on each pair and integrate. Self-adjointness of $E$ for the trace pairing gives the last upper bound. Its limit is finite under the stated kernel inclusion. Without that inclusion the regularized last term diverges, so we use only the first bound.

## A family beyond the full paired hypothesis

For any fixed $`1\lt p\lt2`$ take

```math
 T=\begin{pmatrix}A&I\\ \varepsilon B&D\end{pmatrix},\qquad
 A=\begin{pmatrix}1&0\\0&2\end{pmatrix},\quad
 D=\begin{pmatrix}2&1\\1&2\end{pmatrix}
```

with $B$ an arbitrary fixed nonzero two-by-two matrix. At $`\varepsilon=0`$ the compression has rank two and $`J_{21}\lt0`$, since $CC^T$ has positive off-diagonal entry and the divided difference of $`x^{b-1}`$ is negative. Both properties persist for small positive $`\varepsilon`$. Equation (2) is automatic. Yet at zero the first diagonal block of $S$ is $`A^2+I`$ and its off-diagonal block is $D$. The first diagonal block fails to commute with $D^2$, a necessary commutation for paired $S$ because both would be diagonal in the first row basis. This failure persists as well. Taking, for example, $B=D$ also makes the two right Grams in the omitted column noncommuting at every positive parameter.

## Scope

The paired choice may depend on $p$. The result does not supply such a choice for every matrix. In particular, positive columns need not have a paired aggregate. Nor does lower-to-upper duality preserve the selective hypothesis automatically. See the [source and proof checks](SELECTIVE-CHECKS.md) for the related interval theorem and a limitation of one attempted extension.
