# A signed compression inequality for the entropy Hessian

[Application to Audenaert's conjecture](endpoint.md) · [Source and checks](audit.md)

Let $\Gamma$ be a real two-by-$`N`$ matrix with
$`\Gamma\Gamma^t=I_2`$, and write $`(a_j,b_j)^t`$ for its columns.
Use $`\Gamma`$ also for $`\Gamma\otimes I_d`$ in a block product.
Suppose
```math
 M=\begin{pmatrix}A&B\\B&D\end{pmatrix}\succ0,\qquad B\succeq0,
 \qquad T=M\Gamma,\qquad T_{ij}\succ0.
```
All the blocks have size $d$. In particular the two off-diagonal
blocks of $M$ coincide and are Hermitian. The blocks $A,B,D$
need not commute.

## 1. Resolvent comparison

For any positive definite $P$ and $`0\le t\le1`$, define the
positive definite self-adjoint operator on the Hilbert–Schmidt space
```math
 \mathcal S_P(X)=(1-t)PX+tXP.
```
For every complex $`2d`$-by-$`2d`$ matrix $X$,
```math
 \langle X,\mathcal S_M^{-1}X\rangle
 \ge \sum_{i,j}\Gamma_{ij}
 \langle (X\Gamma)_{ij},\mathcal S_{T_{ij}}^{-1}(X\Gamma)_{ij}\rangle .
 \tag{1}
```
A signed coefficient on the right cannot simply be discarded.

**Proof.** First suppose all entries of $\Gamma$ are nonzero.
No column can have two negative entries since $`a_jA+b_jB\succ0`$.
Thus $`m=\#\{j:a_jb_j\lt0\}`$ counts the negative entries.
There are products of both signs since $`\sum a_jb_j=0`$.

Write $`\mathcal H`$ for the complex $d$-by-$`d`$ matrices of dimension
$`k=d^2`$. On arrays in $`\mathcal H^{2\times N}`$, let $G$ act in
cell $ij$ by $`\mathcal S_{T_{ij}}/\Gamma_{ij}`$. Let $`JX=X\Gamma`$,
an isometry with adjoint $`J^*Y=Y\Gamma^t`$. Then $G$ is invertible
and has $mk$ negative eigenvalues. By taking the Schur complement
in the two orders in
```math
 \begin{pmatrix}G&J\\J^*&\mathcal S_M^{-1}\end{pmatrix},
```
inequality (1) is equivalent to the assertion that
$`G-J\mathcal S_M J^*`$ has at most $mk$ negative eigenvalues.
Indeed a block elimination by congruence preserves inertia, so
the difference between this count and $mk$ is the negative count
of $`\mathcal S_M^{-1}-J^*G^{-1}J`$.

Set $`Z=J^*Y`$ and first impose $`Z_{12}=Z_{21}`$, costing at
most $k$ dimensions. Define the positive operator on
$`\mathcal H\oplus\mathcal H`$
```math
 \mathcal P=
 \begin{pmatrix}\mathcal S_A&\mathcal S_B
                 \\ \mathcal S_B&\mathcal S_D\end{pmatrix}.
```
Its left-multiplication part acts by $M$ on a block column.
Its right-multiplication part acts by $M$ on a block row.
The equality of the off-diagonal blocks of $Z$ now gives
```math
 \langle Z,\mathcal S_M Z\rangle
 =\sum_{\ell=1}^2\langle Z_{\bullet\ell},\mathcal P Z_{\bullet\ell}\rangle
 \le\sum_j\langle Y_{\bullet j},\mathcal P Y_{\bullet j}\rangle .
```
For the equality, switch the two block indices in the
right-multiplication part, leaving each internal matrix as it is.
The inequality is Bessel's inequality applied after
$`\mathcal P^{1/2}`$, using the two orthonormal rows of $\Gamma$.

Put $`z_j=Y_{1j}/a_j-Y_{2j}/b_j`$. Subtracting the last bound
from the quadratic form of $G$ gives
```math
 \langle Y,(G-J\mathcal S_MJ^*)Y\rangle
 \ge\sum_j a_jb_j\langle z_j,\mathcal S_B z_j\rangle,
 \qquad \sum_j a_jb_jz_j=Z_{12}-Z_{21}=0 .
```
Impose the further condition that the $z_j$ at the negative products
all equal one another, costing at most $`(m-1)k`$ dimensions. Their
common value is then the weighted mean of the $z_j$ at the positive
products, with weights $`a_jb_j`$. Since $`\mathcal S_B\succeq0`$,
the signed sum is nonnegative by the variance identity. This gives
a nonnegative subspace of codimension at most $mk$, as required.

Zero entries of $\Gamma$ follow by an arbitrarily small rotation of
its two rows. There are no zero columns since all $T_{ij}$ are
positive definite, so the rotation can avoid all zero entries.
The strict block conditions persist, and (1) passes to the limit.

## 2. Entropy convexity

Use $`f(P)=\mathrm{Tr}\,P\log P`$ for positive semidefinite $P$,
with $`0\log0=0`$. Define
```math
 \Phi(M)=f(M)-\sum_{i,j}\Gamma_{ij} f((M\Gamma)_{ij}).
```
Then $\Phi$ is convex on the indicated cone for a fixed frame.
In fact for a Hermitian direction $X$ with Hermitian blocks
and $`X_{12}=X_{21}`$, the second differential at $M$ is the
integral over $`0\le t\le1`$ of the gap in (1). To see this,
differentiate the trace to obtain
$`Df(P)[Y]=\mathrm{Tr}\,(I+\log P)Y`$. The derivative of the
logarithm in an eigenbasis multiplies the $ij$ entry by
```math
 \frac{\log u_i-\log u_j}{u_i-u_j}
 =\int_0^1\frac{dt}{(1-t)u_i+tu_j},
```
with the continuous value on the diagonal. The divided difference
also follows directly by differentiating the resolvent integral
for $\log P$. This proves convexity.

## 3. Strictness after tracing out the internal coordinates

We now allow $`M\succeq0`$ and $`T_{ij}\succeq0`$, still requiring
$`B\succeq0`$. Write $`K_{i\ell}=\mathrm{Tr}\,M_{i\ell}`$ and
$`C=K\Gamma`$, so $`C_{ij}=\mathrm{Tr}\,T_{ij}`$. Suppose $K$
is positive definite with strictly positive off-diagonal entry,
and no column of $C$ vanishes. Then
```math
 \Phi(M)\ge \Phi(K),
 \quad\text{with equality exactly when }M=K\otimes P
 \text{ for some }P\succeq0,\quad\mathrm{Tr}\,P=1.         \tag{2}
```
Here the right side uses internal size one.

Set $`M_0=K\otimes I_d/d`$, $`X=M-M_0`$. The segment
$`M_0+uX`$, $`0\le u\le1`$, is in the closure of the cone from
Section 2. Indeed take $`v=K(1,1)^t`$. Both $v$ and
$`\Gamma^t v=C^t(1,1)^t`$ are strictly positive. One may add
$`\epsilon (K+vv^t)\otimes I_d`$ to the whole segment and let
$\epsilon$ decrease to zero. Convexity passes to the segment
by continuity.

Since $`\sum\Gamma_{ij} C_{ij}=\mathrm{Tr}\,K`$, the terms from
scaling by $`1/d`$ cancel, giving $`\Phi(M_0)=\Phi(K)`$.
The derivative there along the segment is zero, since each block
of $X$ has zero trace. If $`C_{ij}=0`$, the block $T_{ij}$ is
zero and stays zero on the segment, so that term is omitted in
differentiation. This proves the inequality.

If equality holds, the segment has constant value, and its second
derivative at zero vanishes. For this direction (1) at $M_0$
continues to hold with zero cells omitted by the same approximation,
since $`(X\Gamma)_{ij}=0`$ there. The gap is nonnegative and
continuous in $t$, so vanishes identically. Its cell terms are
constant in $t$ since every nonzero cell of $`M_0\Gamma`$ is a
positive scalar matrix. Therefore $`\langle X,\mathcal S_{M_0}^{-1}X\rangle`$
is constant. In an eigenbasis of $M_0$ it is a sum of squared
absolute entries divided by positive affine functions of $t$.
Each summand with nonzero numerator and distinct eigenvalues is
strictly convex. Thus $X$ commutes with $`K\otimes I_d`$.

The two eigenvalues of $K$ are distinct. Consequently
$`X=K\otimes U+I_2\otimes V`$ for some matrices $U,V$.
A zero cell of $C$ immediately forces $`V=0`$, since in such a cell
$`\Gamma_{ij}\ne0`$ by the nonzero off-diagonal of $K$ and the
nonzero column of $C$.

Otherwise use (1) at $`t=0`$. After dividing by $d$, the gap is
a sum over columns of quadratic forms on $`(X\Gamma)_{\bullet j}`$
with scalar coefficient matrix
```math
 K^{-1}-\mathrm{diag}\left(a_j/C_{1j},b_j/C_{2j}\right).
```
Each matrix has negative off-diagonal and kills the strictly
positive column $`C_{\bullet j}`$. Thus it is positive semidefinite
of rank one. Equality requires each internal entry of the column
to be in this kernel. Some $`\Gamma_{\bullet j}`$ is not parallel
to $`C_{\bullet j}=K\Gamma_{\bullet j}`$. Otherwise every $C$
column would be a strictly positive eigenvector of $K$, all on a
single line, contradicting rank two. Using this column gives $`V=0`$.

It follows that $M$ has the tensor form in (2), with positivity
and normalization forced by $M$ and its block traces. Conversely,
for $`M=K\otimes P`$ the terms involving $`f(P)`$ cancel in the
same way as those involving $`\log d`$.
