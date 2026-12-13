# Penalized completion at every exponent and the signed cases

[Opposite signed columns](opposite.md) · [Joint concavity argument](completion.md) · [Mixed kernels](mixed.md) · [Uniform interval](interval.md) · [Audit](interval-audit.md)

Let $`1<p<2`$, $`q=p/(p-1)`$. For a complex matrix $T$ with two
block rows and any finite number of compatible block columns let
$`C=C_p(T)`$ be the table of Schatten norms. Let $J$ be the gradient
of $`\|C\|_p^p/p`$, i.e. replace every singular value of $C$ by its
$`(p-1)`$-st power, keeping the singular vectors.

**Signed comparison.** Suppose that after permuting rows and columns
$J$ has the following form, where all displayed parameters are
nonnegative.
```math
 J=\begin{pmatrix}
 a_1 & \cdots & a_n & c
 \\ -b_1 & \cdots & -b_n & d
 \end{pmatrix}.                                            \tag{1}
```
Then $`\|C\|_p\le\|T\|_p`$. This includes every two-by-two table
whose gradient contains a negative entry.

**Two-column equivalence.** For a fixed conjugate pair $p,q$, the
lower comparison for all two-by-two block matrices at $p$ is equivalent
to the upper comparison for all two-by-two block matrices at $q$.

These conclusions apply in particular for $`3/2<p<2`$. The
equivalence does not prove either unrestricted inequality in that
range.

## Completion with several free corners

For $`q>2`$, fixed blocks $`A_i,C_0,D`$ and $`\lambda_i\ge0`$, put
```math
 \Phi(A_1,\ldots,A_n,C_0,D)=
 \min_{B_1,\ldots,B_n}
 \left\{\left\|\begin{pmatrix}
 A_1&\cdots&A_n&C_0\\ B_1&\cdots&B_n&D
 \end{pmatrix}\right\|_q^q+
 \sum_i\lambda_i\|B_i\|_q^q\right\}.
```
For square blocks of one size, this is jointly concave in
$`P_i,Q`$ when $`A_i=P_i^{1/q},\ D=Q^{1/q}`$ with $C_0$ fixed.
Consequently, for arbitrary compatible rectangular blocks,
```math
 \Phi(A_1,\ldots,A_n,C_0,D)
 \le\Phi(\|A_1\|_q,\ldots,\|A_n\|_q,\|C_0\|_q,\|D\|_q).
 \tag{2}
```
Both statements hold also at $`q=2`$ by direct summation.

Here are the details extending the [single-corner proof](completion.md).
For $`r=q/2>1`$ the kernel needed in its Section 3 is positive
semidefinite by the two signs in [the mixed lemma](mixed.md) if
$`1<r<2`$, and by [the first lemma](kernels.md) if $`r\ge2`$.
The argument uses only the positivity of the block kernel, obtained
by taking sums and differences.

For several corners take a minimizing matrix $S$ in the displayed
definition and adjoin the direct sum of $`\lambda_i^{1/q}B_i`$ to form
$E$. Use the left embedding of $X$ acting on the bottom row of $S$
and on every added summand, zero on the top row. On the right use
a tuple $`(Y_i)`$ acting on columns $`1,\ldots,n`$, zero on the last
column, and by $Y_i$ on the corresponding added summand. These
embeddings still preserve products and adjoints. The marginals are
```math
 M=[(SS^*)^r]_{22}+\sum_i\lambda_i(B_iB_i^*)^r,\qquad
 N_i=[(S^*S)^r]_{ii}+\lambda_i(B_i^*B_i)^r .
```
For positive definite inputs they are positive definite by the
blocks $D$ and $A_i$. The mixed variation has increments
$`X^* B_i Y_i`$ and their scaled copies. Stationarity gives both
vanishing mixed moments for each $i$. Right components in different
summands of the tuple have both products with each other's adjoints
zero, so the two weighted orthogonality identities continue to
hold. Thus the bound in Section 3 has right side
$`\mathcal K_M(X)+\sum_i\mathcal K_{N_i}(Y_i)`$.

Use the path of Section 4 separately in each of the first $n$
columns with $`A_i,P_i,N_i`$. The changes of right unitary are
independent, and the left path and unitary are common to the bottom
row. The comparison in that section now uses the sum of all the
right marginal terms. Each is concave by the same trace theorem.
The continuity and upper-support argument gives joint concavity.
Finally average simultaneous diagonal signs in singular bases of
$C_0$ as in Section 5, use the scalar perspective in all the
variables, and compress padded blocks. This gives (2).

## Applying the completion

We have $`\|J\|_q^q=\langle J,C\rangle=\|C\|_p^p`$ and the gradient
of $`\|J\|_q^q/q`$ at $J$ equals $C$. Here the pairing is the real
trace pairing. If $`b_i>0`$ choose $`\lambda_i=C_{2i}/b_i^{q-1}`$.
For $`b_i=0`$ prescribe $`B_i=0`$ instead. Inequality (2) permits
this prescription by taking the corresponding penalties to infinity.
Indeed comparison with the all-zero completion bounds the minimizing
blocks and forces the prescribed ones to zero. Compactness gives
the constrained minimum in the limit.

On the scalar side with fixed entries as in (1), the minimizing
entries are $`-b_i`$ by convexity and stationarity in every free
cell. On the matrix side, in each fixed cell choose the corresponding
entry of $J$ times a unit Schatten $q$ norming functional for the
block of $T$, using any unit functional for a zero block. Write $S$
for the resulting minimizing completion, with completed blocks $B_i$,
and put $`Z=\sum_i b_i C_{2i}`$. By (2),
```math
 \|S\|_q^q+\sum_{i:b_i>0}\lambda_i\|B_i\|_q^q
 \le\|C\|_p^p+Z .
```
Pair $S$ with $T$, adjoining $`-\lambda_i^{1/q}B_i`$ and
$`\lambda_i^{-1/q}T_{2i}`$, respectively, in direct sum for each
positive penalty. A free cell with zero penalty has $`T_{2i}=0`$
and needs no extra summand. Thus every completed cell cancels and
Hölder gives
```math
 \|C\|_p^p+Z
 \le(\|C\|_p^p+Z)^{1/q}(\|T\|_p^p+Z)^{1/p}.
```
This proves the signed comparison.

## Duality for two columns

For a two-by-two table of rank one, $J$ is a positive multiple of
$C$, and the zero table is immediate. For full rank, each nonzero
column of $C$ has positive inner product with its column of $J$,
since $`J=(CC^t)^{p/2-1}C`$. Also $`JJ^t=(CC^t)^{p-1}`$ has
nonnegative off-diagonal entry by increasing scalar interpolation
on two eigenvalues. A negative entry of $J$ therefore forces a
strictly positive other column, giving (1).

If the upper comparison holds at $q$, the remaining case
$`J\ge0`$ entrywise follows by the norming functionals and Hölder
as in the [interval proof](interval.md). Conversely if the lower
comparison holds at $p$, for every pair of conformally partitioned
matrices $S,T$,
```math
 |\mathrm{Tr}\,S^*T|
 \le\langle C_q(S),C_p(T)\rangle
 \le\|C_q(S)\|_q\|T\|_p.
```
Taking the supremum at $`\|T\|_p=1`$ proves the upper comparison.
