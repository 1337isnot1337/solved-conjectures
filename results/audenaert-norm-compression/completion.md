# Joint concavity for completion of a corner

[Interpolation lemma](kernels.md) · [Application](interval.md) · [Source and checks](interval-audit.md)

All matrices are finite dimensional and complex. Use unnormalized
traces and Schatten norms. Let $q=2r$ with $`1<r<\infty`$, and
let $`\lambda\ge0`$. Fix a square matrix $C$. For positive
semidefinite $P,Q$ of the same size put
```math
 \mathcal F_C(P,Q)=
 \min_B\left\{
 \left\|\begin{pmatrix}P^{1/q}&C\\ B&Q^{1/q}\end{pmatrix}\right\|_q^q
 +\lambda\|B\|_q^q\right\}.                              \tag{1}
```

**Theorem.** The function (1) is jointly concave in $P,Q$.
In particular for any three compatible blocks $A,C,D$,
```math
 \min_B\left\{
 \left\|\begin{pmatrix}A&C\\ B&D\end{pmatrix}\right\|_q^q+
 \lambda\|B\|_q^q\right\}
 \le
 \min_b\left\{
 \left\|\begin{pmatrix}\|A\|_q&\|C\|_q\\ b&\|D\|_q\end{pmatrix}\right\|_q^q+
 \lambda |b|^q\right\}.                                  \tag{2}
```

The minimum in (1) exists and depends continuously on $P,Q$. The
objective dominates $`\|B\|_q^q`$ by compression, while the value
at $B=0$ bounds the minimum locally uniformly. It suffices to prove
concavity at positive definite $P,Q$.

## 1. Two-sided differentiation

For any square $E$ choose left and right singular bases, with
singular values $s_i$ and $a_i=s_i^2$. Put
$`\rho=(EE^*)^r`$, $`\sigma=(E^*E)^r`$. For Hermitian $L,R$
in the left and right spaces respectively write
```math
 \phi(t)=\|e^{tL}E e^{tR}\|_q^q .
```
The first derivative at zero is
$`2r\,\mathrm{Tr}(\rho L+\sigma R)`$. In the respective singular
bases the second derivative satisfies
```math
 \frac{\phi''(0)}{4r}
 =\sum_{i,j}\left[
 k(a_i,a_j)(|L_{ij}|^2+|R_{ij}|^2)
 +2j_0(a_i,a_j)\,\mathrm{Re}(\overline{L_{ij}}R_{ij})\right],
                                                               \tag{3}
```
where
```math
 k(a,b)=\frac{a+b}{2}\,\frac{a^r-b^r}{a-b},\qquad
 j_0(a,b)=\sqrt{ab}\,\frac{a^r-b^r}{a-b}.
```
Use continuous values at repeated or zero arguments.
Indeed the first derivative has the same form at each $t$, using
the two Grams at $t$. The derivative of the left Gram at zero has
entries $`(a_i+a_j)L_{ij}+2s_i s_j R_{ij}`$, and the right one
interchanges $L,R$. Differentiating their $r$-th powers multiplies
these entries by the displayed divided difference, proving (3).
The first differential of a matrix function for a continuously
differentiable real function uses this formula also at multiplicities.
For instance one may subtract a polynomial matching the function
and derivative at each eigenvalue. The remaining matrix function
has zero differential there by the eigenvalue perturbation bound.
Extend the power by zero on the negative axis if needed.

For a positive matrix $M$ with eigenvalues $m_i$, denote by
$`\mathcal K_M(X)`$ the sum
$`\sum_{i,j} k(m_i^{1/r},m_j^{1/r})|X_{ij}|^2`$ in its eigenbasis.

## 2. Stationarity removes two mixed moments

Let $`A=P^{1/q},\,D=Q^{1/q}`$ and choose a minimizer $B$ in (1).
Take the enlarged matrix
```math
 S=\begin{pmatrix} A&C\\ B&D\end{pmatrix},\qquad
 E=S\oplus\lambda^{1/q} B .
```
Embed arbitrary matrices $X,Y$ by
```math
 \mathcal L(X)=\mathrm{diag}(0,X,X),\qquad
 \mathcal R(Y)=\mathrm{diag}(Y,0,Y).
```
These act on the left and right spaces respectively and preserve
products and adjoints. Define the two marginal matrices
```math
 M=(SS^*)^r_{22}+\lambda(BB^*)^r,\qquad
 N=(S^*S)^r_{11}+\lambda(B^*B)^r ,
```
where the subscripts take blocks **after** the powers. They are
positive definite since the bottom row and first column contain
invertible $D,A$ respectively. For example $M$ represents the
functional $`X\mapsto\mathrm{Tr}\,\rho\mathcal L(X)`$ under
the trace pairing.

In the singular bases of $E$, for $`L=\mathcal L(X)`$ and
$`R=\mathcal R(Y)`$ we have
```math
 \sum_{i,j}s_i^{q-1}s_j\overline{L_{ij}}R_{ij}=0,\qquad
 \sum_{i,j}s_i s_j^{q-1}\overline{L_{ij}}R_{ij}=0.           \tag{4}
```
In fact $`L^* E R`$ is an admissible variation of the completed
corner, with increment $`X^* B Y`$ in that corner and its scaled
copy in the direct summand. Stationarity pairs it to zero with
$`(EE^*)^{r-1}E`$ in the complex Hilbert–Schmidt product since
the imaginary multiple is admissible too. This gives the first
identity. Apply it to $`X^*,Y^*`$ and conjugate to get the second.
The separate validity for arbitrary complex $X,Y$ will matter.

## 3. Comparing with the marginals

We claim that for Hermitian $X,Y$, with $L,R$ as in (4),
```math
 \frac{\phi''(0)}{4r}\le\mathcal K_M(X)+\mathcal K_N(Y).       \tag{5}
```

Decompose $X$ into its scalar multiples of matrix units in an
eigenbasis of $M$. Give the component at position $`(\alpha,\beta)`$
the node $`u=(m_\alpha/m_\beta)^{1/r}`$. Make the corresponding
decomposition for $Y$ with $N$. Write $L_h,R_l$ for the embedded
components expressed in the singular bases of $E$. Thus
$`L=\sum_h L_h`$, $`R=\sum_l R_l`$. The components on either
single side are orthogonal for **both** entry weights $a_i^r,a_j^r$.
For example
```math
\begin{aligned}
 \sum_{i,j}a_i^r\overline{(L_h)_{ij}}(L_g)_{ij}
 &=\mathrm{Tr}\, M X_g X_h^*,
 \\ \sum_{i,j}a_j^r\overline{(L_h)_{ij}}(L_g)_{ij}
 &=\mathrm{Tr}\, M X_h^* X_g.
\end{aligned}
```
For distinct positions these vanish. For one position they give
$`m_\alpha |X_{\alpha\beta}|^2`$ and
$`m_\beta |X_{\alpha\beta}|^2`$, respectively.

Expand the right side of (3) over all pairs of components. For
each $i,j$ with $a_i,a_j>0$, set $x=a_i/a_j$ and divide the
coefficients by $a_j^r$. The two coefficients are now
```math
 k(x,1)=F_r(x)+(x^r-1)/2,\qquad j_0(x,1)=\sqrt x\, F_r(x)
```
with $F_r$ as in the [interpolation lemma](kernels.md).
Make the following replacements for each pair of components with
nodes $u,v$.

- On either single side, replace $k(x,1)$ by its affine interpolation
  at $u,v$ in the variable $x^r$.
- Across the two sides, replace $j_0(x,1)$ by
  $`\sqrt{x}\,I_{r-1}F_r(u,v;x)`$.

These replacements can only increase the quadratic form at this
$i,j$. Indeed the change after division is the block kernel with
$K_r$ on the two diagonal blocks and $`\sqrt{x}K_{r-1}`$ on the
two off-diagonal blocks, since $`F_r(x)=x^{r-1}+F_{r-1}(x)`$.
This kernel is positive semidefinite by (1) of the [first lemma](kernels.md) for
$r\ge2$ and by both signs in the [mixed lemma](mixed.md) for
$`1<r<2`$. Indeed sums and differences diagonalize the two-by-two
block index on the union of the node lists. Alternatively, the [Stieltjes formula](stieltjes.md) gives the
same kernel inequality for the entire range in one argument. The
statement extends to zero $a_i$ or $a_j$ by continuity **after**
multiplying back by $a_j^r$. The single-side replacements are
linear combinations of $a_i^r,a_j^r$ and the mixed replacements
are linear combinations of $`s_i^{q-1}s_j,s_i s_j^{q-1}`$.

Sum these increased expressions over $i,j$. The mixed terms vanish
by (4) separately for each component pair. On a single side only
equal positions survive by the two orthogonality relations.
For a surviving left position, interpolation agrees at the node,
so the contribution is exactly
$`m_\beta k(u,1)|X_{\alpha\beta}|^2`$. Summing and using the
right positions as well proves (5).

## 4. From exponential variations to affine paths

Take affine paths $P(t),Q(t)$ through $P,Q$ in the positive
definite cone. Define Hermitian paths vanishing at zero by
```math
 R(t)=\tfrac12\log\big(A^{-1}P(t)^{1/r} A^{-1}\big),\qquad
 L(t)=\tfrac12\log\big(D^{-1}Q(t)^{1/r} D^{-1}\big).
```
For a trial completion use
```math
 E(t)=e^{\mathcal L(L(t))} E e^{\mathcal R(R(t))}.
```
Its top left block $`A e^{R(t)}`$ has left Gram $`P(t)^{1/r}`$.
Its bottom right block $`e^{L(t)}D`$ has right Gram $`Q(t)^{1/r}`$.
Unitary changes in the first block column and second block row
therefore give the prescribed positive powers, leaving $C$ fixed
and preserving the corner penalty. Hence
$`\mathcal F_C(P(t),Q(t))\le\|E(t)\|_q^q`$ with equality at zero.

By (5), the second derivative at zero of this smooth upper bound
is at most the second derivative there of
```math
 \|e^{L(t)} M^{1/q}\|_q^q+\|N^{1/q} e^{R(t)}\|_q^q .          \tag{6}
```
Indeed (5) compares the terms with velocities $`L'(0),R'(0)`$.
On both sides the acceleration contributes exactly
$`2r\,\mathrm{Tr}(M L''(0)+N R''(0))`$ by the first derivative.
Both terms in (6) are concave by
[Epstein's trace concavity theorem](https://arxiv.org/pdf/1210.7524v2#page=2).
For example, the first is
```math
 \mathrm{Tr}\big(M^{1/q}D^{-1} Q(t)^{1/r} D^{-1}M^{1/q}\big)^r
```
and the second uses $N,A,P(t)$ in place of $M,D,Q(t)$.

Thus on every line the continuous minimum has a twice differentiable
upper support at each interior point with nonpositive second
derivative there. This implies concavity. If a chord were above
the function somewhere, lower the chord on its interior by
$`\epsilon t(1-t)`$ on the unit interval, keeping it above at
that point. The difference of the function and this strictly
convex quadratic has a negative interior minimum. The upper
support there minus the quadratic has a local minimum with
strictly negative second derivative, impossible.

## 5. Pinching gives scalar completion

For square blocks in (2), use polar decompositions to take
$`P=(AA^*)^r`$ and $`Q=(D^*D)^r`$ in (1). Use the singular
bases of $C$ so that $`C=\mathrm{diag}(c_i)`$ is nonnegative.
Average simultaneous conjugations of $P,Q$ by diagonal signs.
These preserve the value of (1), so joint concavity bounds it
above by the value at the two diagonal parts. Taking diagonal
trial completions now gives the sum of scalar minima with
arguments $`P_{ii},Q_{ii},c_i^q`$.

The scalar minimum as a function of $`x,y,z`$ (blocks
$`x^{1/q},z^{1/q},y^{1/q}`$) is the perspective
$`z\mathcal F_1(x/z,y/z)`$ for $z>0$. Thus it is jointly concave
and homogeneous of degree one, with continuous extension to $z=0$.
The sum is at most its value at the summed arguments, proving (2).
For rectangular blocks pad to a common square size. Compressing
any padded completion back to the original block spaces can only
decrease both terms of the objective.
