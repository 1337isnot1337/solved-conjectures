# A comparison with opposite signed columns

[Uniform interval](interval.md) · [Earlier signed comparison](signed.md) · [Kernel](stieltjes.md) · [Audit](interval-audit.md)

Use $`1<p<2`$, $`q=p/(p-1)=2r`$. Let $T$ have two block rows
and any finite number of block columns. Write $`C=C_p(T)`$ for
the table of Schatten norms and $J$ for the gradient of
$`\|C\|_p^p/p`$, taking singular values to their powers $`p-1`$.

**Theorem.** If at most one column of $J$ has both entries
strictly positive, then $`\|T\|_p\ge\|C\|_p`$.

The extra case over the [one-sided completion](signed.md) is
that one column has a nonpositive entry in the first row and
another has a nonpositive entry in the second row. We will prove
the following comparison with three block columns and then
reduce to this size.

## 1. Completion with a maximization

Fix $`C_0`$ and three real numbers $`\lambda,\eta\ge0`$,
$`\mu>1`$. For square blocks of the same size put
```math
\begin{aligned}
 A&=P^{1/q},\quad D=Q^{1/q},\qquad
 S=\begin{pmatrix}A&C_0&U&\epsilon I\\ B&D&V&0\end{pmatrix},
 \\ F_\epsilon(P,Q)
 &=\max_V\min_{B,U}
 \left(\|S\|_q^q+\lambda\|B\|_q^q+\eta\|U\|_q^q-\mu\|V\|_q^q\right).

\end{aligned} \tag{1}
```
Either or both of $B,U$ can instead be prescribed zero. The
domain is $`P,Q\succeq0`$, and $`\epsilon\ge0`$.

**Claim.** The function (1) is jointly concave in $P,Q$.

The minimum exists since the norm of $S$ dominates the norm of
each block. Testing $`B=U=0`$ bounds the minimized objective
above by $`(\|V\|_q+O(1))^q-\mu\|V\|_q^q`$ locally uniformly
in the data. Thus both optimizations can be restricted locally
to compact sets and the value is continuous, including at
$`\epsilon=0`$. We work with $`P,Q\succ0`$ and $`\epsilon>0`$.

## 2. The optimizer in the third column

Put $`W=(VV^*)^r`$. A right unitary on the third column
preserves the minimum, so take $`V=W^{1/q}`$. For fixed $V$
the minimizer is unique by strict convexity. It depends
continuously differentiably on $A,D,V$ locally, and the minimum
is twice continuously differentiable. Indeed, the objective
is twice continuously differentiable by the trace differential
formula (apply it to the Hermitian dilation and $`|t|^q`$).
The Hessian in the free entries is positive definite. For any
increment $Z$ of $S$, the quadratic term from differentiating
$`SS^*`$ twice contributes
$`2r\,\mathrm{Tr}(SS^*)^{r-1}ZZ^*`$ to the second derivative.
The rest is nonnegative by convexity of the trace power, and
$S$ has full row rank even with the third column removed.
Now apply the implicit function theorem and the first derivative
formula at a stationary point.

For fixed $P,Q$ the minimum is concave in $W$. To see this,
write
```math
 E=S\oplus\lambda^{1/q} B\oplus\eta^{1/q} U,
```
padding with zero rows to make it square. Near $`W\succ0`$
vary $W$ on an affine path $W(t)$ and put
```math
 H(t)=\tfrac12\log(V^{-1}W(t)^{1/r}V^{-1}).
```
Multiply the third column and the copy of $U$ on the right
by $`e^{H(t)}`$. The prescribed left Gram of $V$ is attained
and the resulting completion gives an upper support with equality
at zero. Its trace power is concave by
[Epstein's theorem](https://arxiv.org/pdf/1210.7524v2#page=2),
since the left Gram has the form $`K+L W(t)^{1/r}L^*`$
with $`K\succeq0`$ fixed (use a direct sum with a constant
identity). The subtracted term is affine. Continuity extends
concavity to the closed cone. This argument also works for
$`\epsilon=0`$, using upper supports on lines as in
[Section 4 of the corner proof](completion.md).

For $`\epsilon>0`$ the Hessian in $W$ is **negative definite**
at every positive definite $W$. Here are details of strictness.
Use the right-only interpolation comparison of
[Section 3 of the corner proof](completion.md), with marginal
```math
 N_3=[(S^*S)^r]_{33}+\eta(U^*U)^r\succ0.
```
The second derivative of the trial trace power is bounded above
by that of $`\|N_3^{1/q} e^{H(t)}\|_q^q`$, which is nonpositive
by Epstein's theorem. The comparison has a strict gap on every
nonzero direction. Indeed, let $R$ act by $`H'(0)`$ on the third
column and the copy of $U$, zero elsewhere. The projection of
the kernel of $S$ onto the third column space is surjective since
the other columns span the target. Moreover the third column is
injective by invertibility of $V$. Thus if $`H'(0)\ne0`$, $R$
couples some right null vector of $E$ to the positive right
singular space. This derivative is nonzero for a nonzero velocity
of $W$, by the smooth inverse change of variables.

In the notation of the [Stieltjes formula](stieltjes.md), for
a zero left index and a positive right index in this right
singular basis, the gap kernel after division by the positive
singular value to the power $q$ is $K_0(u,w)$. Here indices mean
the two positions of an entry of $R$. This kernel is positive
definite on distinct nodes. In fact the lower diagonal part
of (2) there gives a strictly positive density on $s>0$ times
$`u/(u+s)`$ and $`w/(w+s)`$ in product, on passing to zero.
The functions are linearly independent for distinct positive
nodes by their poles. Grouping equal nodes, at least one group
is nonzero because the total entry is nonzero. Thus this part
of the gap alone is strict.

Every maximum has $`W\succ0`$. Otherwise choose unit vectors
$x,y$ in the left and right kernels of $V$ and vary $V$ to
$`V\pm txy^*`$. At the original minimum let
$`Z=(SS^*)^{r-1}\succ0`$. Replace the first norm power in (1)
by the tangent lower bound
```math
 r\,\mathrm{Tr}\,Z S'S'^*-(r-1)\mathrm{Tr}\, Z^{r/(r-1)}
```
at the original $S$, for variable $S'$. Before subtracting the
$V$ penalty this gives a strongly convex function of $B,U,V$
by positive definiteness of $Z$. Its minimum in $B,U$ is still
strongly convex in $V$ by applying the chord inequality at the
two minimizers. The bound is exact at the original minimum,
since the first derivatives there agree. Thus for at least one
sign the minimized positive part increases by at least $`c t^2`$
for some $c>0$, while the penalty increases by $`\mu|t|^q`$.
This contradicts maximality. Consequently the maximizing $W$
is unique, depends continuously differentiably on the data by
the implicit function theorem, and the optimized value is twice
continuously differentiable.

## 3. Marginals at the maximum

At the optimum take $`V=W^{1/q}`$ with eigenvalues $d_a>0$.
Write $`G=(SS^*)^{r-1}S`$. Stationarity gives
```math
 G_{21}=-\lambda(BB^*)^{r-1}B,\qquad
 G_{13}=-\eta(UU^*)^{r-1}U,\qquad
 G_{23}=\mu(VV^*)^{r-1}V                                    \tag{2}
```
with the first or second identity omitted at a prescribed zero.
The last follows by varying the entire complex matrix $V$ in
the minimized objective. Define
```math
\begin{aligned}
 M_0&=D G_{22}^*,\qquad N_1=[(S^*S)^r]_{11}+\lambda(B^*B)^r,
 \\ M&=[(SS^*)^r]_{22}+\lambda(BB^*)^r=M_0+\mu V^q,\qquad
 N_3=\mu V^q .
\end{aligned}
```
The last two identities follow from $`SG^*,G^*S`$ by (2). Thus
$M_0$ is Hermitian, and $`N_1\succ0`$ by invertibility of $A$.

In fact $`M_0\succ0`$. Allow arbitrary complex $D$ in (1).
For each fixed $V$ the positive part is strictly convex in
$D,B,U$, so minimizing over $B,U$ preserves strict convexity
in $D$. Maximization preserves it here by taking a maximizer
at an interior point of any chord. The value is left unitarily
invariant in $D$ by rotating the bottom block row, and near
invertible $D$ it is differentiable by polar decomposition and
Section 2. Its derivative at the positive $D$ in direction
$`-xx^*D`$, for a unit vector $x$, is $`-q x^*M_0 x`$ by
stationarity. Strict convexity toward the reflection
$`(I-2xx^*)D`$ forces that derivative to be negative.

For a left variation $X$ use $`\mathcal L(X)`$ acting on the
bottom row of $S$ and the copy of $B$. Use $`\mathcal R(Y,H)`$
on the right, acting by $Y$ on the first column and the copy
of $B$, by $H$ on the third column and the copy of $U$.
All remaining actions are zero. The associated marginals of
$E$ are $M$ on the left and $`N_1,N_3`$ on the right.

## 4. Subtracting an interpolation gap

For Hermitian $X,Y,H$ set $`L=\mathcal L(X)`$,
$`R=\mathcal R(Y,H)`$. With the notation for the second
derivative in [Section 1 of the corner proof](completion.md)
we claim
```math
 \frac1{4r}\left.\frac{d^2}{dt^2}\right|_{t=0}
 \left(\|e^{tL}E e^{tR}\|_q^q-\mu\|e^{tX}V e^{tH}\|_q^q\right)
 \le \mathcal K_{M_0}(X)+\mathcal K_{N_1}(Y).               \tag{3}
```

Take the singular bases of $E$ with singular values $s_i$,
and use the eigenbasis of $V$ on its two sides. Decompose
$X,Y,H$ into matrix units in eigenbases of $`M_0,N_1,\mu V^q`$
respectively, grouping by the ratio $`u=m_\alpha/m_\beta`$ of
the associated eigenvalues. These are the nodes in the
[Stieltjes formula](stieltjes.md), **before** taking $r$-th
roots. Use the same $X_u,H_u$ on the subtracted matrix $V$,
expressed there in the basis of $V$.

Make the interpolation replacements from
[Section 3 of the corner proof](completion.md) in both terms
of (3). For every component pair on the left the two moments
with weights $`s_i^q,s_j^q`$, after subtracting the corresponding
moments for $V$ times $`\mu`$, are given by $M_0$ since
$`M-\mu V^q=M_0`$. On the right the first-column marginal
remains $N_1$ and the third cancels. For the mixed moments,
for arbitrary complex $X,Y,H$,
```math
 \sum_{ij}s_i^{q-1}s_j\overline{L_{ij}}R_{ij}
 =\mu\sum_{ab} d_a^{q-1}d_b\overline{X_{ab}}H_{ab},
                                                               \tag{4}
```
and likewise with the exponents $`1,q-1`$ exchanged. Indeed
pair $`L^* E R`$ with $`(EE^*)^{r-1}E`$. The $B$ terms cancel
by (2), the $U$ terms are zero and the $V$ term gives (4).
Taking adjoints of the three inputs and conjugating yields
the other identity. Thus the difference of the **replaced**
forms is exactly the right side of (3), by the same two
orthogonalities and node evaluation as in the corner proof.

We must check that the increase in the $E$ form is at least
$`\mu`$ times the increase in the $V$ form. First write the
calculation for positive $s_i$. In the space of arrays indexed
by $i,j$ put
```math
 Z_{ij,ij}=(s_i/s_j)^q,\qquad
 (\ell_u)_{ij}=s_j^{q/2}\mathcal L(X_u)_{ij},\qquad
 (h_u)_{ij}=s_j^{q/2}\mathcal R(Y_u,H_u)_{ij},
```
where $Z$ is diagonal. Put $`g=1/r,\ b=1-g`$. By the
definition of the two interpolation errors, the increase in
the $E$ form equals
```math
 \langle y,\mathcal C_Z y\rangle,\qquad
 y=\left((f_Z(u)\ell_u)_u,\ ((uI-Z)h_u)_u\right),\qquad
 f_z(u)=z^{g/2}(u^b-z^b).
```
Here $`\mathcal C`$ is (1) in the [kernel proof](stieltjes.md).
For each matrix unit $e_{ab}$ in the $V$ basis let
```math
 (J e_{ab})_{ij}
 =\frac{s_j^{q/2}\mathcal R(0,e_{ab})_{ij}}{\sqrt{\mu d_b^q}},
 \qquad v_{ab}=d_a^q/d_b^q .
```
In this paragraph $J$ denotes a linear map on arrays. The two
right moments with marginal $`N_3=\mu V^q`$ give
$`J^*J=I`$ and $`J^* ZJ=\mathrm{diag}(v_{ab})`$. They also give
$`J^*(uI-Z)h_u=0`$, since the first column acts on disjoint
spaces and $H_u$ has entries only at node $u$. Moreover
```math
 (J^* f_Z(u)\ell_u)_{ab}
  =\sqrt{\mu d_b^q}\, f_{v_{ab}}(u)(X_u)_{ab}.              \tag{5}
```
Indeed $`s_j^q f_z(u)=u^b s_i s_j^{q-1}-s_i^{q-1}s_j`$ for
$`z=(s_i/s_j)^q`$, so (5) follows from (4) and its companion.

Use (4) of the [Stieltjes formula](stieltjes.md) with this
isometry. The compressed form is precisely $`\mu`$ times
the increase for $V$. Its right input vanishes because each
$`(H_u)_{ab}`$ occurs at $`u=v_{ab}`$, while (5) gives its
left input. This proves the required comparison.

For zero singular values replace each by $`\delta>0`$ in
the array calculation, keeping the bases and all components
fixed. Normalize the resulting map $`J_\delta`$ by multiplying
on the right by $`(J_\delta^*J_\delta)^{-1/2}`$, which tends
to the identity. Indeed the unnormalized moments converge,
including those with $Z$ inserted and those in (5), because
their weights are $`s_i^q,s_j^q,s_i^{q-1}s_j,s_i s_j^{q-1}`$.
Thus the compressed inputs and operator converge to those just
computed, with strictly positive compressed eigenvalues. The
original increase converges by continuity of the weighted
Hessian and its interpolants. This justifies (3) also for
the rectangular matrix with zero padding.

## 5. Concavity and scalar comparison

Along affine paths $`P(t),Q(t)`$ put
```math
 Y(t)=\tfrac12\log\big(A^{-1}P(t)^{1/r}A^{-1}\big),\qquad
 X(t)=\tfrac12\log\big(D^{-1}Q(t)^{1/r}D^{-1}\big).
```
Rotate $`e^{X(t)}D`$ by the smooth left unitary $K(t)$ giving
$`Q(t)^{1/q}`$. Let $W(t)$ denote the actual maximizing variable
for the prescribed data. Set
```math
 H(t)=\tfrac12\log\big(
 V^{-1} e^{-X(t)} K(t)^* W(t)^{1/r} K(t) e^{-X(t)} V^{-1}
 \big).
```
In the difference on the left of (3) replace $tL,tR$ by
$`\mathcal L(X(t)),\mathcal R(Y(t),H(t))`$ and $tX,tH$ by
$`X(t),H(t)`$. This gives an upper bound on (1), exact at zero.
Indeed after the bottom rotation and a right unitary on the
first column, $A,D$ have the required values. The new $V$ has
the maximizing left Gram, so the third column needs only a
right unitary. The transformed $B,U$ give admissible trials
with the correct penalties.

In the second-order Taylor expansion one may replace $H(t)$
by $`tH'(0)`$ with error $`o(t^2)`$ since the first differential
in this variable vanishes by (2). The two accelerations give
$`2r\,\mathrm{Tr}(M_0 X''(0)+N_1 Y''(0))`$. Therefore (3)
bounds the second derivative of (1) above by that of
```math
 \|e^{X(t)} M_0^{1/q}\|_q^q+\|N_1^{1/q}e^{Y(t)}\|_q^q .
```
This is nonpositive by Epstein's theorem as in
[Section 4 of the corner proof](completion.md). This proves
the claim, including the boundary by continuity.

Take singular bases of $C_0$, rotating the extra column as
needed. Pinch $P,Q$ by simultaneous diagonal signs. By joint
concavity the value can only increase. At diagonal positive
inputs with $`\epsilon>0`$ the unique maximizing $W$ is diagonal
by the same sign symmetry. Hence the unique minimizing blocks
for $`V=W^{1/q}`$ are diagonal as well. The value splits into a
sum of scalar values, since restriction to diagonal $W$ retains
the maximum and the minima there split. Pass to $`\epsilon=0`$
and allow singular inputs by continuity.

The scalar value at $`\epsilon=0`$ is jointly concave and
homogeneous of degree one in the $q$-th powers of the moduli
of $A,C_0,D$ by the perspective argument of
[Section 5 of the corner proof](completion.md). The sum of
the scalar values is bounded by the value at the sums. Thus
for arbitrary fixed $A,C_0,D,V$ the minimum in $B,U$ in (1)
at $`\epsilon=0`$ is at most the scalar max-min at
$`\|A\|_q,\|C_0\|_q,\|D\|_q`$. This includes rectangular blocks
by padding to squares, applying polar decompositions in the first
column and second row, and compressing the two free blocks back.
The prescribed $V$ retains its norm in this operation.

## 6. Application to the lower comparison

Suppose first that the scalar gradient has the form
```math
 J=\begin{pmatrix} a&c&-f\\-b&d&e\end{pmatrix},
 \qquad a,c,d,e>0,\qquad b,f\ge0 .
```
Here $`C=(JJ^t)^{r-1}J`$ is entrywise nonnegative. For $b>0$
use $`\lambda=C_{21}/b^{q-1}`$ and for $f>0$ use
$`\eta=C_{13}/f^{q-1}`$. Prescribe zero in the corresponding
cell if the denominator vanishes. Set $`\mu=C_{23}/e^{q-1}`$.

We have $`\mu>1`$. Put $`h=(-f,e)^t`$. Then
```math
 e C_{23}\ge h^t(JJ^t)^{r-1}h\ge \|h\|_2^q .
```
The second bound follows for $`1<r<2`$ by operator monotonicity
applied to $`JJ^t\succeq hh^t`$ and for $`r\ge2`$ by scalar
Jensen in the spectral measure of $h$. It suffices if $f>0$.
For $f=0$ the second bound is strict, since $d>0$.
For $`r\ge2`$ this follows from the first moment. For $`1<r<2`$
use the positive integral of $`x/(s+x)`$ against a constant
times $`s^{r-2}\,ds`$ representing $`x^{r-1}`$. The resolvent
comparison is strict on $h$ for large $s$ by expansion at infinity.

In the scalar problem at $a,c,d$ the free minimizers at $V=e$
are $`B=-b,U=-f`$ by convexity and stationarity. The derivative
of the minimum including the $V$ penalty vanishes there too.
Indeed the gradient of the matrix term divided by $q$ is $C$,
and the unique minimizers depend continuously on the data, so
the first differential of the minimum is the partial one.
By concavity in $`W=|V|^q`$ this is a global maximum.

In the four positive cells of $J$ take their entries times
unit Schatten $q$ norming functionals for the corresponding
blocks of $T$. Complete the other two cells by Section 5. The
penalty for $V$ cancels against the same scalar penalty, giving
```math
 \|S\|_q^q+\lambda\|B\|_q^q+\eta\|U\|_q^q
 \le\|C\|_p^p+bC_{21}+fC_{13}.
```
Now pair against $T$ with a cancelling direct summand for
each positive penalty as in the [signed comparison](signed.md).
The common extra cost on each side is $`bC_{21}+fC_{13}`$.
Hölder gives the theorem.

## 7. Number of columns

For clarity we give the support reduction used here, following
[Ma's reduction to three columns](https://doi.org/10.5281/zenodo.24859135).
Delete zero columns. With $c_i$ the columns of $C$ and $T_i$
the corresponding block columns of $T$, minimize
```math
 \mathrm{Tr}\left(\sum_i x_i T_i T_i^*\right)^{p/2}
 \quad\text{over}\quad x_i\ge0,\qquad
 \sum_i x_i c_i c_i^t=CC^t .
```
This concave function has a minimum at a vertex of the compact
polytope. At most three coordinates there are positive, since
the space of real symmetric two-by-two matrices has dimension
three. Scaling columns by $`\sqrt{x_i}`$ preserves the scalar
Gram and scales the corresponding gradient columns by the same
factors, including at rank deficiency by singular value calculus.
A violation at the all-ones point would remain a violation.

Each surviving column of $J$ has positive inner product with
its column of $C$ and hence a positive entry. Also
$`JJ^t=(CC^t)^{p-1}`$ has nonnegative off-diagonal entry.
If no column of $J$ is strictly positive, the off-diagonal
entry must be zero, as must every column product. Then the
scalar Gram is diagonal, each block column is supported in
only one row, and the inequality follows from the one-row
comparison on each row. For one row this is the reverse
triangle inequality for positive matrices with the trace
$`p/2`$ quasi-norm, applied to the row Gram summands. It
follows by normalizing each summand to quasi-norm one and
using concavity of the trace power.

With one strictly positive column all other columns have
their nonpositive entries either in the same row, handled
by the [one-sided theorem](signed.md), or in opposite rows,
handled in Section 6. A sole surviving column also follows
by the one-row comparison after adjoint. This proves the
theorem for every finite number of columns.

For the unrestricted conjecture this leaves the three-column
patterns with two strictly positive columns and one signed
column, and the entrywise nonnegative gradient problem.
