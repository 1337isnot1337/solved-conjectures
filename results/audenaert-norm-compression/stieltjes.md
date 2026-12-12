# A matrix-valued Stieltjes interpolation formula

[Second derivative comparison](completion.md) · [Opposite signed columns](opposite.md) · [Algebra check](check_stieltjes.py)

The interpolation error for the Schatten Hessian has a stronger
property than positivity. After different normalizations on the two
sides, it is a Stieltjes transform **in the evaluation point**. This
allows compression to a subspace even when a marginal comes with a
minus sign. The proof covers the full exponent range in one argument.

## 1. Kernel and assertion

Fix $`0<g<1`$, set $`b=1-g`$, and use principal powers. For
positive nodes $u,w$ write $`I_\alpha H(u,w;z)`$ for interpolation
of $H$ by an affine function of $`z^\alpha`$, with the tangent
convention for equal nodes. Put
```math
\begin{aligned}
 H(z)&=\frac{z-1}{z^g-1},\qquad
 K_z(u,w)= I_1 H(u,w;z)-H(z),
 \\ J_z(u,w)&= I_b H(u,w;z)-H(z),\qquad
 f_z(u)=z^{g/2}(u^b-z^b).
\end{aligned}
```
Define a matrix kernel on two copies of the node set by
```math
 \mathcal C_z(u,w)=
 \begin{pmatrix}
 \dfrac{K_z(u,w)}{f_z(u) f_z(w)}
 &
 \dfrac{J_z(u,w)}{(u^b-z^b)(w-z)}

 \\ \dfrac{J_z(u,w)}{(u-z)(w^b-z^b)}
 &
 \dfrac{K_z(u,w)}{(u-z)(w-z)}
 \end{pmatrix}.                                           \tag{1}
```
Singularities at positive nodes are removable. In the
[earlier notation](kernels.md), the unnormalized diagonal and
off-diagonal entries are $`K_r`$ and $`\sqrt{X}K_{r-1}`$ with
$`r=1/g`$, evaluation point $`X=z^g`$ and nodes $`u^g,w^g`$.
For the latter identity use
$`F_r(u^g)=u^b+F_{r-1}(u^g)`$.

**Theorem.** On every finite set of nodes,
```math
 \mathcal C_z=\int_0^\infty\frac{\mathcal D_s}{s+z}\,ds,\qquad
 \mathcal D_s=-\frac1\pi\,\mathrm{Im}\,\mathcal C_{-s+i0}
 \succeq0.                                                 \tag{2}
```
The imaginary part is entrywise on this complex symmetric matrix.
In particular for positive $z$, congruence by $`f_z(u)`$ on
the first copy and $`u-z`$ on the second proves positivity of
the unnormalized block kernel.

Analyticity in the slit plane follows from the interpolation
zeros, double for equal nodes, and injectivity of the powers
used. At zero the entries are $`O(|z|^{-g})`$. At infinity
$`H(z)=O(|z|^b)`$, so the upper diagonal entry is
$`O(|z|^{-b})`$ and the others are $`O(|z|^{-1})`$.
The integral in (2) thus follows entry by entry from the
keyhole contour formula with conjugate boundary values. It
remains to prove positivity of its density.

## 2. The rank-one part of the density

Fix $s>0$ and write
```math
\begin{aligned}
 c&=\cos(\pi b),\qquad j=\sin(\pi b),\qquad \eta=c+ij,
 \\ a&=s^b,\qquad S=s^g,\qquad
 D=\frac{1+s}{1+2cS+S^2},\qquad
 H_s=H(-s+i0)=D(1+S\eta),\qquad \lambda=j S D .
\end{aligned}
```
In the calculations below set $`p=u^b,\ q=w^b`$,
$`d_u=|p-a\eta|^2`$, and similarly for $d_w$.
The lower diagonal block of $`\pi\mathcal D_s`$ has entries
$`\lambda/((u+s)(w+s))`$. The upper right block has entries
$`-\xi_u/(w+s)`$, where
```math
 \xi_u=\mathrm{Im}\frac{H(u)-H_s}{p-a\eta}
      =\frac{j}{d_u}\big[a(H(u)-D)-SDp\big].
```
Indeed $`J_z/(u^b-z^b)`$ is the difference of
$`(H(u)-H(z))/(u^b-z^b)`$ and the real interpolation slope.

Subtract the outer product with coordinates
$`-\xi_u/\sqrt\lambda`$ on the first copy and
$`\sqrt\lambda/(u+s)`$ on the second. Only the upper diagonal
block remains. Multiply its $u,w$ entry by
$`S d_u d_w/(j H(u) H(w))`$, a positive diagonal congruence.
Denote this new kernel by $B$. With $`L(u)=1/H(u)`$ and
$`[u,w]h=(h(u)-h(w))/(u-w)`$ we get
```math
\begin{aligned}
 B={}&(pq-a^2)[u,w]\big((x+s)L(x)\big)
 \\ &{}+s(pL(u)+qL(w))-(1+s)pq L(u)L(w)
 \\ &{}+a^2(L(u)+L(w)-1/D).
\end{aligned} \tag{3}
```
To check the expansion, the upper diagonal entry of (1) on
the upper bank is
```math
 -\frac{\eta}{S}
 \frac{I_1 H(u,w;-s)-H_s}{(p-a\eta)(q-a\eta)}.
```
Use $`\eta(p-a\bar\eta)(q-a\bar\eta)=\eta pq-a(p+q)+a^2\bar\eta`$
and $`I_1 H(u,w;-s)/(H(u)H(w))=[u,w]((x+s)L(x))`$.
The terms in $`pq`$ without a divided difference combine using
$`D(1+2cS+S^2)=1+s`$ and $`aS=s`$.

## 3. The remaining positive kernel

Put $`F_\beta(x)=(x^\beta-1)/(x-1)`$. Thus $`L=F_g`$ and
$`pL(u)=1-F_b(u)`$. Straight substitution, or clearing
$`(u-1)(w-1)(u-w)`$, gives
```math
\begin{aligned}
 pq\left([u,w](xL(x))-L(u)L(w)\right)
    &=-uw[u,w]F_b,
 \\ pq[u,w]L+1-F_b(u)F_b(w)
    &=1-[u,w](xF_b(x)).
\end{aligned}
```
Use the measure $`d\sigma(t)=j\,dt/(\pi(1+t))`$.
The beta integral gives
```math
 F_b(x)=\int_0^\infty\frac{t^b}{x+t}\,d\sigma(t),\qquad
 L(x)=\int_0^\infty\frac{t^{1-b}}{x+t}\,d\sigma(t),\qquad
 \int_0^\infty t^{-b}\,d\sigma(t)=1 .
```
In particular
```math
 L(u)+L(w)-[u,w](xL(x))
 =1-\int_0^\infty\frac{uw t^{-b}}{(u+t)(w+t)}\,d\sigma(t).
```
Inserting these formulas into (3) yields
```math
 B=s+a^2(1-1/D)+\int_0^\infty
 (t^b-a^2t^{-b})\frac{uw-st}{(u+t)(w+t)}\,d\sigma(t).
```
The constant cancels. In fact
```math
 \int_0^\infty\frac{t^b-a^2t^{-b}}{t-s}\,d\sigma(t)
 =\frac{1+a^2-2ca}{1+s}.
```
To see this, use the boundary value of $`F_b+a^2F_{-b}`$ at
$`-s+i0`$, since $`F_{-b}(x)=-\int t^{-b}(x+t)^{-1}d\sigma(t)`$.
Dominated convergence holds for the difference because its
numerator vanishes at $s$. Finally,
```math
 \frac{uw-st}{(u+t)(w+t)}
 =\frac{t}{t-s}\frac{(u+s)(w+s)}{(u+t)(w+t)}-\frac{s}{t-s}.
```
Using $`s+a^2(1-1/D)=s(1+a^2-2ca)/(1+s)`$ leaves
```math
 B(u,w)=\int_0^\infty
 \frac{t(t^b-s^{2b}t^{-b})}{t-s}
 \frac{u+s}{u+t}\frac{w+s}{w+t}\,d\sigma(t).
```
This is a Gram kernel. Its weight is nonnegative by monotonicity
of $`t^{2b}`$, with the continuous value at $s$. All divided
differences extend to repeated nodes. This proves (2).

## 4. Compression consequence

Let $Z$ be a positive definite matrix on a finite-dimensional
space and $U$ an isometry into that space. For a finite node
list, apply scalar functional calculus in the $z$ variable of
each entry of (1). Then, for every vector $y$ on the tensor
product with the two copies of the node list,
```math
 \langle y,\mathcal C_Z y\rangle
 \ge \langle (I\otimes U^*)y,
          \mathcal C_{U^*ZU}(I\otimes U^*)y\rangle.         \tag{4}
```
Indeed $`(s+Z)^{-1}\succeq U(s+U^*ZU)^{-1}U^*`$ by
compressing the variational formula for the inverse quadratic
form to the range of $U$. Tensor with the positive density
$`\mathcal D_s`$ and integrate. The extra projection in (4)
will retain the cost of the subtracted block in the
[completion with opposite signs](opposite.md).
