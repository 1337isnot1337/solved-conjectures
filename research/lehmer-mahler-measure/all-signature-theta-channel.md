# The modular harmonic channel in every convergent reciprocal signature

**Partial research (2026-11-30).** For an even integral lattice of
signature $`(p,q)`$ with $`p\ge q\ge1`$ and $`p>3`$, the geometric
eigenspace at $`q(p-2)`$ has a holomorphic theta pairing of weight
$`k=(p-q)/2`$. In weight zero the pairing is constant, so every
positive-index shell projection onto this eigenspace vanishes.
In every positive weight the pairing is cuspidal. The weight-one
assertion uses the [weak cusp escape refinement](low-weight-theta-norm.md#1-the-weight-one-harmonic-pairing-is-cuspidal)
in addition to the energy argument below.

The proof extends the [Salem theta-kernel calculation](slow-theta-kernel.md)
and [cusp-lift argument](slow-theta-cusp-lift.md) by genus-two convergence
and exact scaling of null-pair orbital integrals. For reciprocal trace
lattices, $`k`$ is the number of compact trace embeddings.
No higher-rank equidistribution estimate, uniform period bound or
Mahler gap follows.

## 1. Setup and the geometric kernel identity

Let $`L`$ be an even integral lattice with $`Q=B/2`$, real signature
$`(p,q)`$, $`p\ge q\ge1`$, and even rank $`n=p+q=2d`$.
Put $`k=(p-q)/2=d-q\ge0`$. Assume $`p>3`$.
Let $`G=SO(p,q)^\circ`$, $`K=SO(p)\times SO(q)`$, and
$`Y=\Gamma\backslash G/K`$ for an integral arithmetic group
$`\Gamma`$, with probability Haar measure.

Use the invariant metric in which the elementary positive/negative
boosts are orthonormal. For $`q=1`$ this has hyperbolic curvature $`-1`$.
At a negative $`q`$-plane $`z`$, put
```math
 s_z(x)=|x_-|^2,\qquad a=Q(x),\qquad Q_z(x)=a+2s_z(x).
```
Use the usual Siegel kernel of weight $`k`$ for $`\rho_L`$:
```math
 \Theta_L(\tau,z)
 =v^{q/2}\sum_{x\in L^\vee}
       e^{2\pi iua-2\pi vQ_z(x)}e_{x+L},\qquad \tau=u+iv.
 \tag{AS1}
```
The all-signature normalization and transformation law are those of
[Bruinier--Schwagenscheidt, Section 2.5](https://link.springer.com/article/10.1007/s00209-020-02572-y).
Average over the finite image of $`\Gamma`$ in $`O(L^\vee/L)`$
as in the [finite-discriminant averaging step](slow-theta-kernel.md#4-the-full-integral-group-and-the-actual-shell-coefficient). Write $`\overline\Theta_L`$ for the descended kernel.
This preserves its zero component and modular law.

At the base point, the boost $`B_{ij}`$ interchanges positive
coordinate $`x_i`$ and negative coordinate $`y_j`$. Directly,
```math
 \sum_{i,j}(B_{ij}s)^2=4s(a+s),\qquad
 \sum_{i,j}B_{ij}^2s=2qa+2ns.
 \tag{AS2}
```
For a function of $`s`$, the positive geometric Laplacian is
the negative of this boost sum at the base point. Consequently,
for one theta summand $`\psi_x`$,
```math
 \frac{\Delta_G\psi_x}{\psi_x}
 =-64\pi^2v^2s(a+s)+8\pi vqa+8\pi vns.
```
Direct differentiation with
$`\Delta_k=-v^2(\partial_u^2+\partial_v^2)+ikv\partial_u-kv\partial_v`$
and the prefactor $`v^{q/2}`$ gives
```math
 \boxed{(\Delta_G-q(p-2))\Theta_L=4\Delta_k\Theta_L.}
 \tag{AS3}
```
For verification of the constant, the modular derivative of the
zero-vector summand $`v^{q/2}`$ is
$`-q(q-2+2k)v^{q/2}/4=-q(p-2)v^{q/2}/4`$.
Local Gaussian domination justifies differentiation of the series.

## 2. Square-integrability from the genus-two convergence criterion

Let $`w_{\mathbb Q}`$ be the rational Witt index. Then
$`n-w_{\mathbb Q}\ge p>3`$. Weil's convergence criterion for a
theta integral of genus two is exactly $`n-w_{\mathbb Q}>3`$;
see [Kudla, January 7, 2002 version, I.2, equation I.2.3](https://www.math.toronto.edu/~skudla/kyoto.pdf).
Only convergence is used here, not equality with an Eisenstein series.

In particular, for every fixed $`b>0`$,
```math
 \int_Y\left(\sum_{x\in L^\vee}e^{-bQ_z(x)}\right)^2dm(z)<\infty.
 \tag{AS4}
```
The square is the positive genus-two theta series at a diagonal
modular argument. The adelic integral decomposes into finitely many
positive multiples of integrals on the real arithmetic components;
positivity gives finiteness on each, and finite covers preserve it.
The finite support may be $`\widehat{L^\vee}{}^2`$.

Every fixed geometric derivative of AS1, and every modular derivative
on a modular compact set, is bounded by a constant times one such
Gaussian envelope. Polynomial factors are in physical coordinates
$`g^{-1}x`$, and $`|Q(x)|\le Q_z(x)`$.
Thus all these derivatives lie in $`L^2(Y)`$. The
[compact convolution cutoffs](full-shell-horospherical-transfer.md#6-positive-compact-cutoffs-converge-in-every-such-norm),
with the right-$`K`$ averaging used in TP13--TP15, put the theta
components in the closed domain of $`\Delta_G`$ and justify
modular differentiation in $`L^2`$.

## 3. Exact scaling of the null contributions

Set
```math
 A_z(x,y)=Q_z(x)+Q_z(y),\qquad
 J(v)=\int_Y\sum_{x,y\in L^\vee\setminus\{0\}}
                       e^{-2\pi vA_z(x,y)}dm(z).
```
This is finite at $`v=1`$ by AS4. Split the pairs according to
their rational Gram matrix, with entries $`Q(x),Q(y),B(x,y)`$.
The nonzero entries lie in a fixed lattice $`N^{-1}\mathbb Z`$.
Since
```math
 |Q(x)|,|Q(y)|,|B(x,y)|\le A_z(x,y),
```
the total contribution from a nonzero Gram matrix is at most
$`e^{-c_L(v-1)}J(1)`$ for $`v\ge1`$.

If the Gram matrix is zero, the span $`E=\langle x,y\rangle`$
is totally isotropic of rank $`r=1`$ or $`2`$. Let $`J_r(v)`$
be the contribution from rank $`r`$. We claim the exact scaling
```math
 J_r(v)=v^{-r(n-r-1)/2}J_r(1).
 \tag{AS5}
```
Here $`J_r=0`$ if such a rational isotropic subspace does not exist.

Unfold each $`\Gamma`$-orbit of ordered pairs. Its stabilizer
$`H`$ fixes $`E`$ pointwise. It is unimodular: its Levi factor is
an orthogonal group on $`E^\perp/E`$, and its unipotent radical
has graded pieces $`\mathop{\mathrm{Hom}}(E^\perp/E,E)`$ and
$`\bigwedge^2E`$. The orthogonal Levi acts on this radical with
determinant of absolute value one.

Choose a real Witt decomposition and let $`a_t`$ dilate $`E`$
by $`t>0`$, its dual plane by $`t^{-1}`$, and fix the remaining
space. This lies in $`G`$ and normalizes $`H`$. Conjugation on
the two radical pieces has weights $`t`$ and $`t^2`$ respectively,
so its Haar modulus on $`H`$ is
```math
 t^{r(n-2r)+2\binom r2}=t^{r(n-r-1)}.
 \tag{AS6}
```
Disintegration of Haar on $`H\backslash G`$ therefore gives
$`\int f(a_t^{-1}g)d\dot g=t^{-r(n-r-1)}\int f(g)d\dot g`$.
Taking $`t=\sqrt v`$ changes the Gaussian at the pair by the
factor $`v`$ in its exponent. The same scaling holds on the unfolded
integral over $`\Gamma_{x,y}\backslash G`$: the stabilizer quotient
has a fixed finite volume. Finiteness follows already from the
finite positive orbital integral at $`v=1`$ and Haar disintegration.
This proves AS5 orbit by orbit. Nonnegative Tonelli sums it over
all orbits, with no orbit-counting bound needed.

The vector norm of $`\Theta_L-v^{q/2}e_0`$ is at most
$`v^{q/2}\sum_{x\ne0}e^{-2\pi vQ_z(x)}`$; finite discriminant
averaging cannot enlarge it. Thus
```math
 \begin{aligned}
 \|\overline\Theta_L(u+iv,\cdot)-v^{q/2}e_0\|_2^2
 &\le C_L\bigl(v^qe^{-c_L(v-1)}+v^{q-d+1}+v^{q-2d+3}\bigr)
 \\ &\le C'_L v^{1-k}\qquad(v\ge1).
 \end{aligned}
 \tag{AS7}
```
Indeed $`q-d+1=1-k`$, $`q-2d+3=3-p`$, and
$`3-p\le1-k`$ because $`d\ge3`$. The estimate is uniform in
$`u`$ but its constants are lattice-dependent.

## 4. The harmonic lift in weights zero, one, and higher

Let $`\varphi\in L^2(Y)`$ satisfy
$`\Delta_G\varphi=q(p-2)\varphi`$. This eigenvalue is positive,
so $`\varphi`$ has mean zero. AS3--AS4 justify
```math
 H_\varphi(\tau)=\int_Y\overline\Theta_L(\tau,z)
                          \overline{\varphi(z)}dm(z),\qquad
 \Delta_kH_\varphi=0.
 \tag{AS8}
```
It transforms with weight $`k`$ for the finite unitary representation
$`\rho_L`$. AS7 implies, at every modular cusp,
```math
 H_\varphi(u+iv)=O_{L,\varphi}(v^{(1-k)/2}).
 \tag{AS9}
```

We give a single energy argument for holomorphy, including $`k=0,1`$.
For a harmonic modular function $`H`$ with AS9, solve its Fourier
coefficient ODE at a cusp. The zero-frequency term is
$`A+Bv^{1-k}`$ for $`k\ne1`$, and $`A+B\log v`$ for $`k=1`$.
Every positive-frequency decaying solution is a multiple of
$`e^{-2\pi tv}`$, $`t>0`$. Every negative-frequency decaying
solution is a multiple of
$`e^{2\pi tv}\Gamma(1-k,4\pi tv)`$, also for $`k=1`$.
The other nonzero-frequency solution grows exponentially and is
excluded by AS9. The finite order of $`\rho_L(T)`$ bounds all
frequency denominators. Bounds on the Fourier data and its first
derivative at one fixed height then make the remaining series and
its first derivatives exponentially decreasing at larger heights.

Consequently the constant terms and derivatives have these forms:

- if $`k\ge2`$, $`H=Bv^{1-k}+O(e^{-cv})`$ and
  $`\partial_{\bar\tau}H=O(v^{-k})+O(e^{-cv})`$;
- if $`k=0,1`$, $`H=A+O(e^{-cv})`$ and
  $`\partial_{\bar\tau}H=O(e^{-cv})`$.

Polynomial factors in the exponential errors can be absorbed by
reducing $`c>0`$. Define the invariant one-form
```math
 \eta=v^k\langle\partial_{\bar\tau}H,H\rangle\,d\bar\tau,
```
with inner product linear in its first argument. The modular law
and unitary representation make it invariant. The identity
$`\Delta_k=-4v^{2-k}\partial_\tau(v^k\partial_{\bar\tau})`$
gives
```math
 d\eta=-2i v^k\|\partial_{\bar\tau}H\|^2du\wedge dv.
 \tag{AS10}
```
Integrate on a fundamental domain cut off at height $`T`$.
Paired boundaries cancel, and the upper boundary tends to zero:
its integrand is $`O(T^{1-k})`$ for $`k\ge2`$ and exponentially
small for $`k=0,1`$. Stokes and nonnegativity give
$`\partial_{\bar\tau}H=0`$. The same argument may be performed
on a torsion-free finite cover.

Thus $`H_\varphi`$ is holomorphic and holomorphic at the cusps.
For $`k\ge2`$ it is cuspidal by AS9. At $`k=1`$, the
energy argument alone allows a constant term. The subsequent
[weak cusp escape proof](low-weight-theta-norm.md#1-the-weight-one-harmonic-pairing-is-cuspidal)
shows that $`H_\varphi(u+iv)\to0`$ uniformly in $`u`$,
and hence removes that constant term at every cusp. Thus the
weight-one pairing is also cuspidal.
For $`k=0`$ it is a constant invariant vector:
the norm maximum principle on the compactified modular curve
makes every derivative zero. In particular all its positive-index
Fourier coefficients vanish in weight zero.

## 5. Exact positive shell coefficient in every covered signature

For a positive integer $`D_0`$ define the raw shell
```math
 C_{D_0}(z)=\frac12\sum_{\substack{x\in L\\Q(x)=D_0}}
                              e^{-2D_0|x_-|^2}.
```
At $`v_0=D_0/(2\pi)`$, the zero discriminant component of AS1
has Fourier coefficient
$`2v_0^{q/2}e^{-D_0^2}C_{D_0}`$. Write $`a_\varphi(D_0)`$
for the corresponding holomorphic coefficient of $`H_\varphi`$.
The same $`L^2`$ pairing and Fourier extraction as in TP16 give
```math
 \boxed{\displaystyle
 \langle C_{D_0},\varphi\rangle
       =\frac12\left(\frac{2\pi}{D_0}\right)^{q/2}
                                  a_\varphi(D_0).}
 \tag{AS11}
```
In particular, in weight zero the entire positive shell is
orthogonal to this geometric eigenspace. For a reciprocal trace
lattice, $`k`$ is the number of compact trace embeddings and the
target shell has $`D_0=d`$. This theorem does not identify the
dominant mixing channel for a higher-rank Cartan average; it only
identifies this exact theta channel and its shell coefficients.

## Review status

The coordinating researcher wrote AS1--AS11. Two independent
reviewers read the actual proof, including the null-stabilizer
modulus, orbital scaling, Fourier boundary estimates and energy
identity; both mathematical reviews passed. The primary theta
normalization and genus-two convergence sources were checked.
The coordinating researcher and an independent reviewer also read
the integrated file and navigation; both final reviews passed.
The weight-one refinement is proved and independently reviewed in
the linked LW1 argument. The coordinating researcher and an
independent reviewer also passed the final saved refinement and
navigation update.
No numerical verification, Lean check, uniform arithmetic-period
bound or Mahler gap is claimed.
