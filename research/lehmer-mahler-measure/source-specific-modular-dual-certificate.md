# A source-specific modular dual criterion for the genus mean

**Reviewed supporting criterion, 1 December 2026.** This concerns the
[even-degree, everywhere-finite-split quaternion source](quaternion-ramification-source-choice.md),
along the hypothetical Salem family tending to one. It does not
prove the missing lower bound. It gives an exact numerical target for a
Viazovska-style dual certificate, including all binary class phases and
the original determinant-one probability norm. No source, Haar measure,
compact fiber, or flow file is changed.

## 1. The actual operator and its coefficients

Write $`h=h_E`$, $`L=\log\beta>0`$, and

```math
 X=\ell^2(C_E,1/h),\qquad
 (\mathcal B\xi)(g)=h^{-1}\sum_{a\in C_E}
       \xi(a)\chi_f(a)^{-1}H_a(g),\qquad
 T\xi=(\mathcal B\xi)\Theta_{{\rm gen},0}.
```

These are exactly the [AC scalar operators](all-binary-genus-covariance.md#1-the-binary-hilbert-space-and-its-actual-phases),
not independently chosen GL2 extensions. The codomain inner product is the squared
determinant-one probability norm from AC/AB. All inner products are
linear in the first slot. The character vectors $`e_\nu(a)=\nu(a)^{-1}`$
form an orthonormal basis of $`X`$.

**VD1.** The missing sufficient estimate is

```math
 hL\|T\|^2\ge16^{-d}e^{-r_d},\qquad r_d=o(d).
 \tag{1}
```

The existing centered estimate is strictly smaller than this scale; no
lower estimate for $`T`$ is supplied by it. The [AB compact-fiber identity](all-binary-compact-fiber.md#4-different-translation-for-the-entire-operator)
is an alternative realization of the same norm, not permission to
replace the actual fiber by its average or its most favorable member.

Let $`Y`$ be the Hilbert space of actual weight-three cusp forms at a
common finite level and character containing $`T(X)`$, with that same
probability measure. One may instead take the finite-dimensional space
$`T(X)`$ itself, but its unknown metric must then be retained. Coefficient
functionals are bounded on either finite-dimensional space. Enlarging
$`Y`$ can increase their squared norms; it does not give an equality.

For finitely many actual principal-cusp indices $`\eta_1,\ldots,\eta_N`$,
let $`E:Y\to\mathbb C^N`$ be the coefficient map and put $`C=ET`$.
Thus $`C_{j\nu}=a_{\eta_j}(F_{\chi\nu}\Theta_{{\rm gen},0})`$.

**VD2.** These entries retain the actual convolution

```math
 C_{j\nu}=\sum_{\alpha+4\zeta=\eta_j}
       a_\alpha(F_{\chi\nu})b_\zeta(\Theta_{{\rm gen},0}),
 \qquad b_0=1,                                    \tag{2}
```

with precisely the permitted positive integral indices, finite cutoffs,
and class phases. Formula (2) is just multiplication of the actual
convergent Fourier series. In particular, [AW's norm inequality](all-binary-genus-covariance.md#9-the-unit-coefficient-lower-bound-at-weight-three) excludes
every nonconstant auxiliary summand at index $`1`$, and

```math
 a_1(T\xi)=\frac{2\xi(1)}{hL},\qquad
 \|a_1T\|_{X^*}^2=\frac4{hL^2}.                    \tag{3}
```

The last equality follows because evaluation at $`1\in C_E`$ has norm
$`\sqrt h`$ in $`X`$, attained by $`\sqrt h\,1_{\{1\}}`$.
There is no replacement of a coherent class sum by a positive scalar
coefficient at the other indices.

## 2. The exact global Gram certificate

Set $`G=EE^*`$, the complete probability Petersson Gram matrix of the
coefficient Riesz vectors. Matrix adjoints below are ordinary Hermitian
adjoints in orthonormal coordinates, consistent with the first-slot
convention.

**VD3.** With $`G^\dagger`$ the Moore--Penrose inverse,

```math
 C^*G^\dagger C\preceq T^*T.                       \tag{4}
```

Indeed, $`\ker G=\ker E^*`$, so $`\mathop{\mathrm{ran}}C\subseteq
\mathop{\mathrm{ran}}G`$. The operator $`E^*G^\dagger E`$ is the orthogonal
projection onto $`\mathop{\mathrm{ran}}E^*`$. Compressing that projection
between $`T^*`$ and $`T`$ proves (4), including a singular Gram matrix.

**VD4.** An explicitly certified positive definite matrix $`H\succeq G`$
gives the usable weaker bound

```math
 C^*H^{-1}C\preceq T^*T.                           \tag{5}
```

For $`A=H^{-1/2}E`$, one has $`AA^*=H^{-1/2}GH^{-1/2}\preceq I`$,
hence $`A^*A\preceq I`$; compress again. In particular the exact
sufficient certificate is

```math
 hL\lambda_{\max}(C^*H^{-1}C)\ge16^{-d}e^{-r_d}.
 \tag{6}
```

Equivalently it is enough to exhibit one $`z\in\mathbb C^N`$ with

```math
 z^*Hz\le hL\,16^d e^{r_d}\,\|C^*z\|^2,
 \qquad C^*z\ne0.                                 \tag{7}
```

This follows either by the norm of $`H^{-1/2}C`$, or by applying
Cauchy--Schwarz to the one test form $`E^*z`$. No entrywise sign
assumption on $`C`$, $`G`$, or the binary theta coefficients is used.
Thus a modular identity proving a global Gram majorant is a genuine
route to (1), even if every individual auxiliary coefficient is positive
but the binary coefficients have phases.

**VD5 (the numerical one-coefficient target).** Put
$`M_1=\|a_1:Y\to\mathbb C\|^2`$. Equations (3)--(4) give

```math
 hL\|T\|^2\ge\frac4{LM_1}.
```

Consequently it suffices to prove, in the actual probability norm,

```math
 \boxed{M_1\le\frac{4\cdot16^d}{L}e^{r_d},\quad r_d=o(d).}
 \tag{8}
```

This is an upper bound for a global coefficient-functional norm, not a
lower bound for an individual central value or an entrywise-positive
Gram claim. It is enough to prove it on $`T(X)`$; proving it on a larger
space is stronger. No such upper bound is proved here.

## 3. Why a cusp-only certificate cannot meet this target

Let $`R_{\rm win}`$ take the actual product to its horizontal Fourier
terms with $`N\eta<5^d`$ in AW's disjoint principal cusp, with the exact
probability weights. It is a contraction on $`Y`$, and
$`\|R_{\rm win}T\xi\|^2=W_\xi`$.

**VD6.** Suppose a proposed coefficient certificate is obtained solely
from that window: $`E=D_0R_{\rm win}`$, where $`D_0`$ is a bounded map
on the window Hilbert space, and its certified majorant satisfies
$`H\succeq D_0D_0^*`$, $`H>0`$. Then

```math
 C^*H^{-1}C\preceq T^*R_{\rm win}^*R_{\rm win}T.    \tag{9}
```

The same contraction proof as VD4, applied to $`H^{-1/2}D_0`$, proves
(9). [AW8](all-binary-genus-covariance.md#11-the-exact-window-contribution-and-its-size) therefore implies

```math
 hL\lambda_{\max}(C^*H^{-1}C)
 \le (4\pi\cdot58.6)^{-d}e^{o(d)}
 =o(16^{-d}e^{-o(d)}).                             \tag{10}
```

This excludes only majorants justified entirely by this local window
norm. The same coefficient functional can have a substantially better
global Riesz norm because its values on different regions are related
by modularity; such an improvement would escape (9). In particular VD6
does not rule out (8), global Poincare-series estimates, other cusps, or
an interpolation certificate using the full modular quotient.

## 4. The precise positivity and interpolation interfaces

**VD7.** A pointwise-positive or entrywise-positive modular kernel does
not establish the matrix inequality $`G\preceq H`$. That inequality
requires $`z^*(H-G)z\ge0`$ for every complex $`z`$. Even the matrix
$`\begin{pmatrix}1&2\\2&1\end{pmatrix}`$, whose entries are all positive,
has a negative eigenvalue. A valid certificate may instead give a sum
of positive semidefinite matrices, a factorization $`H-G=Q^*Q`$, or a
proved positive-definite integral kernel. This is the necessary
replacement for scalar positivity in an all-binary coefficient problem.

**VD8.** Euclidean radial interpolation does not identify the protected
norm-one contribution. Under restriction of scalars, the squared
Euclidean radius is a trace of the quadratic norm, whereas AW's
separation uses its multiplicative field norm. For degree at least two,
non-torsion totally positive units have norm one and unbounded traces
along a sequence of powers. This follows from Dirichlet's unit theorem
and one real embedding of modulus greater than one. Thus the norm-one
unit orbit is not a bounded-radius sampling set. No transfer from a
radial zero set to the desired multiplicative filter is automatic.

**VD9.** A universal arithmetic replacement of Radchenko--Viazovska
sampling is itself false on the full Schwartz class: Radchenko--Stoller
Theorem 1 gives infinitely many nonzero finite Gaussian combinations
on $`\mathbb R^d`$, for every totally real field of degree $`d\ge2`$,
which are Fourier eigenfunctions of either sign and vanish on the
componentwise square root of the codifferent. Their Theorem 2 gives a
corresponding obstruction after the Hecke different-class-square
normalization. This is an application of those precise theorem
statements, not a proof of a no-go result for $`T(X)`$. A certificate for
our much smaller automorphic product space could still exist.

**VD10 (optimize modulo actual null relations).** Let $`Y_0=T(X)`$
inside $`Y`$, and let $`q\in Y`$ represent $`a_1`$ on $`Y`$. Its
minimum-norm representer on the actual image is
```math
 q_0=P_{Y_0}q,\qquad
 M_{1,0}=\|q_0\|^2
       =\inf_{n\in Y_0^\perp}\|q+n\|^2.            \tag{11}
```
Indeed, $`\langle y,q\rangle=\langle y,q_0\rangle`$ for $`y\in Y_0`$,
and orthogonal decomposition gives the final minimum. Thus it would
suffice to produce one actual annihilating correction $`n\in Y_0^\perp`$
whose corrected norm satisfies (8). This permits source-specific
interpolation after quotienting relations, without a frame theorem on
all Schwartz functions. The non-uniqueness functions of VD9 are not
automatically such annihilators: an actual map to this automorphic
Hilbert space, and its annihilation and norm identities, must be proved.

**VD11.** The remaining constructive task is therefore concrete: build
actual global coefficient tests and a degree-uniform matrix majorant
satisfying (6), or the stronger scalar bound (8). Romik's method suggests
searching for a modular transformation which expresses the residual
Gram kernel in a cone of positive semidefinite coefficient matrices,
with an explicit leading term and controlled tail. Neither such a
matrix identity nor its numerical budget is supplied by the cited
scalar inequalities. This note does not assert one exists.

## Primary sources and actual read scope

* Cohn--Kumar--Miller--Radchenko--Viazovska,
  [Universal optimality of the E8 and Leech lattices and interpolation
  formulas](https://arxiv.org/pdf/1902.05438v3), v3, 10 June 2022:
  Proposition 1.6 statement and its entire periodic Poisson proof were
  read, along with the statement of Theorem 1.9. Its LP step
  uses Fourier positivity and a squared exponential sum. The special
  interpolation theorem concerns radial Schwartz functions in dimensions
  eight and twenty-four. No full 100-page proof audit or uniform Hilbert
  Petersson Gram bound is claimed.
* Radchenko--Viazovska,
  [Fourier interpolation on the real line](https://arxiv.org/pdf/1701.00265),
  v2, 14 February 2020: the introduction, Theorem 1, Corollary 1, and
  Theorem 2 statements were read. Reconstruction in the even Schwartz
  class from square-root samples is not by itself a degree-uniform
  bound for our global coefficient Riesz vectors.
* Radchenko--Stoller,
  [Fourier non-uniqueness sets from totally real number fields](https://arxiv.org/pdf/2108.11828v3),
  v3, 8 June 2022: pages 1--4, including the entire setup and Theorems
  1--2 statements, were read. Only the exact non-uniqueness implication
  in VD9 is used; the external proof was not audited.
* Dan Romik,
  [On Viazovska's modular form inequalities](https://danromik.com/resources/papers/ineq.pdf),
  author version dated 23 March 2023: all six pages, including every
  proof, were read. The proof uses modular transformations, positive
  Fourier coefficients, parity extraction, and explicit estimates on
  the imaginary axis. It supplies a technique for constructing scalar
  sign certificates, not an applied bound on the matrix $`G`$.

## Written-proof review and scope

The author read the complete supporting proof VD1--11 at SHA-256
`6d590a0357e5a9f8835f7cd47407aa96354f907c693a5d13c2d5d3bb52fc60df`,
the [existing modular-positivity source audit](modular-positivity-period-source-audit.md)
and the complete current AC/AW and AB notes. The tensor reviewer
independently read and passed the complete written proof and actual
interfaces, and reopened the primary passages specified above. The
external read scopes remain statements/application where expressly
stated; no unperformed full-paper audit is implied.

The author and coordinating reviewer read the complete saved conversion
and checked all six local proof targets. The three-flow reviewer also
read and passed the complete underlying VD argument, reopening AC/AW,
AB and the exact Radchenko--Stoller theorem statements; that receipt
does not claim a repeated audit of the other external sources. Scoped
Markdown and repair-idempotence checks passed. This is a source-specific
sufficient criterion. No genus-mean lower bound, Salem gap, or formal
verification is claimed.
