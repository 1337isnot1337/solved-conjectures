# The local holomorphic branching coefficient for the ternary curve

This note computes the local Gaussian coefficient for a
holomorphic scalar source, such as the
[positive-auxiliary source](positive-auxiliary-holomorphic-source.md#2-a-bounded-inverse-on-holomorphic-cusp-spaces).
Its squared overlap has an explicit Gamma quotient. Every fixed
curve Sobolev weight costs only a polynomial in the degree in
this local coefficient.

The result concerns a specified unitary tensor block. It does not
bound its global automorphic coefficients or the arithmetic curve
restriction norm. The
[exact auxiliary source](positive-auxiliary-theta-contraction.md#5-the-adjoint-source-and-exact-cartan-observable)
is generally nonholomorphic, so its replacement by this
holomorphic projection is not asserted.

## 1. Primary curvature and modular Casimir conventions

Use the
[curvature-minus-one primary ternary plane](primitive-ternary-period.md#3-metric-normalization-on-the-primary-axis).
Its positive Laplacian has spectral parameter $`\lambda\ge0`$.
For the Gaussian theta kernel, the saved
[single-summand boost differentiation](all-signature-theta-channel.md#1-setup-and-the-geometric-kernel-identity)
gives

```math
 \Delta_{\mathrm{geom}}\Theta
          =4\Delta_\epsilon\Theta+q(p-2)\Theta.
 \tag{HB1}
```

This is the algebraic single-vector computation, which applies
also in signatures $`(2,1)`$ and $`(1,2)`$. The cited global
lattice theorem has even-rank and $`p>3`$ hypotheses; none
of its global spectral or integrability conclusions is imported
here. The $`(1,2)`$ curvature convention follows by sign-duality
from $`(2,1)`$, with the same orthonormal boost metric.

The two choices of primary quadratic form give

```math
 \begin{aligned}
 \epsilon=\tfrac12 &: (p,q)=(2,1),\qquad q(p-2)=0,
 \\ \epsilon=-\tfrac12 &: (p,q)=(1,2),\qquad q(p-2)=-2.
 \end{aligned}
```

Thus the modular Laplacian parameter at Gaussian weight
$`\epsilon`$ is

```math
 \delta_0=
 \begin{cases}
 \lambda/4,&\epsilon=\tfrac12,
 \\ (\lambda+2)/4,&\epsilon=-\tfrac12.
 \end{cases}
 \tag{HB2}
```

Changing the sign of the ternary form changes the modular
weight and additive Casimir shift in this way; it does not
rescale the curvature or $`\lambda`$.

Use the unitary form of the standard Maass lowering operator,
obtained from $`L_w=-2iv^2\partial_{\bar\tau}`$ by conjugating
with $`v^{w/2}`$. Lowering changes weight $`w`$ to $`w-2`$.
Its squared norm at weight $`w`$ is the scalar of
$`\Delta_w`$. The saved
[lowering-adjoint convention](theta-second-channel-vanishing.md#2-ordinary-petersson-domains-and-modular-lowering)
and [iterated commutator](iterated-theta-lowering.md#1-spectral-parameters-and-the-lowering-ladder)
give

```math
                         \delta_{w-2}=\delta_w-(w-2).
```

Starting at $`w=\epsilon`$ and lowering $`n`$ times yields

```math
 w_n=\epsilon-2n,\qquad
 \delta_n=\delta_0+n(n+1-\epsilon),\qquad n\ge0.
 \tag{HB3}
```

Equivalently, for both choices of sign,

```math
       \delta_w-\frac{w(w-2)}4=\frac{\lambda}4+\frac3{16}.
```

This checks the sign and the factor four in HB1.

Take a unit vector $`v_0`$ of weight $`\epsilon`$ in a
unitary primary representation $`\pi`$, with its negative
weight chain governed by HB2--HB3. Normalize successive
nonzero vectors $`v_n`$ so that

```math
 L v_n=a_n v_{n+1},\qquad
 a_n=\sqrt{\delta_0+n(n+1-\epsilon)}.
 \tag{HB4}
```

The only zero $`a_n`$ in the stated range is $`a_0=0`$
when $`\epsilon=1/2`$ and $`\lambda=0`$. This endpoint
is the terminating holomorphic chain. No global theta lift
or automorphic norm is required to state HB4.

## 2. The compact-place lowest vector

At each of the $`d-1`$ nonprimary real places of $`F`$,
the ternary form is positive definite. Its Gaussian generates
the holomorphic oscillator representation of lowest weight
$`3/2`$. For the diagonal real metaplectic action, the tensor
of these lowest vectors generates the unitary lowest-weight
representation $`D_M`$, where

```math
                              M=\frac{3(d-1)}2.
 \tag{HB5}
```

This does not require a tensor-product classification: the
tensor vector is annihilated by the sum of lowering operators,
has weight $`M`$, and its successive raising norms are
$`n!(M)_n`$. Its cyclic unitary module is $`D_M`$.

Write $`e_n`$ for its orthonormal weight-$`M+2n`$ basis:

```math
 L e_n=\sqrt{n(M+n-1)}\,e_{n-1},\qquad L e_0=0.
```

The full Gaussian tensor $`v_0\otimes e_0`$ has weight
$`K=M+\epsilon`$. Assume $`K>1`$; this is automatic
in the degree-at-least-ten applications. The positive
auxiliary source has $`\epsilon=1/2`$ and $`K=3d/2-1`$.
The original negative auxiliary has $`\epsilon=-1/2`$
and $`K=3d/2-2`$, but its exact auxiliary source is not
thereby made holomorphic.

## 3. The lowest-vector recurrence

A diagonal weight-$`K`$ vector in this tensor block has
the form

```math
                         w=\sum_{n\ge0}c_n v_n\otimes e_n.
```

There are no other weights from $`D_M`$ that contribute:
its $`n`$th weight forces the primary weight
$`\epsilon-2n`$. The diagonal lowering operator is
$`L\otimes1+1\otimes L`$. Its coefficient at
$`v_{n+1}\otimes e_n`$ is

```math
                    c_n a_n+c_{n+1}\sqrt{(n+1)(M+n)}.
```

Its nullspace therefore satisfies

```math
 c_{n+1}=-\frac{a_n c_n}{\sqrt{(n+1)(M+n)}},
 \qquad
 |c_n|^2=|c_0|^2\frac{(r_1)_n(r_2)_n}{n!(M)_n},
 \tag{HB6}
```

where

```math
 \begin{aligned}
 r_1+r_2&=1-\epsilon,\qquad r_1r_2=\delta_0,
 \\ r_{1,2}&=\frac{1-\epsilon}2
                     \mathbin{\pm}\frac12\sqrt{\frac14-\lambda}.
 \end{aligned}
 \tag{HB7}
```

For $`\lambda>1/4`$ the roots are conjugate; for
$`0\le\lambda\le1/4`$ both are real and nonnegative.
Every coefficient product in HB6 is nonnegative, as required
by the squared-norm recurrence.

Since $`M-r_1-r_2=K-1>0`$, Gauss summation gives

```math
 S:=\sum_{n\ge0}\frac{(r_1)_n(r_2)_n}{n!(M)_n}
   =\frac{\Gamma(M)\Gamma(K-1)}
          {\Gamma(M-r_1)\Gamma(M-r_2)}.
 \tag{HB8}
```

To verify it here, expand $`(1-t)^{-r_1}`$ in the beta
integral for $`{}_2F_1(r_1,r_2;M;z)`$ and let $`z`$
increase to one. The resulting expression is

```math
 \frac{\Gamma(M)}{\Gamma(r_2)\Gamma(M-r_2)}
 \int_0^1t^{r_2-1}(1-t)^{M-r_1-r_2-1}\,dt.
```

The required positive real parts hold, including for
conjugate roots, and absolute convergence follows from
$`K-1>0`$. The sole zero-root endpoint follows by
continuity or directly from the terminating recurrence.

Consequently the normalized holomorphic lowest vector has
squared overlap with the Gaussian tensor

```math
 \mathcal A_{M,\epsilon}(\lambda)
 :=|\langle v_0\otimes e_0,w_{\mathrm{normalized}}\rangle|^2
 =\frac{\Gamma(M-r_1)\Gamma(M-r_2)}
             {\Gamma(M)\Gamma(K-1)}.
 \tag{HB9}
```

This lies in $`(0,1]`$. The convention for which inner-product
slot is linear does not affect the squared overlap.

## 4. The lowering and raising graph domains

Norm convergence alone does not justify applying an unbounded
lowering operator term by term. The recurrence supplies the
needed graph-domain statement.

From HB6, $`|c_n|^2=O(n^{-K})`$, with constants depending
on the fixed representation. Choose finite-support cutoffs
$`\chi_N(n)`$ equal to one for $`n\le N`$, zero for
$`n\ge2N`$, and with first differences at most $`C/N`$.
Lowering the cutoff sum leaves only

```math
                    (\chi_N(n)-\chi_N(n+1))c_n a_n.
```

Its squared norm is at most

```math
 \frac C{N^2}\sum_{N\le n\le2N}n^2|c_n|^2
                    =O(N^{1-K})\longrightarrow0.
 \tag{HB10}
```

Sample the cutoffs from one fixed smooth function, so every
$`r`$th finite difference is $`O_r(N^{-r})`$. Iterating
the recurrence shows that the $`r`$th lowering of the cutoff
sum has coefficients equal, up to sign, to $`c_n`$ times
an $`r`$th finite difference and a product of $`r`$
successive $`a_n`$'s. Its squared norm is again
$`O_r(N^{1-K})`$ for every fixed $`r`$.

The cutoffs also converge in Hilbert norm. Closedness gives
$`L^r w=0`$ for every $`r\ge1`$. Normal ordering
$`(R^*)^rR^r`$ with the unitary Lie algebra commutators
expresses its quadratic form on a weight-$`K`$ vector in
terms of the lowering norms of orders zero through $`r`$.
Apply the identity to differences of cutoff sums: their raised
vectors are Cauchy in every fixed raising graph norm. At the
limit all positive lowering terms vanish, and the remaining
term is $`r!(K)_r\|w\|^2`$.

Thus $`w`$ belongs to every required graph domain, with
successive raising norms $`n!(K)_n`$. Its closed cyclic
subrepresentation is the unitary holomorphic lowest-weight
module $`D_K`$. Its lowest vector is unique in this block,
since HB6 determines every coefficient from $`c_0`$.

HB9 is therefore the squared norm of the orthogonal projection
of $`v_0\otimes e_0`$ onto this holomorphic summand. No
automorphic realization constant has been set to one.

## 5. Polynomial cost for fixed curve derivatives

The first two terms of HB8 imply

```math
 S\ge1+\frac{\delta_0}M,\qquad
 \mathcal A_{M,\epsilon}(\lambda)
                    \le\frac M{M+\delta_0}.
 \tag{HB11}
```

Since $`\delta_0\ge\lambda/4`$, for $`M\ge1/4`$
this gives

```math
                  (1+\lambda)\mathcal A_{M,\epsilon}(\lambda)
                        \le4M=6(d-1).
 \tag{HB12}
```

Indeed $`1+\lambda\le4M+4\delta_0`$. More generally,
the $`n=r`$ term of HB8 and $`\delta_n\ge\delta_0`$
give

```math
 \mathcal A_{M,\epsilon}(\lambda)
                      \le\frac{r!(M)_r}{\delta_0^r}
```

when $`\delta_0>0`$. Combining this with
$`\mathcal A_{M,\epsilon}\le1`$ yields, for each fixed
integer $`r\ge1`$,

```math
 (1+\lambda)^r\mathcal A_{M,\epsilon}(\lambda)
       \le2^{r-1}\bigl[1+4^r r!(M)_r\bigr].
 \tag{HB13}
```

The zero endpoint also obeys this inequality. These are
polynomial bounds in $`d`$ for every fixed derivative
order; constants for orders growing with $`d`$ are not
claimed. The Gamma quotient also exhibits exponential
suppression for large $`\sqrt\lambda`$ at fixed $`M`$,
but that asymptotic is not needed for HB12.

## 6. Scope of the local calculation

The calculation isolates the local Gaussian overlap when a
holomorphic diagonal $`D_K`$ source is paired with the
primary curve spectrum and the $`d-1`$ compact-place Gaussian
vectors. It does not force a single curve Laplace eigenvalue:
each compatible $`\lambda\ge0`$ has its own coefficient.

An arithmetic curve-norm estimate still requires the automorphic
spectral maps, their normalization and multiplicities, the finite
source vectors, and the marked Haar measure. The full positive
spectral sum retains these global coefficients; HB12 does not
bound that sum.

For the positive holomorphic source, only the specified original
harmonic theta projection is preserved after restriction.
Its other restricted channels remain. For the exact auxiliary
identity, $`\mathcal J_Af`$ is real-analytic and generally
nonholomorphic, so projection onto this $`D_K`$ summand
is not an identity for that source.

The [continuous-spectrum continuation](continuous-ternary-branching.md)
uses the classical continuous dual Hahn decomposition and a
first-row lowering estimate to control the entire local
Gaussian resolvent with polynomial degree cost. Its local
Hilbert-space bound still requires the global arithmetic
spectral map before it can be applied to the exact source.

## Written-proof review

The coordinating and five-flow researchers read the complete
actual HB1--HB13 proof and independently passed its mathematics.
Both reread the saved single-vector boost identity and
lowering-adjoint conventions. The rank-three algebraic identity
is explicitly separated from the global all-signature lattice
theorem, and the graph domains and local-only scope were checked.
The beta integral, recurrence and norm estimates are proved here.

The coordinating and five-flow researchers then read the complete
saved proof and both navigation changes. Both final mathematical
and navigation reviews passed on the saved files.
No numerical tests or Lean verification are claimed.
