# Weak cusp escape closes the low-weight theta channels

**Partial research (2026-11-30).** The weight-one harmonic theta
pairing is cuspidal. An elementary coefficient estimate then extends
the theta-channel norm control to compact trace weights $`k=1,2`$
in degree $`n=2d\ge10`$. Combined with the
[weight-zero vanishing](all-signature-theta-channel.md#5-exact-positive-shell-coefficient-in-every-covered-signature)
and [higher-weight estimate](all-signature-theta-norm.md), this
controls the norm of the exact eigenprojection at $`q(p-2)`$ in
every reciprocal signature in this degree range. No Cartan-period
bound, higher-rank spectral dominance or Mahler gap is asserted.

## 1. The weight-one harmonic pairing is cuspidal

Retain the [all-signature setup](all-signature-theta-channel.md#1-setup-and-the-geometric-kernel-identity):
signature $`(p,q)`$, $`p\ge q\ge1`$, $`p>3`$,
$`n=2d`$, $`k=d-q`$. For $`k=1`$ set
```math
 Z_v(u,z)=\overline\Theta_L(u+iv,z)-v^{q/2}e_0.
```
[AS7](all-signature-theta-channel.md#3-exact-scaling-of-the-null-contributions)
gives
$`\sup_{v\ge1,u}\|Z_v(u,\cdot)\|_{L^2(Y)}<\infty`$.
For every compact set $`C\subset Y`$, $`Z_v`$ tends uniformly
to zero on $`C`$ as $`v\to\infty`$, uniformly in $`u`$.
Indeed the positive majorants $`Q_z`$ on a compact lift have
a common lower bound $`c|x|^2`$ in fixed lattice coordinates,
and their nonzero-vector minimum is bounded below. A fixed positive
Gaussian theta envelope therefore bounds the nonzero sum by
$`C_Cv^{q/2}e^{-c_Cv}`$. Finite orthogonal averaging cannot
enlarge this bound. The same argument works on compact sets in
any finite arithmetic cover.

Thus $`Z_v`$ tends weakly to zero in
$`L^2(Y;\mathbb C[A_L])`$, uniformly in $`u`$.
Explicitly, for fixed $`\varphi\in L^2`$ and $`\epsilon>0`$
choose compact $`C`$ with
$`\|\varphi 1_{Y\setminus C}\|_2<\epsilon`$.
Cauchy--Schwarz on its complement gives a uniform
$`O(\epsilon)`$ bound, while the compact contribution tends
to zero. Taking the limit superior and then
$`\epsilon\to0`$ proves the claim.

If $`\Delta_G\varphi=q(p-2)\varphi`$, its mean is zero.
Hence the pairing $`H_\varphi`$ of
[AS8](all-signature-theta-channel.md#4-the-harmonic-lift-in-weights-zero-one-and-higher)
is precisely $`\langle Z_v,\varphi\rangle`$, and tends
uniformly to zero as $`v\to\infty`$. AS already proves that
$`H_\varphi`$ is holomorphic with a constant term allowed
in weight one. This limit makes that constant term zero.
The full vector Weil law transports the argument to every cusp
of a scalar finite-index realization. Therefore
```math
 H_\varphi\in S_1(\rho_L).
 \tag{LW1}
```
This includes the finite-discriminant averaged version. Together
with AS for $`k\ge2`$, all positive-weight harmonic theta
pairings are cusp forms. The $`k=0`$ conclusion remains
constant with zero positive-index coefficients.

## 2. A coefficient estimate valid in every positive weight

Let $`f\in S_k(\rho_L)`$, $`k\ge1`$, with ordinary
Petersson norm
```math
 \|f\|_{\rm Pet}^2
 =\int_{\mathcal F}\|f(\tau)\|^2v^k\,\frac{du\,dv}{v^2}.
```
The zero discriminant component has integral Fourier frequencies.
Write $`a_f(0,d)`$ for its coefficient at positive integer
$`d`$, and set $`a=4\pi d`$.

The full strip
$`\{-1/2\le u\le1/2,\ v\ge1\}`$ lies in the modular
fundamental domain. Fourier orthogonality and nonnegative Tonelli
imply
```math
 \|f\|_{\rm Pet}^2
 \ge |a_f(0,d)|^2\int_1^\infty v^{k-2}e^{-av}\,dv.
```
Since $`v^{k-2}\ge1/v`$ for $`v\ge1`$ and $`k\ge1`$,
the integral is at least
```math
 \frac{e^{-a}}a\,\mathbb E\frac1{1+X}
 \ge\frac{e^{-a}}{a+1},
```
where $`X`$ has the exponential distribution of rate $`a`$;
the last step is Jensen applied to the convex function
$`x\mapsto1/(1+x)`$. Thus
```math
 |a_f(0,d)|^2
 \le(4\pi d+1)e^{4\pi d}\|f\|_{\rm Pet}^2.
 \tag{LW2}
```
This uses no Poincare-series convergence, level bound, cusp-space
dimension or Kloosterman estimate. Let $`Q_{d,k}`$ be the
Riesz representative of this coefficient functional in
$`S_k(\rho_L)`$:
```math
 \langle f,Q_{d,k}\rangle_{\rm Pet}=a_f(0,d),
 \qquad
 \|Q_{d,k}\|_{\rm Pet}^2\le(4\pi d+1)e^{4\pi d}.
 \tag{LW3}
```
The cusp space is a Hilbert space, finite-dimensional here.
Its unitary discriminant automorphisms preserve the functional
because they fix $`e_0`$, so they fix $`Q_{d,k}`$.
The representative has the required central parity automatically,
including in odd weight one.

## 3. The adjoint bound does not need weight at least three

Assume $`d\ge5`$ and $`k=1`$ or $`2`$, with
$`q=d-k`$ and $`p=d+k`$. Then $`p>3`$, and the
genus-two theta convergence criterion
$`n-r_{\mathbb Q}\ge p>3`$ holds, where $`r_{\mathbb Q}`$
is the rational Witt index. The proof of
[AN1](all-signature-theta-norm.md#1-extending-the-adjoint-norm)
uses $`k\ge3`$ only through consequences that remain valid here:

- The positive Gaussian envelope and geometric derivative domains
  come from [AS4](all-signature-theta-channel.md#2-square-integrability-from-the-genus-two-convergence-criterion),
  independent of $`k\ge3`$.
- The target has eigenvalue $`q(p-2)`$, by the same kernel PDE
  and integration by parts against a source cusp form.
- The ordered-pair point stabilizers have orthogonal Levi dimension
  at least $`n-4\ge6`$, so the exact component cancellation
  is unchanged.
- The genus-two Eisenstein parameter $`d-3/2>3/2`$ is in
  absolute convergence, and the closed orbit vanishes by source
  cuspidality.
- The [finite Weil operator estimate MC9](finite-weil-operator-bound.md#3-the-finite-adelic-operator-integral)
  and [absolute real Gaussian integral MC10](finite-weil-operator-bound.md#4-the-real-gaussian-factor-in-salem-signature)
  depend on $`d`$, not the positive compact weight.
- The central normalization
  $`\theta(g_\tau)=v^{k/2}\Theta`$ and the
  [factor two in the classical adjoint norm](slow-theta-norm.md#3-doubling-and-the-source-measure)
  are unchanged.

No discrete-series matrix-coefficient improvement is used: weight
one is allowed because the source cusp representation is unitary
and the Schur bound uses only the absolute Weil coefficient.
Thus, with $`C_0=\zeta(2)\zeta(3)/\zeta(6)`$,
```math
 \|\mathcal Bf\|_2^2
 \le\frac{2^{4-d}\pi C_0}{d-2}
       D^{-1/2}n^{21}M(P)^{42}\|f\|_{\rm Pet}^2.
 \tag{LW4}
```
Here $`D=|\det B|`$ for the trace lattice, $`\mathcal B`$
is the classical antilinear adjoint, and the geometric norm uses
Haar probability. Both the norm and adjoint identity hold on the
full integral quotient after the invariant finite-vector descent.

## 4. The full low-weight eigenprojection

Let $`F_d=\sqrt d\,\nu C_d/\omega`$, with the raw shell
$`C_d`$ from [AS11](all-signature-theta-channel.md#5-exact-positive-shell-coefficient-in-every-covered-signature),
relative torsion order $`\omega`$ and
[normalized Cartan speed](relative-unit-logarithms.md#velocity-normalization-and-the-prime-root-test)
$`\nu`$. Let $`\Pi_\theta`$ project onto the Laplacian
eigenvalue $`q(p-2)`$. LW1, or AS for $`k=2`$, together
with AS11 and the adjoint identity now gives exactly
```math
 \Pi_\theta F_d
 =\frac{\sqrt d\,\nu}{2\omega}
       \left(\frac{2\pi}{d}\right)^{q/2}\mathcal BQ_{d,k}.
 \tag{LW5}
```
To verify this without a Poincare expansion, pair the right side
with every eigenvector $`\varphi`$. The adjoint identity yields
$`\langle H_\varphi,Q_{d,k}\rangle=a_\varphi(0,d)`$,
exactly the coefficient in AS11. The right side lies in that
eigenspace by LW4's domain argument. This proves equality of
the two Hilbert-space projections.

Combining LW3--LW5 yields
```math
 \|\Pi_\theta F_d\|_2^2
 \le
 \frac{2^{2-d}\pi C_0d\nu^2}{\omega^2(d-2)}
 \left(\frac{2\pi}{d}\right)^{d-k}
 D^{-1/2}n^{21}M(P)^{42}(4\pi d+1)e^{4\pi d}.
 \tag{LW6}
```
Using the [unconditional discriminant bound](null-free-shell.md#6-a-uniform-continuum-level-volume-in-every-signature)
$`D\ge21.8^{2d}e^{-70}`$ and regrouping powers gives
```math
 \boxed{\displaystyle
 \|\Pi_\theta F_d\|_2^2
 \le
 \frac{4\pi C_0e^{35}d\nu^2(4\pi d+1)}{\omega^2(d-2)}
 \left(\frac d{2\pi}\right)^k n^{21}M(P)^{42}
 \left(\frac{\pi e^{4\pi}}{21.8d}\right)^d.}
 \tag{LW7}
```
For $`k=1,2`$ and a fixed Mahler ceiling, this is a polynomial
in $`d`$ times $`(C/d)^d`$ with an absolute $`C`$, so
it decreases faster than any fixed exponential eventually. Its
constants are large but explicit. This is a uniform degree/signature
bound, not an assertion that the displayed sequence decreases at
every small $`d`$.

## Scope and written-proof review

For $`n\ge10`$, the exact harmonic theta channel is now covered
in every reciprocal signature: $`k=0`$ has zero positive-shell
projection; $`k=1,2`$ have LW7; $`k\ge3`$ has
[AN](all-signature-theta-norm.md). The missing analytic step remains
the singular Cartan period and, where applicable, the other spectral
channels.

The coordinating researcher wrote LW1--LW7. Two independent
reviewers read the actual proof; both mathematical reviews passed.
The primary theta, doubling, measure and discriminant dependencies
are the sources already checked in the linked AS, MC, GN and AN
proofs. The new steps are weak-$`L^2`$ cusp escape and the elementary
coefficient estimate. The coordinating researcher and an independent
reviewer also read the final saved file and navigation; both final
reviews passed. No numerical test, Lean check or Mahler gap is claimed.
