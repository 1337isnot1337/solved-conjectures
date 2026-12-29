# Holomorphic cusp lift of the slow Salem eigenspace

**Partial research (2026-11-30).** The slow Salem eigenspace has a
holomorphic cusp theta lift of weight $`d-1`$. The norm-$`d`$ shell
coefficient is exactly $`\sqrt{2\pi}/(2\omega)`$ times its
Fourier coefficient of index $`d`$, with no exponential normalization
loss. The proof uses the [theta kernel, pairing and cusp-decay
estimates (TP1--TP19)](slow-theta-kernel.md). It gives no uniform
coefficient or Cartan-period bound and no Mahler gap.

## 1. Inputs and conventions

Let $`L`$ have signature $`(2d-1,1)`$, with $`d\ge3`$, and put
$`m=2d-2`$, $`k=d-1\ge2`$. Use the finite-discriminant average
$`\overline\Theta_L`$ of TP9 and probability Haar on
$`Y=\Gamma\backslash SO(2d-1,1)^\circ/K`$.
For $`\Delta_z\varphi=(2d-3)\varphi`$ with
$`\varphi\in L^2(Y)`$, TP14--TP15 define
```math
 H_\varphi(\tau)=\int_Y\overline\Theta_L(\tau,z)
                              \overline{\varphi(z)}\,dm(z),
 \qquad \Delta_kH_\varphi=0.
 \tag{HL1}
```
This is a weight-$`k`$ modular function for the unitary Weil
representation $`\rho_L`$. Self-adjointness and positive eigenvalue
give $`\int_Y\varphi\,dm=0`$.

The additional cusp input [TP17](slow-theta-kernel.md#7-decay-after-removing-the-zero-vector) is the actual $`L^2(Y)`$ bound
```math
 \|\overline\Theta_L(u+iv,\cdot)-\sqrt v\,e_0\|_2
       \le C_L v^{-(m-2)/4}\qquad(v\ge1),
 \tag{HL2}
```
uniformly in $`u`$. It follows that
```math
 \|H_\varphi(u+iv)\|
       \le C_L\|\varphi\|_2 v^{-(k-1)/2}.
 \tag{HL3}
```
All constants here are allowed to depend on the lattice.
The modular transformation law gives the same bound after
slashing at any rational modular cusp.

Every fixed modular derivative has polynomial growth as well.
Indeed for $`v\ge1`$ the absolute differentiated theta summand
is bounded by $`C\sqrt v\exp(-b Q_z(x))`$ for fixed $`b>0`$:
derivatives insert powers of $`Q(x),Q_z(x)`$ and inverse powers
of $`v`$, with $`|Q(x)|\le Q_z(x)`$. Absorb these powers in
the Gaussian, and use the already proved square-integrability
of the corresponding positive theta envelope. Thus each fixed
derivative of $`H_\varphi`$ is $`O_{L,\varphi}(\sqrt v)`$.

## 2. Harmonicity and decay force holomorphic cuspidality

For a vector-valued weight-$`k`$ function define componentwise
```math
 \xi_k H=2iv^k\overline{\partial_{\bar\tau}H}.
 \tag{HL4}
```
The differential identity $`\Delta_k=-\xi_{2-k}\xi_k`$ and
the modular chain rule show that
$`G=\xi_kH_\varphi`$ is holomorphic of weight $`2-k`$ for
the conjugate (equivalently dual) Weil representation.
These conventions agree with
[Bruinier--Funke, Proposition 3.2, arXiv v4](https://arxiv.org/pdf/math/0212286).
The derivative bound above gives polynomial cusp growth for
$`G`$. Since $`\rho_L(T)`$ has finite order, its holomorphic
Fourier expansion at a cusp has bounded-denominator exponents.
Polynomial growth excludes every negative exponent. Thus
$`G`$ is holomorphic at every cusp.

If $`k>2`$, such a form vanishes. Here is a direct argument
that also handles the vector representation. Set $`w=2-k<0`$.
The continuous norm $`v^{w/2}\|G(\tau)\|`$ is modular
invariant, tends to zero at the cusps, and hence, if nonzero,
has a positive interior maximum. Near that maximum,
```math
 (\partial_u^2+\partial_v^2)
       \log\bigl(v^{w/2}\|G\|\bigr)
 \ge -\frac{w}{2v^2}>0,
```
because the logarithm of the norm of a nonzero holomorphic
vector is subharmonic. This contradicts an interior maximum.
Consequently $`G=0`$ and $`H_\varphi`$ is holomorphic.

If $`k=2`$, the same maximum principle in weight zero shows
that $`G`$ is a constant vector $`a`$. More explicitly,
$`\|G\|^2`$ is subharmonic, continuous on the compactified
modular curve, and attains its maximum; its Laplacian is the
sum of squares of the component derivatives, so those all
vanish. The modular law then makes $`a`$ invariant under
$`\overline{\rho_L}`$.

Form the scalar weight-two function
```math
 h(\tau)=\sum_{\gamma\in D} a_\gamma
                         H_{\varphi,\gamma}(\tau).
```
The contraction is invariant because $`\overline a`$ is
$`\rho_L`$-invariant. We have
```math
 \xi_2h=\|a\|^2,\qquad
 \partial_{\bar\tau}h=\frac{i\|a\|^2}{2v^2},\qquad
 d(h\,d\tau)=-\|a\|^2\frac{du\wedge dv}{v^2}.
 \tag{HL5}
```
Integrate over a standard modular fundamental domain cut off
at height $`T`$. The paired boundary pieces cancel because
$`h\,d\tau`$ is invariant. The remaining horizontal boundary
integral tends to zero by HL3, which here gives
$`h=O(T^{-1/2})`$. Stokes' theorem and the positive finite
hyperbolic area give $`a=0`$. The argument can equivalently
be performed on a torsion-free finite cover, with the same
decay at its finitely many cusps.

Thus for every $`k\ge2`$, $`H_\varphi`$ is holomorphic.
Its polynomial decay HL3 excludes both negative exponents
and constant terms in every cusp expansion. Therefore
```math
 \boxed{H_\varphi\in S_{d-1}(\rho_L).}
 \tag{HL6}
```
This is membership in a cusp-form space, with zero lift allowed.
It does not imply that this cusp-form space or the lift vanishes.

## 3. The exact shell coefficient

Write the zero discriminant component as
```math
 H_{\varphi,0}(\tau)=\sum_{n\ge1}a_\varphi(n)e^{2\pi in\tau}.
```
TP16 at $`v_0=d/(2\pi)`$ now gives
```math
 \begin{aligned}
 \langle F_d,\varphi\rangle_{L^2(Y)}
 &=\frac{\sqrt{2\pi}}{2\omega}e^{d^2}
                              a_\varphi(d)e^{-2\pi d v_0}
 \\ &=\frac{\sqrt{2\pi}}{2\omega}a_\varphi(d).
 \end{aligned}
 \tag{HL7}
```
The factor $`e^{d^2}`$ cancels exactly. No exponential shell
normalization remains in this identity. The inner product is
linear in its first argument; the lift and its coefficient are
antilinear in $`\varphi`$, consistent with HL7.

In particular the slow projection $`\Pi_1F_d`$ is characterized
by the Fourier-index-$`d`$ functional on these cusp lifts.
Its [Cartan period](slow-spherical-channel.md#4-what-is-now-an-arithmetic-period-coefficient)
$`\mu(\Pi_1F_d)`$ remains to be bounded,
as does the faster spectral remainder. This calculation has
signature $`(2d-1,1)`$ throughout; it is not an all-signature
Mahler transfer theorem.

## Review status

The coordinating researcher wrote HL1--HL7, and two independent
reviewers read the actual proof and the Bruinier--Funke v4 source;
both mathematical and source reviews passed. The coordinating
researcher and an independent reviewer also read the integrated
file; both final reviews passed. No uniform bound, Mahler gap,
numerical verification, or Lean check is claimed.
