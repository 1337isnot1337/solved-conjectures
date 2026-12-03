# Spherical averaging gives the fixed-quotient exponent one

**Partial research (2026-11-30).** On the full integral Salem quotient
of degree $`2d\ge6`$, the same full-horospherical Gaussian satisfies
```math
 |\mu(P_R^NF_d)-I_d|\le \frac{C_{E,\mu}}R\quad(R>0).
```
The radial $`L^2`$ multiplier has the absolute bound
$`2\sqrt{2/\pi}/R`$. The constant $`C_{E,\mu}`$ also contains
a compact Sobolev trace constant and a graph norm of the shell;
neither is bounded uniformly here. This strengthens the exponent in
the [fixed-quotient full-shell estimate](full-shell-horospherical-transfer.md#7-extending-the-gaussian-estimate-to-the-full-shell).
It does not give a Salem gap or an all-signature shell estimate.

The geometric identity uses only A-invariance of the original
Cartan probability. The spectral input is the classical
Bergeron--Clozel theorem for congruence quotients of nontrialitarian
quadratic-form groups. No periodicity of an individual A-orbit
or closing-lemma return hypothesis is needed.

## 1. An exact geometric identity

Put $`m=2d-2\ge4`$, $`G=SO(m+1,1)^\circ`$, and
$`K=SO(m+1)`$. Use $`Q(\xi,\zeta,Y)=\xi^2-\zeta^2+|Y|^2`$,
$`X=\xi+\zeta`$, $`Z=\xi-\zeta`$, and the base point
$`o=(0,1,0)`$ of hyperbolic space. Let
```math
 u_S(X,Z,Y)=(X,Z-2S\cdot Y-|S|^2X,Y+SX),\qquad
 a_s(X,Z,Y)=(e^{-s}X,e^sZ,Y).
```
Let $`\mu`$ be any right-$`A`$-invariant probability on
$`\Gamma\backslash G`$, and $`f`$ a bounded right-$`K`$-invariant
Borel function. Write
```math
 \mathscr S_t f(x)=\int_K f(xka_t)\,dk.
 \tag{SP1}
```
The point $`ka_to`$, for uniform $`k`$, has
$`\zeta=\cosh t`$ and spatial vector
$`(\xi,Y)=\sinh t\,\omega`$, where $`\omega`$ is uniform on
$`S^m\subset\mathbb R^{m+1}`$. Its coordinate
$`X=\zeta+\xi`$ is strictly positive. Since
```math
 a_su_Yo=(e^{-s},-e^s(1+|Y|^2),Y)
 \quad\text{in }(X,Z,Y)\text{ coordinates},
```
choose $`s=-\log X`$. The norm equation gives exactly the stated
$`Z`$ coordinate, so $`ka_t=a_su_Yk'`$ for some $`k'\in K`$.
Right-$`K`$ invariance of $`f`$ and right-$`A`$ invariance of
$`\mu`$ therefore give
```math
 \mu(\mathscr S_t f)
 =\mathbb E_{\omega\in S^m}\mu\bigl(f(\,\cdot\,u_{\sinh t\,\omega_Y})\bigr).
 \tag{SP2}
```
The shift $`s`$ depends only on $`k,t`$, so invariance applies
before averaging in $`k`$. No $`N`$-invariance or periodicity
of individual $`A`$-orbits is assumed.

Let $`a=(R/\sqrt m)\chi_{m+1}`$, independent of $`\omega`$.
Then $`a\omega`$ is an isotropic Gaussian in $`\mathbb R^{m+1}`$
with coordinate variance $`R^2/m`$. Its $`m`$ transverse
coordinates have exactly the [full-root Gaussian law (FH5)](full-horospherical-dynamics.md#3-the-full-gaussian-retains-exactly-order-1r-l_-unit-mass).
Define the positive radial operator
```math
 \mathscr T_R f=\mathbb E_a\mathscr S_{\mathop{\mathrm{arsinh}}a}f.
 \tag{SP3}
```
Equations (SP2)--(SP3) prove
```math
 \boxed{\mu(P_R^Nf)=\mu(\mathscr T_Rf).}
 \tag{SP4}
```
The same equality holds for nonnegative Borel $`f`$ by Tonelli,
allowing infinite values. Thus it applies directly to the positive
shell $`F_d`$; the [full-shell Sobolev result (SQ11)](full-shell-horospherical-transfer.md#7-extending-the-gaussian-estimate-to-the-full-shell) establishes finiteness.
The radius law here is $`\chi_{m+1}`$, distinct from the
$`\chi_{m+2}`$ ball mixture in (CT5)--(CT7).

## 2. A dimension-independent spherical multiplier bound

Assume the nonconstant spherical spectrum of $`\Gamma\backslash G/K`$
is contained in $`[m-1,\infty)`$ for the positive Laplacian.
Set $`\rho=m/2`$. With $`z=\rho+i\lambda`$, the standard
spherical function is
```math
 \varphi_z(t)=\mathbb E_{\omega\in S^m}
       (\cosh t-\sinh t\,\omega_1)^{-z},
 \qquad \varphi_z=\varphi_{m-z}.
 \tag{SP5}
```
These formulas, including symmetry, are given in
[Björklund--Byléhn, Section 6.2, Lemmas 6.2--6.3](https://link.springer.com/article/10.1007/s00208-026-03349-0).
The Laplace eigenvalue is $`z(m-z)`$. The spectral-gap assumption
places every nonconstant complementary parameter in $`1\le z\le\rho`$;
principal parameters have real part $`\rho`$.

For real $`z`$, the integral in (SP5) is log-convex in $`z`$ by
Hölder. Symmetry makes its endpoint values at $`1,m-1`$ equal.
Consequently $`\varphi_z(t)\le\varphi_1(t)`$ for
$`z\in[1,m-1]`$. For principal parameters the absolute value is
at most $`\varphi_\rho(t)`$, hence also at most $`\varphi_1(t)`$.
For $`t>0`$,
```math
 |\varphi_z(t)|\le\varphi_1(t)
 \le\frac1{\sinh t}\mathbb E\frac1{1-\omega_1}
 =\frac{m-1}{m-2}\frac1{\sinh t}.
 \tag{SP6}
```
For the last equality, $`(1+\omega_1)/2`$ has the
$`\mathop{\mathrm{Beta}}(m/2,m/2)`$ law. This is where $`m>2`$
is used.

The spectral multiplier of $`\mathscr T_R`$ at $`z`$ is
$`\mathbb E_a\varphi_z(\mathop{\mathrm{arsinh}}a)`$.
Its absolute value is at most
```math
 \frac{m-1}{m-2}\mathbb E a^{-1}
 =\frac1R\frac{m-1}{m-2}\sqrt{\frac m2}
       \frac{\Gamma(m/2)}{\Gamma((m+1)/2)}
 \le\frac{2\sqrt{2/\pi}}R.
 \tag{SP7}
```
Indeed both factors decrease along even $`m\ge4`$; for the
gamma-ratio factor the ratio at $`m+2`$ to its value at $`m`$ is
$`\sqrt{m(m+2)}/(m+1)<1`$. At $`m=4`$ their product is
$`2\sqrt{2/\pi}`$.

The spherical spectral theorem now gives the exact uniform
operator estimate on right-$`K`$-invariant functions:
```math
 \boxed{\displaystyle
 \|\mathscr T_R f-m_X(f)\|_2
 \le\min\{1,2\sqrt{2/\pi}/R\}\,
             \|f-m_X(f)\|_2.}
 \tag{SP8}
```
The contraction by one also follows since this is an average
of probability operators.

## 3. Arithmetic input and the remaining period estimate

For the full integral stabilizer of the rational quadratic form,
the required gap is supplied by
[Bergeron--Clozel, arXiv:1004.1085v1, Theorem 1.2](https://arxiv.org/pdf/1004.1085),
published in [Inventiones 192 (2013)](https://doi.org/10.1007/s00222-012-0415-2).
Its hyperbolic dimension is $`h=m+1\ge5`$. The pure nonzero
eigenvalues $`j(h-1-j)`$ begin at $`h-2=m-1`$; the remaining
interval begins above that value. The group is defined by a
quadratic form and is not a trialitarian form. Take the full
integral group allowed in the Salem construction. More precisely,
for $`\Lambda=O_E`$ put
```math
 K_f=\mathop{\mathrm{Stab}}_{SO(Q)(\mathbb A_f)}
                (\Lambda\otimes\widehat{\mathbb Z}),\qquad
 \Gamma=SO(Q)(\mathbb Q)\cap K_f\cap G^\circ.
```
This is the connected-real-component lattice at the full integral
congruence level. In a $`\mathbb Z`$-basis of $`\Lambda`$, a
principal congruence subgroup of level at least three provides a
torsion-free congruence cover. Pullback embeds the orbifold's
scalar $`L^2`$ spectrum into that cover, so the theorem gives the
same gap on the original quotient. The Cartan probability stays
there; it is not replaced by a powered orbit.

The gap is not asserted for arbitrary finite-index subgroups.
The operator statement (SP8) itself only uses its explicit
spectral-gap hypothesis.

## 4. A fixed-quotient trace bound gives the exact exponent one

Let $`Y=\Gamma\backslash G/K`$, with Haar probability and positive
Laplacian $`\Delta`$. Push $`\mu`$ to its compact support in $`Y`$.
Choose an integer $`k`$ with $`2k>\dim(Y)/2`$. Local elliptic
regularity on finitely many relatively compact charts covering that
support, followed by the ordinary Sobolev embedding theorem, gives
```math
 |\mu(h)|\le \sup_{\mathop{\mathrm{supp}}\mu}|h|
       \le B_{E,\mu,k}\|(1+\Delta)^k h\|_2
 \quad\bigl(h\in\mathop{\mathrm{Dom}}(1+\Delta)^k\bigr).
 \tag{SP9}
```
For orbifolds use finite local covers, or a torsion-free finite
cover for this estimate. No uniform bound on $`B_{E,\mu,k}`$ is
asserted. In particular, probability normalization alone does not
permit replacing $`B_{E,\mu,k}`$ by one.

The radial operators $`\mathscr T_R`$ commute with $`\Delta`$.
The shell $`F_d`$ is right-$`K`$-invariant because $`K`$ fixes
the negative coordinate used in its Gaussian.
Apply (SP8) to $`(1+\Delta)^k(F_d-I_d)`$. This function belongs
to $`L^2`$ by [the shell derivative and approximation bounds (SQ6)--(SQ9)](full-shell-horospherical-transfer.md#5-all-fixed-right-derivatives-have-the-same-growth), since $`\Delta^j`$ is
a fixed polynomial in the right Lie derivatives on right-$`K`$
invariant functions. To see the graph-domain statement directly,
average the compact approximants in (SQ9) over right $`K`$.
Compact averaging preserves their convergence in each fixed
ordinary Lie-derivative Sobolev norm and gives compact,
right-$`K`$-invariant approximants. Closedness of $`\Delta^k`$
therefore puts $`F_d`$ in the stated domain. The centered
function has mean zero; equivalently, spectral projection onto
constants commutes with $`1+\Delta`$. Hence
```math
 \boxed{\displaystyle
 |\mu(P_R^N F_d)-I_d|
 \le\frac{2\sqrt{2/\pi}}R\,
 B_{E,\mu,k}\|(1+\Delta)^k(F_d-I_d)\|_2.
 }
 \tag{SP10}
```

For precision, the positive integral in (SP3) and its $`L^2`$
spectral realization agree on this shell at every point. On a
compact set of starting frames the lattice minimum is bounded
below. After applying $`ka_t`$ it is at least a fixed multiple
of $`e^{-t}`$. Elementary lattice-point packing bounds the full
theta majorant by $`C e^{nt}`$. The differentiated summands have
the same bound up to a further fixed power of $`e^t`$.
Since $`e^{\mathop{\mathrm{arsinh}}a}\le1+2a`$ and the radius
law has a Gaussian tail, these are integrable majorants for all
fixed derivatives. Thus the pointwise integral is smooth, agrees
almost everywhere with its spectral realization, and agrees
everywhere with the resulting continuous representative. This
justifies applying (SP9) to the actual mean in (SP4).

The radial spectral multiplier has a dimension-independent
$`1/R`$ bound, and the compact trace estimate preserves that
exponent. The remaining loss is the size of
$`B_{E,\mu,k}\|(1+\Delta)^k(F_d-I_d)\|_2`$. Establishing a
degree-uniform bound for this product (or a sharper period estimate
using the shell's structure) would supply the missing error term.

## 5. Written-proof review

On 2026-11-30 two independent researchers read the actual
(SP1)--(SP10) proof and the primary spherical-function and
Bergeron--Clozel statements. Both mathematical and source reviews
passed, including the exact Gaussian radius, multiplier constant,
full integral congruence choice, and compact Sobolev trace step.
The graph-domain clarification uses compact averaging of the
already reviewed shell approximants.

On the same date the coordinating researcher and an independent
reviewer read the final integrated proof, its dependency links and
the campaign README summary. Both final actual-file and navigation
reviews passed; the scoped Markdown check also passed.
No numerical test or Lean verification is claimed. The trace
constant and shell graph norm remain nonuniform, so the proof
does not establish the degree-uniform error required for a gap.
