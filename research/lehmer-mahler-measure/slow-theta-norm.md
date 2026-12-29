# A uniform norm bound for the slow theta projection

**Partial research (2026-11-30).** For Salem trace lattices in degree
$`n=2d\ge8`$, the slow shell projection has a uniform squared-$`L^2`$ upper
bound: an explicit polynomial in degree and Mahler measure times
$`(2\pi e/21.8)^d`$. This is a bound for its Haar-probability norm.
The singular Cartan-period functional remains uncontrolled.

The proof combines the [finite Weil operator estimate](finite-weil-operator-bound.md),
convergent genus-two doubling, component-character cancellation and a
single Poincare coefficient estimate. All classical, adelic and
finite-vector normalization factors are retained. The argument does
not assume that the adjoint theta lift is cuspidal.

## 1. The classical adjoint and its domain

Use the saved Salem setup, $`n=2d\ge8`$, signature $`(n-1,1)`$,
$`k=d-1\ge3`$, $`L=\mathcal O_E`$, $`D=|\det B|`$, and probability
Haar on a connected real arithmetic quotient $`Y`$.
Initially work on the finite discriminant-kernel cover.
The Petersson measure is the ordinary, unnormalized measure
$`v^k\,du\,dv/v^2`$ on the usual modular fundamental domain.
For $`f\in S_k(\rho_L)`$ set
```math
 \mathcal B f(z)=
 \int_{SL_2(\mathbb Z)\backslash\mathbb H}
       \langle\Theta_L(\tau,z),f(\tau)\rangle
                                      v^k\,\frac{du\,dv}{v^2}.
 \tag{GN1}
```
Hermitian products are linear in their first argument, so
$`\mathcal B`$ is antilinear.

The integral converges absolutely. On the modular fundamental
domain $`v\ge\sqrt3/2`$, each geometric derivative of theta is
bounded by a polynomial in $`v`$ times a fixed positive Gaussian
theta envelope on $`L^\vee`$. Cusp forms have exponential decay
at infinity. The [rational-cusp argument](full-shell-horospherical-transfer.md#4-theta-growth-in-a-rational-witt-cusp) bounds the envelope
by $`O(e^t)`$, with orthogonal cusp measure $`e^{-(n-2)t}`$.
Thus $`\mathcal Bf`$, with every fixed geometric derivative,
is in $`L^2(Y)`$. The [compact-cutoff argument](full-shell-horospherical-transfer.md#6-positive-compact-cutoffs-converge-in-every-such-norm) places it
in the graph domain of the geometric Laplacian.

The [kernel PDE](slow-theta-kernel.md#3-the-exact-single-vector-calculation) and integration by parts against the holomorphic
cusp form give
```math
 \Delta_z\mathcal B f=(n-3)\mathcal B f.
 \tag{GN2}
```
There is no modular boundary term: the cusp form decays
exponentially, and paired finite edges cancel. If $`H_\varphi`$
is the [slow cusp lift](slow-theta-cusp-lift.md), Fubini gives the exact adjoint identity
```math
 \langle\mathcal Bf,\varphi\rangle_Y
       =\langle H_\varphi,f\rangle_{\rm Pet}.
 \tag{GN3}
```

## 2. The doubled kernel is the same on every component

At discriminant-kernel level, each product of two theta components
is an absolutely convergent sum over ordered rational pairs
$`\xi=(x,y)`$. Its absolute orthogonal integral is finite by
the genus-two criterion $`n-r_{\mathbb Q}>3`$; here
$`r_{\mathbb Q}=1`$. The finite-level component characters are
exactly those in the [determinant/spinor-kernel argument](orthogonal-haar-mean.md#4-characters-of-the-real-genus-components).

Every nontrivial such character has zero integral against this
doubled kernel. To see this, unfold each ordered-pair orbit.
For a nondegenerate span of rank at most two, its pointwise
stabilizer contains the orthogonal group of a complement of
dimension at least $`n-2\ge6`$. If the rank-two span is degenerate,
its radical is one-dimensional, since the real Witt index is one.
Split off a rational hyperbolic plane containing that radical,
and the remaining nondegenerate vector in the span. The pointwise
stabilizer has Levi factor $`O(W)`$, $`\dim W=n-3\ge5`$,
and a unipotent radical. A totally isotropic rank-two span
does not occur. For a rank-one null span the Levi factor has
dimension $`n-2`$; the zero pair is handled by character
orthogonality on the whole orthogonal group.

At every finite prime each displayed nondegenerate complement
of dimension at least five is isotropic, and its orthogonal
group has full determinant/spinor image. Hence any nontrivial
component character remains nontrivial on the adelic stabilizer.
That stabilizer has finite-volume adelic quotient: its Levi
factor is orthogonal and its unipotent quotient has finite
volume. Its character integral is zero. Absolute convergence
permits orbitwise unfolding and summation.

It follows by finite Fourier inversion that
```math
 \int_{Y_c}\Theta_\mu(\tau_1,z)
                      \overline{\Theta_\nu(\tau_2,z)}\,dm_c(z)
 =
 \int_{[O(V)]}\Theta_\mu(\tau_1,h)
                      \overline{\Theta_\nu(\tau_2,h)}\,dh
 \tag{GN4}
```
for every component, with conditional probability on the left
and total orthogonal volume one on the right. The argument is
unchanged on further finite levels. Right invariance of the
real Gaussian under the full compact orthogonal stabilizer
handles the real connected components.
Thus no genus-class number multiplies the adjoint norm.

## 3. Doubling and the source measure

The convergent genus-two Siegel--Weil identity, in probability
orthogonal measure, identifies the doubled theta kernel with
the genus-two Eisenstein series at $`s_0=d-3/2`$.
Here $`d\ge4`$, so that Eisenstein series is also absolutely
convergent. The open-orbit unfolding against two cusp forms
leaves convolution by the Weil matrix-coefficient kernel
```math
 M_\infty(g_\infty)M_f(g_f),\qquad
 M_\infty(g)=
 \langle\omega_\infty(g)\varphi_\infty,\varphi_\infty\rangle,
 \quad \varphi_\infty=e^{-2\pi Q_0}.
 \tag{GN5}
```
The finite matrix is exactly [MC2](finite-weil-operator-bound.md#1-local-setup-and-an-exact-compression), tensoring all coset indicators.
The other orbit has a unipotent constant term of a source cusp
form and vanishes. In the open orbit, the section's value is
the Weil inner product in GN5: the partial Fourier transform
in the doubling polarization gives
$`\int(\omega(g)\varphi_\mu)(x)\overline{\varphi_\nu(x)}\,dx`$.
The self-dual measures fix its normalization. Possible local
unit Weil scalars have product one.

For sources and conventions, the probability orthogonal
normalization and doubled classical kernel are explicitly in
[Bruinier--Funke, Proposition 4.7--4.8](https://arxiv.org/pdf/math/0606178);
the open-orbit local integral is
[Walls, (3.2.1)--(3.2.3)](https://arxiv.org/pdf/1501.01565).
We use the absolutely convergent unfolding itself, not the
later statement that assumes the target theta representation
is cuspidal. GN1 may have a residual, square-integrable target.

Here is the finite-vector and central normalization explicitly.
Give $`K_f=SL_2(\widehat{\mathbb Z})`$ Haar mass one. Regard a
vector cusp form adelically as a $`K_f`$-invariant vector in
$`L^2_{\rm cusp}([SL_2])\otimes\mathbb C[A]`$, with the dual
finite-Weil action as required by the contraction. The abstract
basis of $`\mathbb C[A]`$ is orthonormal, while its Schwartz
embedding sends $`e_\mu`$ to $`1_{\mu+\widehat L}`$, of squared
norm $`D^{-1/2}`$. This latter factor is already in $`M_f`$.
Finite compact averaging preserves the vector norm; it does
not sum $`|A|`$ equal estimates.

Take the real Haar used in MC10: $`du\,dv/v^2\,dk`$, $`K_\infty`$
of mass one. The central $`\{\pm1\}`$ quotient gives
```math
 \|f_{\rm ad}\|_2^2=\tfrac12\|f\|_{\rm Pet}^2,\qquad
 \mathcal B_{\rm ad}f_{\rm ad}=\tfrac12\mathcal B f.
 \tag{GN6}
```
One can equivalently double the real source Haar, so that both
classical identities have factor one; this also doubles the
real convolution integral. Either convention gives the same
following estimate by the vector-valued Schur inequality:
```math
 \boxed{
 \ \|\mathcal Bf\|_{L^2(Y)}^2
 \le 2\,\mathcal J_\infty\mathcal J_f\,\|f\|_{\rm Pet}^2
 \le\frac{2^{4-d}\pi C_0}{d-2}\,
       D^{-1/2}n^{21}M(P)^{42}\|f\|_{\rm Pet}^2 .
 \ }
 \tag{GN7}
```
The convolution estimate applies to the vector-valued unitary
right-regular representation before restricting to cusp forms.
Thus it requires no Hecke eigenbasis, factorization of the
input, or estimate for individual ramified $`L`$-factors.

## 4. One positive-index coefficient, without a dimension loss

Let $`\mathcal P_d\in S_k(\rho_L)`$ be the Poincare series
with seed $`e^{2\pi id\tau}e_0`$, using the stabilizer generated
by $`T`$ and the central element. Its identity-cell coefficient
is one. The seed has the required central parity since
$`\rho_L(-I)e_0=(-1)^k e_0`$.
Equivalently it is one half of Bruinier's $`P_{0,d}`$, applied
to $`L^-`$ so that his dual representation
$`\rho_{L^-}^*=\rho_L`$,
in [Theorem 1.4 and Proposition 1.5, author book version,
Section 1.2](https://www.mathematik.tu-darmstadt.de/media/algebra/homepages/bruinier/publikationen/c-master.pdf).
Define
```math
 c_d=\frac{\Gamma(k-1)}{(4\pi d)^{k-1}},\qquad
 \mathcal Q_d=c_d^{-1}\mathcal P_d.
```
Unfolding gives, for every $`f\in S_k(\rho_L)`$,
```math
 \langle f,\mathcal Q_d\rangle_{\rm Pet}=a_f(0,d),\qquad
 \|\mathcal Q_d\|_{\rm Pet}^2
       =c_d^{-1}a_{\mathcal P_d}(0,d).
 \tag{GN8}
```
The diagonal Fourier formula and unitarity of the Weil
representation imply, with $`\nu=k-1=d-2\ge2`$,
```math
 0\le a_{\mathcal P_d}(0,d)
 \le1+2\pi\sum_{c\ge1}|J_\nu(4\pi d/c)|
 \le1+8\pi^2d.
 \tag{GN9}
```
Indeed each normalized Kloosterman sum is at most one,
by bounding its at most $`c`$ unit-magnitude matrix entries.
For $`c\le\lceil2\pi d\rceil`$, use $`|J_\nu|\le1`$.
For the remaining integers, use
$`|J_\nu(x)|\le (|x|/2)^\nu/\Gamma(\nu+1)`$ and
$`\sum_{c>C}c^{-\nu}\le C^{1-\nu}/(\nu-1)`$.
The sum is at most $`3\pi d+1`$, which gives GN9.
Both Bessel bounds follow from its elementary integer-order
circle integral and its Poisson integral, respectively.
This estimate uses a single component and does not introduce
the dimension of $`S_k(\rho_L)`$ or of $`\rho_L`$.

## 5. The uniform slow-projection bound

The [exact coefficient identity](slow-theta-cusp-lift.md#3-the-exact-shell-coefficient) and GN3/GN8 give
```math
 \Pi_1F_d=\frac{\sqrt{2\pi}}{2\omega}\mathcal B\mathcal Q_d.
 \tag{GN10}
```
The Poincare seed $`e_0`$ is fixed by discriminant automorphisms;
they commute with the modular slash action. Thus $`\mathcal Q_d`$
is invariant under the finite orthogonal image and GN10 descends
from the discriminant-kernel cover to the original full quotient.
Normalized $`L^2`$ norms are unchanged under that pullback.

Combining GN7--GN10 yields
```math
 \begin{aligned}
 \|\Pi_1F_d\|_2^2
 &\le
 \frac{2^{3-d}\pi^2C_0(1+8\pi^2d)}{\omega^2(d-2)}
 \frac{(4\pi d)^{d-2}}{\Gamma(d-2)}
 D^{-1/2}n^{21}M(P)^{42}
 \\ &\le
 \frac{C_0(1+8\pi^2d)}{2\omega^2\sqrt{2\pi(d-2)}}
 n^{21}M(P)^{42}(2\pi e)^dD^{-1/2}.
 \end{aligned}
 \tag{GN11}
```
For the last inequality use Stirling's lower bound for
$`\Gamma(\nu)`$ and $`(1+2/\nu)^\nu\le e^2`$.
The [unconditional Odlyzko bound](null-free-shell.md#6-a-uniform-continuum-level-volume-in-every-signature)
$`D\ge21.8^{2d}e^{-70}`$ then gives
```math
 \boxed{
 \ \|\Pi_1F_d\|_2^2\le
 \frac{C_0e^{35}(1+8\pi^2d)}{2\omega^2\sqrt{2\pi(d-2)}}
 n^{21}M(P)^{42}
        \left(\frac{2\pi e}{21.8}\right)^d .
 \ }
 \tag{GN12}
```
This is a uniform exponentially decreasing slow-projection
norm for a fixed Mahler ceiling. It does not bound
$`\mu(\Pi_1F_d)`$: the Cartan probability is singular relative
to Haar, and its trace norm and physical-volume conversion
must still be controlled. It also says nothing about the
faster spectral remainder or about non-Salem signatures.

## Written-proof review

The coordinating researcher and an independent reviewer read GN1--GN12
and the actual primary sources; both mathematical and source reviews
passed. These checks included the doubled-kernel component argument,
finite-vector contraction, central normalization, coefficient estimate
and Stirling constants. The coordinating researcher and the independent
reviewer also read the final integrated file and navigation; both final
reviews passed. No numerical verification or Lean check is claimed.
The Cartan-period bound and the faster spectral remainder remain open.
