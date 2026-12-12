# Full-level genus Fourier coefficients at every rational cusp

This gives the exact Fourier coefficients of the actual quaternion
genus mean for the even-degree, finite-split source. It keeps the
signed real component, the nonprincipal cusp ideal and the probability
normalization. Estimating the Fourier sum uniformly in the field is
a separate step.

## 1. The full lattice and its spherical section

Let $`F`$ be the totally real Salem trace field of even degree
$`d\ge2`$, write $`D=|D_F|`$ and $`\mathfrak D=\mathfrak D_F`$,
and use the quaternion algebra that is definite at every real place
and split at every finite place. This is the
[even-degree source choice](quaternion-ramification-source-choice.md#1-the-two-global-choices-and-their-actual-sources).
Retain the fractional ideal and scalar
```math
(r)I_0^2=\mathfrak D^{-1},\qquad
u_\sigma=\mathop{\rm sign}\sigma(r)
```
from the [shifted lattice calculation](finite-cusp-frequencies-with-varying-field.md#on-the-shifted-cusp-the-genus-factor-is-uniformly-close-to-its-constant-term).
For every proper-genus maximal order lattice $`M_i`$, the full lattice
$`I_0M_i`$ has perfect polar trace pairing for $`r\mathop{\rm Nrd}`$.
Its finite indicator is fixed by $`\mathrm{SL}_2(O_v)`$: integral
upper unipotents act trivially, its Fourier transform fixes it, and
diagonal units have trivial signed-discriminant character. The local
split rank-four Weil index is one. Its value at zero is one.

Consequently the finite Weil section is the spherical section with
$`f_v(K_v)=1`$. The real section has type $`2u_\sigma`$ and value
one at the identity. The
[probability Siegel--Weil identity GS6](compatible-theta-rankin-realization.md#3-the-actual-quaternion-genus-eisenstein-section)
identifies its Eisenstein series with the proper-genus probability
mean of the full lattices. The SO and O probability averages agree
by the same rational-reflection argument used there. There is no
class-number or additional Tamagawa scalar.

The original lattice $`2I_0M_i`$ gives the classical oldform
$`\theta_{I_0M_i}(4z)`$. If $`E_{\rm old}`$ and $`E_{\rm full}`$
denote invariant weight-two moduli, this gives
```math
E_{\rm old}(z)=4^{-d}E_{\rm full}(4z).                         \tag{EF1}
```
This identity retains the specified sign component and finite
source; it does not average determinant components.

For the Fourier calculation use the
[GR flat family](global-rankin-probability-normalization.md#3-quotient-measures-and-literal-fourier-unfolding)
with triangular law $`|a/d|^s`$, through the actual section at
$`s=1`$. Its parameter is different from GS6's Siegel--Weil
parameter: $`s_{\rm SW}=2s-1`$. The global additive character is
the trace character. Its self-dual measure gives
$`\mathbb A_F/F`$ volume one. At a finite place write
```math
\psi_v(x)=\psi_{0,v}(d_vx),\qquad
v(d_v)=\delta_v=v(\mathfrak D),\qquad
\mathop{\rm vol}(O_v)=q_v^{-\delta_v/2},
```
where $`\psi_{0,v}`$ is unramified.

## 2. The exact finite Fourier integral

Put $`w=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)`$.
At $`s=1`$ the spherical section satisfies
```math
f_v(wn(x))=
\begin{cases}
1,& |x|_v\le1,
\\ |x|_v^{-2},& |x|_v>1.
\end{cases}
```
For a nonzero Fourier index $`\xi`$, put
$`m=v(\xi)+\delta_v`$. First give $`O_v`$ mass one.
The integral of $`\psi_{0,v}(-\xi d_vx)`$ over
$`\varpi^{-k}O_v`$ is $`q^k`$ if $`m\ge k`$ and zero otherwise.
Thus the Fourier integral vanishes for $`m<0`$. For $`m\ge0`$
it is
```math
\begin{aligned}
1+\sum_{k\ge1}q^{-2k}
 \bigl(q^k1_{m\ge k}-q^{k-1}1_{m\ge k-1}\bigr)
&=(1-q^{-2})\sum_{j=0}^m q^{-j}.
\end{aligned}
```
Restoring trace-self-dual Haar gives
```math
W_{\xi,v}(1)
=q^{-\delta_v/2}(1-q^{-2})
                  \sigma_{-1}(\mathfrak p_v^m),\qquad m\ge0.
                                                               \tag{EF2}
```
Here $`\sigma_a(\mathfrak n)=\sum_{\mathfrak a\mid\mathfrak n}
(N\mathfrak a)^a`$. The local integral is absolutely convergent
at one. The corresponding flat-family formula continues
holomorphically there; its Euler product is absolutely convergent
after separating the finitely many primes dividing
$`(\xi)\mathfrak D`$.

## 3. The real integral and the constant-one coefficients

In the signed classical frame the section at $`wn(x)`$ is
$`(x+i u_\sigma)^{-2}`$. Its Fourier integral vanishes unless
$`u_\sigma\xi_\sigma>0`$. In that cone it equals
```math
\int_{\mathbb R}(x+i u_\sigma)^{-2}
                  e^{-2\pi i\xi_\sigma x}\,dx
=-4\pi^2|\xi_\sigma|e^{-2\pi|\xi_\sigma|}.                  \tag{EF3}
```
For $`u_\sigma=1`$, close below clockwise and take the derivative
residue at $`-i`$. For $`u_\sigma=-1`$, close above at $`i`$;
the negative frequency gives the same negative real constant.
At arbitrary signed height this is the ordinary classical Fourier
exponential after removing the invariant weight-two factor.
The product of the real signs is positive because $`d`$ is even.

Bruhat unfolding first in $`\mathop{\rm Re}s>1`$, followed by
continuation to one, now gives the nonzero classical coefficients
```math
\begin{gathered}
a_\xi=C_F\sigma_1(\mathfrak n_\xi),\qquad
\mathfrak n_\xi=(\xi)\mathfrak D,

\\ C_F=\frac{(4\pi^2)^d}{D^{3/2}\zeta_F(2)},\qquad
\xi\in\mathfrak D^{-1},\quad u_\sigma\sigma(\xi)>0.
\end{gathered}                                                   \tag{EF4}
```
All other nonzero coefficients vanish. Indeed the finite product
in EF2 is
$`D^{-1/2}\zeta_F(2)^{-1}\sigma_{-1}(\mathfrak n_\xi)`$.
The real product contributes $`(4\pi^2)^d|N\xi|`$, and
$`|N\xi|=N\mathfrak n_\xi/D`$ converts the divisor sum to
$`\sigma_1`$. There is no additional additive-quotient volume.

The constant term is exactly one. The first Bruhat cell contributes
one. Each real weight-two intertwining integral vanishes at one,
as is also seen by integrating $`(x+i u_\sigma)^{-2}`$.
Its flat-family integral is analytic there, so the product has a
zero of order at least $`d`$. The finite intertwining product has
at most the simple pole of $`\zeta_F(2s-1)`$. Thus the second
constant term vanishes for $`d\ge2`$. This excludes the
nonholomorphic weight-two phenomenon over $`\mathbb Q`$; a
quaternion algebra definite at its only real place and split at
every finite place does not exist there. No cusp-form cancellation
is assumed.

## 4. Every nonprincipal rational cusp

Represent an $`F`$-line by $`v=(a,c)^t\ne0`$ and put
$`I=(a,c)`$. Choose $`b,d_0\in I^{-1}`$ with
$`ad_0-bc=1`$, and set
```math
g=\begin{pmatrix}a&b\\c&d_0\end{pmatrix},\qquad
g(I^{-1}e_1+Ie_2)=O_F^2.
```
Such a choice exists because $`aI^{-1}+cI^{-1}=O_F`$.
For a local generator $`i_v`$ of $`I_v`$,
```math
k_v=g\mathop{\rm diag}(i_v^{-1},i_v)\in\mathrm{SL}_2(O_v),
\qquad
g_v^{-1}=\mathop{\rm diag}(i_v^{-1},i_v)k_v^{-1}.             \tag{EF5}
```
The maximal-level translation ideal in this chart is $`I^{-2}`$,
so the indices lie in $`\mathfrak D^{-1}I^2`$.

For $`m(t)=\mathop{\rm diag}(t,t^{-1})`$, substitution in the
finite Fourier integral gives
```math
\begin{aligned}
f(wn(x)m(t))&=|t|^{-2}f(wn(t^{-2}x)),
\\W_{\xi,v}(m(t))&=W_{\xi t^2,v}(1).
\end{aligned}                                                   \tag{EF6}
```
The Jacobian $`|t|^2`$ cancels the triangular factor exactly at
$`s=1`$. Since $`(t)=I^{-1}`$, EF2 is now indexed by
$`\mathfrak n_\xi=(\xi)\mathfrak D I^{-2}`$. The real factor
still contains
$`|N\xi|=N\mathfrak n_\xi\,N(I)^2/D`$. The first constant
term is multiplied by $`\prod_{v<\infty}|i_v^{-1}|_v^2=N(I)^2`$;
the second still vanishes. Consequently
```math
\begin{gathered}
a_0(g)=N(I)^2,
\qquad
a_\xi(g)=N(I)^2C_F\sigma_1((\xi)\mathfrak D I^{-2}),

\\ \xi\in\mathfrak D^{-1}I^2,\qquad
u_\sigma\sigma(\xi)>0.
\end{gathered}                                                   \tag{EF7}
```
This uses the stated second column in $`I^{-1}`$. A general change
of second column is a horizontal translation, with its corresponding
Fourier phases. If both second columns lie in $`I^{-1}`$, the
translation lies in $`I^{-2}`$ and these phases are one.

Write $`z=g w`$, $`Y=\prod_\sigma|\mathop{\rm Im}w_\sigma|`$,
and define the intrinsic height
```math
H_v(z)=N(I)^2Y
=\frac{N(I)^2\prod_\sigma|\mathop{\rm Im}z_\sigma|}
       {|N(cz-a)|^2}.
```
Then the invariant value, in a unit frame, is
```math
H_v(z)\left[1+C_F
 \sum_{\substack{\xi\in\mathfrak D^{-1}I^2
                   \\u_\sigma\sigma(\xi)>0}}
 \sigma_1((\xi)\mathfrak D I^{-2})e_F(\xi w)\right].         \tag{EF8}
```
Here $`e_F(\xi w)=\exp(2\pi i\sum_\sigma\sigma(\xi)w_\sigma)`$.
The actual sign cone and fixed ideal class remain in this sum.
Scaling the first column changes $`I`$, the chart and the indices
while preserving $`H_v`$ and the invariant value.

## 5. Cusp separation and the adapted finite level

For two distinct rational lines with representatives $`v,w`$
and coordinate ideals $`I,J`$, the Euclidean determinant
inequality in each embedding gives
```math
H_v(z)H_w(z)
\le\left(\frac{N(I)N(J)}{|N\det(v,w)|}\right)^2\le1.        \tag{EF9}
```
The last inequality uses $`\det(v,w)\in IJ`$ and
$`\det(v,w)\ne0`$. Thus the horoballs $`H>1`$ are disjoint
across all rational lines. They remain disjoint modulo the
actual parabolic stabilizers for a subgroup of the maximal
Hilbert modular group. Pooling integrals over these ends does
not require a class-number multiplier.

The subgroup level changes the translation width. At
$`\Gamma_0(\mathfrak n)`$ it is
```math
\Lambda_v=I^{-2}\mathfrak b_v,
\qquad
\mathfrak b_v=O_F\cap\mathfrak n((c)I^{-1})^{-2},
\qquad \mathfrak b_v\mid\mathfrak n.                         \tag{EF10}
```
The formula includes $`c=0`$ by taking $`\mathfrak b_v=O_F`$.
The [actual binary scalar level](projected-cusp-coefficients-and-petersson-diagonal.md#1-the-actual-scalar-level-and-its-unit-character)
has quadratic line character $`\chi_{-1,F}`$. It is trivial
on these translation groups. Locally, after removing the
generator of $`I`$, put $`s=v(c)-v(I)`$ and
$`n_v=v(\mathfrak n)`$. The upper-left entry of
$`gn(x)g^{-1}`$ is $`1-acx`$, and
```math
v(acx)\ge s+(n_v-2s)_+\ge\lceil n_v/2\rceil.
```
The character conductor is at most $`2v(2)`$, whereas the
adapted level has $`n_v\ge4v(2)`$ at dyadic places. At odd
places the character is unramified. Thus the adapted cusp
support is $`\mathfrak D^{-1}I^2\mathfrak b_v^{-1}`$ with
the prescribed sign cone, without an affine character shift.
This last support assertion is for the binary and product
space; EF7--EF8 are the full-level genus coefficients.

## Written-proof and source scope

The author derived and read the complete off-file calculation,
then read this complete saved conversion. The exact dependencies
reopened for this calculation were GS6, GR's trace-self-dual
Fourier and flat-family conventions, the fractional-ideal
transformation in the shifted cusp calculation, and the actual
scalar line level. The probability Siegel--Weil input is Popa's
theorem already reviewed in GS; no new audit of its external
proof is claimed here. The finite and real Fourier integrals,
nonprincipal normalization and determinant separation above
are direct calculations.

For cusp geometry the author actually read
[Strömberg, arXiv:2111.13274v1](https://arxiv.org/pdf/2111.13274v1),
Sections 4.3--4.4 and the full proof of Lemma 4, and
[Hirzebruch's Hilbert modular group exposition](https://hirzebruch.mpim-bonn.mpg.de/id/eprint/103/1/48_Hilbert%20modular%20group.pdf),
Section 1. The latter is a real-quadratic source; the ideal and
determinant calculations above give the stated general-degree
formulas directly. The saved EF1–EF10 computation was independently
read and checked in the end-to-end review of the [global operator
estimate](global-upper-bound-for-the-genus-multiplication-norm.md).
That continuation bounds the field-uniform Fourier sum.
