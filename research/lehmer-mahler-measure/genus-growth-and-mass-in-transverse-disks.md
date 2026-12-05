# Directional growth of the genus form and its mass in full geodesic neighborhoods

Use the actual even-degree Salem source and the sample points
$`s_j`$ of the [positive short-segment test](positive-genus-window-on-a-short-geodesic-segment.md).
Write $`D=D_F`$, $`L=\log\beta`$, and let $`t_\sigma\ge0`$ for each
of the $`d-1`$ definite places. Set $`H=\sum_{\sigma\ne0}t_\sigma`$.
There is an explicit real displacement $`h`$ by hyperbolic distance
$`t_\sigma`$ at each definite place such that, uniformly for each
fixed $`A`$ and $`H\le A\log D`$,
```math
 L^{-1}e^H D^{-o(1)}\ \le
 \max_j |E_0(1,\iota(t_{s_j})M h k)|
 \ \le\ L^{-1}e^H D^{o(1)} .                                     \tag{1}
```
The finite component is the identity branch and the original
determinant signs are retained. In particular $`H=A\log D`$ realizes
the factor $`D^A`$ in an actual genus value. The sample count is
independent of $`h`$. The upper bound holds for all rotations of
these transverse displacements.

A second estimate below controls the physical integral over entire
arithmetic cylinders in this height range. It includes the
transverse coordinates and every primary Fourier mode.

## All definite angular coefficients of the translated section

In the normalized complex coordinate $`z`$ at a definite place,
a real determinant-one change of frame has the form
$`z\mapsto\alpha z+\beta_0\bar z`$ with
$`|\alpha|^2-|\beta_0|^2=1`$. Use the frame in which the
positive-sign polynomial is proportional to $`\bar z^2`$. Its
translated linear form in that orientation is
$`\alpha\bar z+\beta_0 z`$, with the fixed phase of the original
[definite Tate integral HZ5](holomorphic-toric-genus-coefficient.md#3-the-definite-real-transform).
The norm in its Gaussian is the absolute square of this same linear
form. If $`z=r e^{i\theta}`$, radial integration of the quadratic
times the Gaussian at Tate point one leaves the angular function
```math
 \sqrt{|\tau_\sigma|}
   (\bar\alpha e^{i\theta}+\bar\beta_0 e^{-i\theta})^{-2}.
```
Indeed the squared linear form divided by the fourth power of its
absolute value is the inverse square of its conjugate. The radial
integral and self-dual Haar give the same constant as at the
identity. HZ3 applies to the actual right translate inside the
Godement section. The global Hecke unfolding applies to it by right
translation of the holomorphic Eisenstein value. Equivalently the
vanishing residual functional on the weight-two representation also
vanishes on its translates.

Expansion of this inverse square shows that only the exponents
$`2u_\sigma(n+1)`$, $`n\ge0`$, contribute. For $`u_\sigma=1`$ the
ratio of that local integral to $`2\pi\sqrt{|\tau_\sigma|}`$ is
```math
 (-1)^n(n+1)\bar\alpha^{-2}
                         (\bar\beta_0/\bar\alpha)^n .
```
For the opposite sign it is the conjugate in the same real frame.
At displacement $`t`$ we have
$`\rho=|\beta_0/\alpha|=\tanh(t/2)`$. Choose
$`\alpha=\cosh(t/2)`$ and $`\beta_0=-\sinh(t/2)`$ in the
displayed frame. Both signs have the same positive coefficients
on their supported modes:
```math
 a_n(t)=(1-\rho^2)(n+1)\rho^n,\qquad
 \sum_{n\ge0}a_n(t)=e^t,\qquad
 \sum_{n\ge0}a_n(t)^2=\cosh t .                                  \tag{2}
```
At $`t=0`$ only $`n=0`$ is supported. Other choices of phase keep
these absolute values. The singular values of the real squeeze
are $`e^{t/2},e^{-t/2}`$, so it has the stated hyperbolic displacement.

## Uniform character bounds as the angular type varies

Write $`\mathbf n=(n_\sigma)_{\sigma\ne0}`$,
$`a_{\mathbf n}=\prod_\sigma a_{n_\sigma}(t_\sigma)`$, and
$`U(\mathbf n)=\sum_\sigma\log(2+n_\sigma)`$. Each Fourier
coefficient of the actually tilted projective torus section has
the same finite factors as [FU4](full-genus-fourier-bound-on-a-fixed-strip.md).
Its absolute value is bounded by the corresponding right side with
the factor $`a_{\mathbf n}`$ and the Hecke function for its own
angular character. For the chosen squeeze and $`u_0r>0`$, each
nonzero coefficient is positive. The split place and the finite
order are unchanged.

The absolute estimate for every contributing Hecke function is,
for sufficiently small fixed $`\varepsilon>0`$,
```math
 |L_E(1,\Lambda)|\le
 D^{C\varepsilon}\exp(C\varepsilon d+o_\varepsilon(d))
           (2+|r|)^{C\varepsilon}e^{C\varepsilon U(\mathbf n)} .    \tag{3}
```
To verify the extra archimedean factor, each complex gamma function
splits into two real gamma functions with nonnegative real shifts
$`n_\sigma+1,n_\sigma+2`$. At the left boundary of the strip
in HL5 the gamma ratio costs at most
$`C(1+j+|v|)^{1/2+\delta}`$ for a shift $`j`$ and imaginary
argument $`v`$. For bounded $`j+|v|`$ this is the reciprocal
gamma bound on a compact set. For large $`j+|v|`$ the uniform
Stirling ratio holds in a fixed sector away from the negative real
axis. [DLMF, Section 5.11(iii)](https://dlmf.nist.gov/5.11#iii).
Bound $`1+j+|v|`$ by $`(1+j)(1+|v|)`$. The harmonic measure
of this strip boundary at one is $`O(\delta)`$. The proof of
[HL4–6](norm-one-toric-lower-bound.md#2-uniform-bounds-near-one-and-the-explicit-lower-estimate)
now gives (3), including the $`64^d e^{o(d)}`$ finite conductor
bound. For the square character the shifts are at most twice as
large up to a constant and the same argument applies.

When $`U(\mathbf n)\le C_A\log D`$ and
$`\pi\le u_0 Lr\le3\pi`$, the lower edge-value argument of the
[positive window](positive-genus-window-on-a-short-geodesic-segment.md)
therefore gives $`L_E(1,\Lambda)\ge D^{-o(1)}`$ uniformly for
all these types. Both characters there remain nontrivial at the
definite places. For each tuple every finite order-unit pattern
again has at least one such adjacent frequency and exactly
$`h_{\rm p}`$ extensions for its chosen archimedean data. The free
unit relation has the same modulus $`L`$ or $`2L`$. Only its phase
and the parity chosen on a torsion relation change. All local lower
factors, the class formula, and the order index then give
```math
 \sum_{\substack{\Lambda\ {\rm of\ type}\ \mathbf n
                   \\ \pi\le u_0 Lr_\Lambda\le3\pi}}
       c_\Lambda(h) \ge L^{-1}D^{-o(1)}a_{\mathbf n}.              \tag{4}
```

For an upper bound, first sum over each frequency progression and
all its finite characters exactly as in FU7–10. This also works
with the exponential frequency weight $`e^{\pi|r|/4}`$. Then sum
over all angular tuples. For $`0\le p\le1`$, the probability
weights $`a_n/e^t=(1-\rho)^2(n+1)\rho^n`$ have
mean $`2\rho/(1-\rho)`$ for $`n`$. Concavity gives
```math
 \sum_n a_n(t)(2+n)^p
 \le e^t\left(\frac{2}{1-\rho}\right)^p
 \le e^t\,2^p e^{pt}.
```
Use $`p=C\varepsilon`$ in (3) and take $`\varepsilon`$ small
after the degree limsup. For $`H\le A\log D`$ this proves
```math
 \sum_\Lambda |c_\Lambda(h)|e^{\pi|r_\Lambda|/4}
                           \le L^{-1}e^H D^{o(1)} .                \tag{5}
```
Absolute convergence reconstructs the actual translated section
on the compact torus by Fourier uniqueness as in FU10.

Under the product probability of the $`a_n/e^t`$, Jensen gives
$`\mathbb E U(\mathbf n)\le (d-1)\log2+H`$. By Markov at least
half of its total mass has $`U(\mathbf n)\le C_A\log D`$ for a
fixed sufficiently large $`C_A`$, since $`\log D\gg d`$.
Adding (4) over these tuples gives $`L^{-1}e^H D^{-o(1)}`$ in
the positive band. Every other contributing mode with $`u_0r>0`$
also has nonnegative sign at the chosen orientation. The short
kernel, Gaussian truncation, and Poisson sampling proof now apply
verbatim with (5) in place of FU8. Their absolute errors acquire
the same multiplier $`e^H`$. This proves (1).

## Physical mass across the complete transverse neighborhoods

Use all the finite branch patches $`t_j K`$ of the
[arithmetic cylinder](hilbert-geodesic-cylinder-and-fourier-norm.md).
At the primary place take perpendicular radius $`R_0`$, and at
each remaining place take the full disk of radius $`R_\sigma`$.
Suppose
```math
 R e^{2R_0}\prod_{\sigma\ne0}\sinh^2 R_\sigma\lt1,\qquad
 R_0+\sum_{\sigma\ne0}R_\sigma\le A\log D,                         \tag{6}
```
where $`R=N_F\mathfrak d_{E/F}`$. Write $`\mathcal I(G)`$ for
the integral of the physical invariant square $`|G|^2`$ over all
these patches, with primary footpoint in $`[0,T)`$, divided by
$`V_F`$. Here $`T=mL`$, compact rotation fibers have mass one and
overlaps are counted. The quotient integral over the image of the
patches is at most $`\mathcal I(G)`$. The
[simultaneous separation proof](fourier-tail-of-the-full-toric-operator.md)
also bounds their total multiplicity by two.

Keep the transverse radial distances $`t_\sigma`$ and set
$`p_\sigma=\tanh^2(t_\sigma/2)`$. Average the genus squared modulus
over all polar angles with probability measure. Rotating by the
compact norm-one circle moves the disk azimuth twice around the
center as its argument makes one turn. The residual frame rotation
has modulus one. Parseval therefore separates all distinct angular
tuples in (2). At fixed tuple and fixed finite unit pattern the
primary frequencies are in one progression of spacing $`\pi/L`$.
The modes $`e^{-2irs}`$ for distinct members of that progression
are orthogonal on $`[0,T]`$. Sum coefficients of equal frequency
using the $`h_{\rm p}`$ extension bound, then use the triangle
inequality in $`L^2(ds/T)`$ over the finite patterns and parities.
Their total count incurs precisely the same order-index and
relative class factors as FU8–9 before squaring. This argument
also applies to a nonidentity finite branch since its character
values have modulus one.

In the primary chart use $`s+iy`$ and $`\delta_y=\pi/4-|y|`$.
The analytic Fourier modes cost at most $`e^{2|r y|}`$. After
squaring, the remaining primary weight is bounded in a single
progression by
```math
 \sum_r (1+|r|)^{2+C\varepsilon}e^{-4\delta_y|r|}
                    \le C_\varepsilon\,\delta_y^{-3-C\varepsilon}.
```
This follows by dividing both half-lines into intervals of length
one. Their point count is at most $`1+L/\pi`$, bounded under the
fixed Mahler ceiling. For the angular square sum use (2).
The distribution proportional to $`(n+1)^2p^n`$ has mean
$`p/(1+p)+3p/(1-p)`$ by differentiating $`(1+p)/(1-p)^3`$.
For $`0\le q\le1`$, Jensen and $`(1-p)^{-1}\le e^t`$ give
```math
 \sum_n a_n(t)^2(2+n)^q\le \cosh(t)\,e^{Cq(1+t)} .
```
Thus the angle and time mean of the squared analytic primary
continuation is bounded by
```math
 L^{-2}D^{C\varepsilon}e^{C\varepsilon(d+\sum t_\sigma)+o_\varepsilon(d)}
 \,C_\varepsilon\,\delta_y^{-3-C\varepsilon}
                       \prod_{\sigma\ne0}\cosh t_\sigma .
```
The physical genus square contributes the factor $`\cos^2(2y)`$,
which cancels the same denominator in the primary area measure.
Integrating $`y`$ costs at most $`C_\varepsilon e^{(2+C\varepsilon)R_0}`$:
the nearest strip-boundary distance is
$`\arctan(e^{-R_0})`$. Each transverse integral is exactly
$`\int_0^{R_\sigma}2\pi\sinh t\,\cosh t\,dt=\pi\sinh^2 R_\sigma`$.
Consequently (6) cancels the products of radii, and the residual
$`O(\varepsilon)`$ height powers are absorbed in $`D^{o(1)}`$ by
taking $`\varepsilon`$ to zero after the limsup.

There are $`b_0`$ branches with
$`b_0T=hL[K_T:U]`$. The cosets of $`K`$ from $`K_T/U`$ are
disjoint in the finite determinant-one stabilizer of
$`\widehat O_E`$. That stabilizer has volume one: locally it is
a $`\mathrm{GL}_2`$ conjugate of $`\mathrm{SL}_2(O_v)`$, and
the conjugation preserves Haar since its adjoint determinant on
$`\mathfrak{sl}_2`$ is one. Thus $`[K_T:U]\mathrm{vol}(K)\le1`$.
With $`h=|C_E|`$ we have proved
```math
                 \mathcal I(E_0)\le
          \frac{h\,\pi^{d-1}}{R L V_F}\,D^{o(1)}.                 \tag{7}
```
Here $`\mathcal I(E_0)`$ uses the specified unit/sign fiber. The
finite level and the full physical-to-probability conversion remain
in the calculation.

## Binary product and scale comparison

For a unit binary input $`x`$ use the actual invariant form $`b_x`$.
In the [weight-one evaluation proof SU4–9](binary-multiplier-and-centered-covariance.md)
the embedded neighborhood gives constant $`80^d`$, and the
unipotent alternative gives $`2\cdot9^d\sqrt D`$, before multiplying
by $`V_F/\kappa`$ for the finite level. Since
$`D\ge58.6^d e^{-70}`$, their maximum is at most $`11^d\sqrt D`$
eventually. [AC3–4](all-binary-genus-covariance.md) applies this
same proof to every binary linear combination, with
$`\kappa^{-1}\le16^d e^{o(d)}`$ and
$`hL\|b_x\|^2\le2^{-d}D^{-1+o(1)}`$. Hence
```math
 hLD^{-2}\mathcal I(Sx)
 \le hLD^{-2}\frac{11^d\sqrt D\, V_F}{\kappa}
                         \|b_x\|^2\mathcal I(E_0)
 \le 44^d D^{-2+o(1)} .                                          \tag{8}
```
For the last constant insert (7) and
$`hL\le(2\pi)^{-d}\sqrt D\,D^{o(1)}`$ from the
[torus mass formula TC10](torus-packet-period.md), the sparse Euler
bound on $`L_F(1,\eta)`$, and $`R=e^{o(d)}`$.
Also $`L^{-2}=D^{o(1)}`$ by the primitive-unit bound. The
exponential base is $`11\cdot16/(2\cdot2)=44`$.
The degree-normalized upper base is at most
$`44/(58.6)^2<1/16`$. Thus the full integral on the projected union
of these cylinders is below the sufficient mean-product scale.
This includes all transverse variation of the two sections. The
required lower bound concerns the integral over the entire modular
quotient. Its relation to the large point values in (1) still
requires control of the binary form and the global Petersson metric.

At $`H=\log D`$ one can apply the point-jet argument of (8) of
the short-segment note on this translated slice. Take a maximizing
sample, let $`p`$ be the least binary vanishing order there and
$`K_p`$ its sum of squared normalized binary jets. Use the actual
weight-three cusp space with its jets below $`p`$ at this point set
to zero, and denote its squared $`p`$-th jet norm by $`\kappa_p`$.
It contains all products. A nonzero binary form restricts nontrivially
to this slice by the [vertical-slice argument](polynomial-cutoff-on-the-binary-torus.md),
valid at any fixed transverse points. Formula (1) and Leibniz give
```math
 hL\|T_{\rm m}\|^2 \ge \frac hL\,D^{-o(1)}\,\frac{K_p}{\kappa_p}.
                                                                    \tag{9}
```
Here both jets use division by $`p!`$. The large genus value cancels
the explicit squared discriminant factor in the normalization of
$`T_{\rm m}`$. Both jet norms must be evaluated at the displaced
point. No lower estimate for their ratio follows from (1) or (8).

Ordinary evaluations suffice on a set of quantified length if the
sample may move along the short segment. Indeed the continuous
kernel from the window proof has $`\|K_F\|_1\le C`$ and
$`\|K_F\|_\infty\le C/L`$. For this same aligned displacement
write $`N=|\int K_F(s)f_h(s)\,ds|`$, where $`f_h`$ is the
translated genus restriction. The proof of (1), before sampling,
gives $`N\ge L^{-1}e^H D^{-o(1)}`$. On the subset where
$`|f_h|\ge N/(2C)`$, the integral of $`|K_F f_h|`$ is at least
$`N/2`$. By (5) the supremum of $`|f_h|`$ on the real flow is at
most $`L^{-1}e^H D^{o(1)}`$. Consequently the Lebesgue length
of this subset inside $`|s|\le5L\log D`$ is at least
$`L D^{-o(1)}`$. Removing the isolated common binary zeros leaves
the same length. At $`H=\log D`$ equation (9) holds with $`p=0`$
at every point of this remaining set. A quantitative comparison
of the two evaluation norms there remains open.

## A shorter segment and the exact remaining evaluation scale

Use $`Q=d\,u(1+\log^+(1/u))`$ and $`T_0`$ from the
[degree-dependent window estimate](positive-genus-window-on-a-short-geodesic-segment.md#degree-dependence-of-the-window-and-its-length)
along a sequence tending to one. For fixed $`A`$ and $`H\le A\log D`$
the positive frequency mass of the displaced section is at least
$`e^H\sqrt{T_0}L^{-1}\exp(-C_AQ)`$, and its absolute mass with
weight $`e^{\pi|r|/4}`$ is at most $`e^H\sqrt{T_0}L^{-1}\exp(C_AQ)`$.
Indeed the moving-width version of the gamma estimate in (3)
adds $`C\delta U(\mathbf n)`$ to the log bound for the function
and its square. On the half of the angular mass used in (4) this
is $`O_A(\delta\log D)=O_A(Q)`$. For the upper bound on the
whole sum the angular moment estimate preceding (5) with
$`p=C\delta\le1`$ costs at most $`p((d-1)\log2+H)=O_A(Q)`$
in addition to $`H`$. The quantitative finite corrections and
the progression sums are those of the centered window.

Thus the shortened grid with $`q_*=c_AQ`$ works for all these
displacements with $`c_A`$ sufficiently large. The continuous
kernel on that segment still has supremum norm $`O(1/L)`$ and
bounded total variation. The length argument following (9) now
gives a set of length at least $`L\exp(-C_AQ)`$ inside
$`|s|\le5c_ALQ`$ where the ordinary binary evaluation is
nonzero and $`|f_h(s)|\ge e^H\sqrt{T_0}L^{-1}\exp(-C_AQ)`$.
At $`H=\log D`$ it follows at every such point that
```math
 hL\|T_{\rm m}\|^2
 \ge \frac{h T_0}{L}\,\exp(-C_1Q)\,
                \frac{K_0(s)}{\kappa_0(s)}.                       \tag{10}
```
Consequently it would suffice to find one such point with
$`K_0/\kappa_0\ge (L/(hT_0))16^{-d}\exp(C_1Q-o(d))`$.
When $`\log D=o(d\log d)`$, $`Q=o(d)`$ and the exponential
loss from the genus form is subexponential in degree. At bounded
root discriminant $`Q=O(d\log\log d/\log d)`$.

The evaluator in (10) gives a rank-one test for the multiplication
map. Its unique squared singular value, when normalized to pair to
$`f_h(s)`$, is $`\kappa_0(s)/K_0(s)`$. Multiplying it by
$`P/\overline{f_h(s)}`$ gives the same trace pairing $`P`$ as the
[original full toric operator](fourier-tail-of-the-full-toric-operator.md).
The difference between these two tests pairs to zero with the
multiplication map. Estimating the eigenvalue tail of the original
operator itself still requires its binary Gram matrix.

Two independent readers checked the sampling and jet argument and
the physical mass and constant calculations above. One also checked
the full local angular expansion, the varying archimedean shifts,
and their integration against the simultaneous branch measure.
The moving-width estimates and the length argument were checked
separately against the finite local factors and both Hecke functions.
