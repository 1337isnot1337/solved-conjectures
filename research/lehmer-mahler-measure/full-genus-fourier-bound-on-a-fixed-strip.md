# The complete genus Fourier series on a fixed primary strip

For the even-degree finite-split quaternion source, the actual genus
section on the compact projective torus satisfies

```math
 \sup_{\substack{\text{all primary positions and finite branches}
                    \\ |\Im s|\le a}}
 |E_G(s)|
 \le \frac{C_a}{L}D_F^\varepsilon
          \exp\bigl(C\varepsilon d+o_\varepsilon(d)\bigr),
 \qquad 0\lt a<\pi/4,\quad \varepsilon>0.
```

The strip width is fixed. The estimate includes every contributing
finite character and every primary frequency. It also bounds the
complete normalized scalar strip energy, even when all finite branches
are pooled. It is not an upper bound for the global Petersson norm of
the binary-times-genus product.

Use the specified unit/sign determinant fiber and real translation
of the [localized-period estimate](upper-bound-on-the-localized-genus-period.md).
Write

```math
 d=[F:\mathbb Q],\quad D=D_F,\quad R=N\mathfrak d_{E/F},\quad
 L=\log\beta,\quad h=|C_E|,\quad
 \theta=\beta-\beta^{-1},\quad \tau=\theta^2,\quad
 T_0=|N_F\tau|,\quad \mathcal R=O_F+4O_F\theta,
 \qquad h_{\rm proj}=|\mathrm{Cl}(E)/\mathrm{im}\,\mathrm{Cl}(F)|.
```

The compact projective torus is
$`G=E^\times\mathbb A_F^\times\backslash\mathbb A_E^\times`$,
with probability Haar. The function under consideration is literally
$`E_G(t)=E_0(1,\iota(t)Mk)`$. The bound concerns its analytic
continuation in the primary real parameter.

## 1. Fourier support, finite patterns, and frequency spacing

At every definite real place, the torus conjugated by $`M`$ is the
compact rotation group. The section has its fixed weight-two type,
with sign $`u_\sigma`$ specified by $`k`$. Thus a nonzero coefficient

```math
 c_\Lambda=\int_G E_G(t)\Lambda(t)\,d\mathrm{prob}(t)
```

requires the compensating angular character
$`\Lambda_\sigma(re^{i\vartheta})=e^{2iu_\sigma\vartheta}`$.
At the primary place central triviality gives

```math
 \Lambda_0(x,y)=\mathrm{sgn}(xy)^\epsilon|x/y|^{ir},
 \qquad \epsilon\in\{0,1\},\quad r\in\mathbb R.
 \tag{FU1}
```

[PU2](upper-bound-on-the-localized-genus-period.md#1-exactly-which-finite-characters-can-contribute)
applies to every such unitary character. It shows that the coefficient
vanishes unless the finite unit character is trivial on
$`\widehat{\mathcal R}^{\,\times}`$. There are at most
$`J_{\mathcal R}=[\widehat O_E^\times:\widehat{\mathcal R}^{\,\times}]`$
finite unit patterns. For a fixed pattern, parity, and frequency,
two global extensions differ by a character trivial at infinity,
on finite integral units, and on base ideles. These form the ordinary
relative ideal class-character group of size $`h_{\rm proj}`$.
There are consequently at most that many extensions of the data.

Fix a finite unit pattern $`\rho`$. Evaluation on the rational global
unit $`\beta`$ forces

```math
 2rL+2\sum_{\sigma\ne0}u_\sigma\arg\sigma(\beta)
                 +\arg\rho(\beta_f)\in2\pi\mathbb Z.
 \tag{FU2}
```

The primary images of $`\beta`$ are positive, so parity does not
enter this relation. The possible frequencies are a subset of a
progression of spacing $`\pi/L`$. Further global unit relations can
remove frequencies. Neither the whole progression nor both parities
are asserted to occur.

## 2. Coefficient bounds uniform over the entire progression

The order and local-integral arguments
[PU4–8](upper-bound-on-the-localized-genus-period.md#2-the-order-index-and-all-contributing-conductors)
depend only on the finite pattern. They give

```math
 N_E\mathfrak f_\Lambda\le64^dT_0/R,
 \qquad \prod_v C_v(\Lambda)\le\exp(o(d)).
 \tag{FU3}
```

The bounds include every contributing ramified character. The literal
[HZ single-series unfolding](holomorphic-toric-genus-coefficient.md#8-global-matching-and-cancellation-of-the-order-index),
with the absolute values of the two primary parity transforms, yields

```math
 |c_\Lambda|\le
 \frac{\pi^{d-1}}{2\cdot4^d\sqrt D\,\zeta_F(2)L_F(1,\eta)}
       w_1(|r|)|L_E(1,\Lambda)|\exp(o(d)),
 \qquad \eta=\eta_{E/F}.
 \tag{FU4}
```

No positivity at negative frequencies is used. The odd transform is
positive for either sign of the frequency, whereas the even transform
can change sign. The bound uses only $`|w_0(r)|\le w_1(|r|)`$.

The [HL strip proof](norm-one-toric-lower-bound.md#2-uniform-bounds-near-one-and-the-explicit-lower-estimate)
applies before imposing the adjacent-frequency condition. Exactly two
gamma shifts grow with $`|r|`$. For fixed sufficiently small
$`\varepsilon>0`$ it gives

```math
 |L_E(1,\Lambda)|\le
 D^\varepsilon\exp\bigl(C\varepsilon d+o_\varepsilon(d)\bigr)
                     (2+|r|)^{C\varepsilon}.
 \tag{FU5}
```

Indeed the right boundary of the strip is bounded by
$`\zeta_E(1+\delta)`$. The functional equation and strip Poisson
estimate cost at most
$`C\delta(\log D_E+\log N_E\mathfrak f_\Lambda+d+\log(2+|r|))`$.
Use FU3 and take $`\delta`$ proportional to $`\varepsilon`$.
The nonzero definite angular weights make these entire Hecke
functions, including at $`r=0`$. No lower-bound or nonvanishing
theorem is needed here.

For $`v\ge0`$ one has

```math
 w_1(v)=\frac{\pi v}{\sinh(\pi v/2)}
       \le10(1+v)e^{-\pi v/2},\qquad w_1(0)=2.
 \tag{FU6}
```

For $`0\le v\le1`$ use $`w_1(v)\le2`$; for $`v\ge1`$
write the hyperbolic sine as a difference of two exponentials.

## 3. Absolute summation and reconstruction of the actual section

Along the primary norm-one flow $`t_s`$, the character in FU1 is
$`e^{2irs}`$. Its conjugate therefore has continued absolute value
at most $`e^{2a|r|}`$ on $`|\Im s|\le a`$. Fix $`a<\pi/4`$
and put $`c_a=\pi/2-2a>0`$. Uniformly over shifted progressions
of spacing $`\pi/L`$ and over a fixed sufficiently small interval
of $`\varepsilon`$,

```math
 \sum_r(1+|r|)(2+|r|)^{C\varepsilon}e^{-c_a|r|}
                                      \le C_a(1+L).
 \tag{FU7}
```

To prove this, an interval of length one contains at most
$`1+L/\pi`$ progression points. Splitting the two half-lines into
such intervals bounds the sum by

```math
 2(1+L/\pi)\sum_{j\ge0}(j+3)^{1+C\varepsilon}e^{-c_a j}.
```

Choose one upper bound on the polynomial exponent as
$`\varepsilon`$ varies. The series converges. Along the near-one
family $`L\le\log2`$ eventually; at another fixed Mahler ceiling
the constant may also depend on that ceiling.

Sum FU4–7 over at most two parities, $`J_{\mathcal R}`$ finite
patterns, and $`h_{\rm proj}`$ extensions at each frequency. Then

```math
 \sum_\Lambda |c_\Lambda|e^{2a|r_\Lambda|}
 \le
 \frac{C_a h_{\rm proj}J_{\mathcal R}\pi^{d-1}}
      {4^d\sqrt D\,\zeta_F(2)L_F(1,\eta)}
 D^\varepsilon\exp\bigl(C\varepsilon d+o_\varepsilon(d)\bigr).
 \tag{FU8}
```

These are characters of $`G`$ itself. Equal restrictions to a smaller
norm-one subgroup are kept as separate Fourier coefficients.
There is no small-subgroup index or branch-period factor in the bound.
The exact class formula and PU4–9 imply

```math
 \frac{h_{\rm proj}J_{\mathcal R}\pi^{d-1}}
      {4^d\sqrt D\,\zeta_F(2)L_F(1,\eta)}
 \le \frac{cI\sqrt{T_0}}{L\zeta_F(2)}\exp(o(d))
 \le\frac4L\exp(o(d)).
 \tag{FU9}
```

Here $`c`$ is the capitulation kernel size and $`I`$ the relative
unit index; PU9 gives $`cI\le4`$. Consequently

```math
 \boxed{\displaystyle
 \sup_{\substack{\text{all primary positions and finite branches}
                    \\ |\Im s|\le a}}
 |E_G(s)|\le\frac{C_a}{L}D^\varepsilon
                   \exp\bigl(C\varepsilon d+o_\varepsilon(d)\bigr).}
 \tag{FU10}
```

For reconstruction, $`E_G`$ is continuous on compact $`G`$.
Its computed coefficients vanish outside FU1–3, and FU8 makes their
Fourier series absolutely convergent on the real torus. The series
has the same coefficients as $`E_G`$. Character polynomials are a
separating self-adjoint algebra and are dense in $`C(G)`$, so the
two continuous functions agree. Uniform absolute convergence on
each smaller complex strip gives a holomorphic function agreeing
on the real line with the actual continuation. Finite and angular
factors have modulus one on real variables. This proves FU10 for
the actual section on all branches, without selecting one of them.

## 4. The full scalar strip energy, including the entire packet

Use the [arithmetic cylinder](hilbert-geodesic-cylinder-and-fourier-norm.md)
at the same finite level and a fixed width $`a<\pi/4`$. Its
branch operators satisfy

```math
 \|J_{k,j}g\|^2=C_k\int_{-a}^a\cos^{k-2}(2y)
                          \mathop{\mathrm{av}}_s|g_j(s+iy)|^2\,dy,
 \qquad C_3/C_1=(A_3/A_1)^{d-1}\le1.
```

Let $`x`$ have norm one in the probability binary coefficient space
and let $`b=b_x`$ be its actual translated section. The
[binary synthesis bound AC3](all-binary-genus-covariance.md#2-inversion-multiplicity-controls-the-whole-binary-map)
is uniform on this whole domain. The common output unitary and
diagonal domain unitary of AB preserve that bound on this fiber.
Write $`M_a`$ for the bound in FU10. The literal holomorphic product
$`Sx=bE_G`$ satisfies, with all Fourier phases retained,

```math
 \|J_{3,j}(bE_G)\|^2
 \le M_a^2(A_3/A_1)^{d-1}\|J_{1,j}b\|^2
 \le M_a^2\|b\|_{\rm prob}^2.
 \tag{FU11}
```

The first inequality uses $`\cos(2y)\le\sec(2y)`$; the second
uses the single-branch cylinder contraction. More strongly, the
[simultaneous separation bound](fourier-tail-of-the-full-toric-operator.md#simultaneous-arithmetic-separation-gives-a-stronger-positive-operator-bound)
uses at most two returns over all branches, including the central
sign. Its weight-one version gives

```math
 \frac{w_K}{2}\sum_j\|J_{1,j}b\|^2\le\|b\|_{\rm prob}^2,
 \qquad
 \frac{w_K}{2}\sum_j\|J_{3,j}(bE_G)\|^2
   \le M_a^2(A_3/A_1)^{d-1}\|b\|_{\rm prob}^2.
 \tag{FU11a}
```

This proves the packet estimate before taking a branch average;
there is no loss from the number of branches. AC3/RN4, the
[fixed-width binary Hecke bound](uniform-hilbert-packet-damping.md),
and the primitive-unit estimate now imply, uniformly in unit $`x`$,

```math
 \begin{aligned}
 hLD^{-2}\frac{w_K}{2}\sum_j\|J_{3,j}(Sx)\|^2
 &\le2^{-d}D^{-3+\varepsilon}
            \exp\bigl(C'\varepsilon d+o_\varepsilon(d)\bigr),
 \\ \limsup_{d\to\infty}
 \left(hLD^{-2}\frac{w_K}{2}\sum_j\|J_{3,j}(Sx)\|^2\right)^{1/d}
 &\le\frac1{2\cdot58.6^3}<\frac1{16}.
 \end{aligned}
 \tag{FU12}
```

For the last step use $`L^{-2}=\exp(o(d))`$ and
$`D\ge58.6^d e^{-70}`$, then let the fixed $`\varepsilon`$ tend
to zero after the degree limsup. The same conclusion holds for
any individual normalized scalar strip restriction.

Thus a lower certificate obtained only by discarding the rest of
the global Petersson norm and estimating this fixed-strip energy
cannot attain the stated sufficient scale. The global norm may be
larger: the restriction is only a contraction. The global Petersson
matrix or information outside these cylinders remains relevant.
If $`a`$ approaches $`\pi/4`$ with degree, the growth of $`C_a`$
must be retained, and FU12 does not follow in this form.

## Written-proof review

The author read the entire underlying derivation and the complete
saved conversion, reopening PU1–8, HZ11–16, HL1–6, AC1–4, and the
cylinder normalization. The coordinating researcher independently
read the complete underlying FU1–12 proof and every section of this
saved conversion, including the pooled-branch corollary. That corollary
is the displayed deduction from the separately reviewed simultaneous
cylinder count. No new external theorem proof audit or product-norm
lower bound is claimed.
