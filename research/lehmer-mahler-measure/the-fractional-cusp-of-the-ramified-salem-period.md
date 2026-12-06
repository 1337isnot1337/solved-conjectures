# A fractional cusp detects the ramified principal Salem period

Let $`E/F`$ be the quadratic extension of a Salem unit, with even trace degree $`d`$, $`D=|\mathrm{disc}(F)|`$, and finite-split quaternion algebra. Use the principal genus-mean input $`u_1=\sqrt h\,\mathbf1_{a=1}`$, $`h=|C_E|`$, primitive unit period $`L`$, and the original probability norms. Suppose every dyadic place is absolutely unramified and splits or is relatively unramified in $`E`$. Let $`\mathfrak r`$ be the product of the odd relatively ramified primes, $`R=N\mathfrak r`$, and $`q_v`$ the residue size. Define
```math
 T=\log\zeta_F(2)+\sum_{v\mid2}\frac1{q_v}
                        +\sum_{v\mid\mathfrak r}\frac1{q_v}.
```
Write $`m`$ for total quaternion record mass, $`z=\mathcal T u_1`$, $`\mu_1=hL\|z\|^2`$, and set
```math
 C_{\rm vol}=\frac{\kappa_6\sigma^2 V_{\rm tgt}}{m V_{\rm src}},\qquad
 \mathcal B_{\rm aut}=\frac{2L\mu_1}{C_{\rm vol}\|\mathcal R\|},\qquad
 \mathcal E_{\rm inv}=\frac{2h L^2}{C_{\rm vol}}
                              \langle\mathcal R^\dagger z,z\rangle .
```
Here $`\mathcal R`$ is the scalar Rallis operator of the original lift. Its inverse is taken on its positive range, which contains $`z`$. Write $`c(1)`$ for the unit-ideal coplanar density in (CR6). For sufficiently large $`d`$, with absolute positive constants,
```math
 \mathcal E_{\rm inv}\ \ge\ \mathcal B_{\rm aut}
       \ge c\,16^d c(1)R^2 e^{-C T}.                                  \tag{RC1}
```
Both are lower bounds on the squared energy of the actual period-two minimizing input at every tube radius at least one. At bounded Salem ceiling $`B`$ and sufficiently large degree the signed arithmetic mass of that input satisfies
```math
 \mathcal M(g_*)\le C_B e^{C T}\,\mathcal E_{\rm inv}.                 \tag{RC2}
```
These inequalities require no growth of the root discriminant. Under the additional growing-root-discriminant hypotheses, (SF12) supplies the opposite inequality $`\mathcal M(g_*)\ge(3/4-o(1))\mathcal E_{\rm inv}`$. [Exact norm and volume comparison SF9, SF12](the-full-signed-principal-period-at-growing-discriminant.md). [Coplanar density CR6](counting-coplanar-returns-from-every-binary-label.md#density-summed-over-all-normal-directions).

## A Fourier row on the open Weyl cells

Use the finite diagonal representative $`m(t)=\mathrm{diag}(t,t^{-1})`$ with $`t_v=\pi_v^{-1}`$ at each $`v\mid\mathfrak r`$ and $`t_v=1`$ elsewhere. The ideal $`\mathfrak t=\mathfrak r^{-1}`$ has norm $`A=R^{-1}`$. On the sheets $`m(t)k`$ use the original maximal relative scalar compact, normalized to probability Haar. At each odd ramified place select every $`k`$ whose lower-left entry is a unit. At each dyadic place use $`K_0(4)`$, deepened by two uniformizer digits if $`q_v<32`$, as in (AG9). At remaining places take the full compact. Put
```math
 w_v=\int_{\text{selected dyadic sheets}}
                  |(\omega(k)b_v)(1)|^2\,dk
```
with $`b_v`$ the original binary seed. For the positive rational scalar index $`\eta=1`$ and the gamma integral of (EC3),
```math
 L\mu_1\ \ge\ \frac{2\pi^d}{D^2\zeta_F(2)}
 J_d\big((D R^2)^{-1/d}\big)\,R^2
       \prod_{v\mid2}w_v\prod_{v\mid\mathfrak r}(1+q_v^{-1})^{-1}.
                                                                        \tag{RC3}
```
[Integral dyadic supports and unit averages AG7–AG9](arithmetic-gaps-in-the-spectrum-of-coplanar-returns.md). [Gamma integral and real sign normalization EC3](covariance-outside-the-unit-return-sector.md#a-cusp-at-the-adapted-compact-level).

At an odd ramified place write $`O_E=O+O\theta`$, $`\theta^2=\pi u`$, and $`\chi`$ for the quadratic character of the residue field, extended by zero. In coordinates with conductor $`O`$, the literal section on the lattice is $`b(x+y\theta)=\chi(\bar x)`$. Its polar Fourier transform at $`X+Y\theta`$ vanishes unless $`X\in\pi^{-1}O^\times`$ and $`Y\in\pi^{-1}O`$. On this support its modulus is exactly $`q^{-1}`$. Indeed self-dual measure gives the lattice volume $`q^{-1/2}`$ from its polar determinant, while the first-coordinate finite Gauss integral with probability measure contributes a second $`q^{-1/2}`$. The unipotent and diagonal factors in the integral Bruhat decomposition of a matrix with unit lower-left entry preserve this support and magnitude. The right upper unipotent is trivial on the original integral lattice, the upper unipotent on the left contributes a phase in the output norm, and a unit dilation only changes the Gauss character by a scalar. The cell has measure $`q/(q+1)`$ by reduction to the residue projective line. The odd quaternion lattice indicator is spherical. [Binary seed and compact norm SC7](split-quaternion-comparison-with-the-binary-compact-gram.md).

In the orbital integral at index one take rational representative $`1\in E`$. On a norm-one compact unit $`u'`$, evaluating the Weyl translate at $`t_v/u'`$ puts its scalar coordinate in $`\pi^{-1}O^\times`$ and the other in $`\pi^{-1}O`$. The norm in the upper phase equals $`t_v^2`$. Reduction of the unit's scalar coordinate is $`\pm1`$, and the Gauss character changes by precisely the original quadratic torus character. Equivalently the Weil action commutes with multiplication by norm-one units and the original section is a character vector. The character in the orbital integral cancels this multiplier, including on $`-1`$. Thus the integrand with its torus character is constant on this coset. A ramified field has compact norm-one torus. At all split places support is integral and both coordinates of a norm-one point are units. Inert norm-one points are units as well. The principal compact coset is therefore the only one with nonzero contribution. At the dyadics the same equivariance applies, including on sheets where the evaluation happens to vanish. [Torus Haar and orbital coefficients HF2, HF6–HF8](hilbert-odd-torus-coefficients.md).

On every selected sheet the quaternion indicator before the diagonal dilation equals the full lattice indicator at odd places, and the original $`2M`$ indicator at the dyadics, up to scalar of modulus one. At a dyadic place the lower parameter in $`4O`$ fixes it by Fourier conjugation on $`\frac12 M`$. Hence a nonconstant quaternion frequency $`\nu`$ after dilation belongs to $`4\mathfrak t^{-2}`$ and is totally positive. It would have $`A^2N\nu\ge4^d`$. In a mixed term contributing to one, the binary factor is totally positive as well, which would give $`N\nu<1`$. Since $`A\le1`$, the quaternion zero vector is the sole contribution. Its value is identical in every quaternion genus class. The binary and quaternion diagonal multipliers have moduli $`A^{-1}`$ and $`A^{-2}`$. For general principal input value $`\xi(1)`$ the absolute scalar coefficient on the sheet is consequently
```math
 \frac{2|\xi(1)|}{hL A^3}\ R^{-1}
                \prod_{v\mid2}|(\omega(k_v)b_v)(1)|.                  \tag{RC4}
```
[Quaternion triangularity and diagonal normalization MR1–MR3](physical-split-prime-rows-on-the-genus-mean.md).

For the measure calculation use just the ordinary cusp of $`\mathfrak t`$. It can be represented by this fractional ideal regardless of its class. A nonparabolic rational identification between two points above this maximal cusp has lower-left entry in $`\mathfrak D\mathfrak t^{-2}`$, with absolute norm at least $`D/A^2`$. The determinant inequality excludes any such identification if both have $`Y=\prod_j y_j>A^2/D`$. The right sheets lie above the same maximal cusp. Its upper translations have ideal $`\mathfrak D^{-1}\mathfrak t^2`$, of real covolume $`A^2/\sqrt D`$. After conjugation by $`m(t)`$ these translations and diagonal base units act on the finite sheets by upper unipotents and diagonal units. Their left action preserves the selected odd Weyl cells and dyadic congruence subgroups. The squared norm disregards any line character. For a formal horizontal Parseval identity first pass to a common translation subideal killing all sheet permutations and characters, and average over the selected sheets with their Haar masses. The refined horizontal volume is divided by precisely its translation index on passing back to the maximal cusp. Similarly the base units permute the sheets and identify the unit-square orbit of $`1`$; summing this full orbit unfolds the real unit-shape domain. This uses no assertion that $`1`$ by itself is a Fourier character on the maximal base translation torus. [Fractional diagonals and cusp height FSH1–FSH5](two-torsion-in-the-first-cusp-frequency.md). [Finite sheet averaging and common horizontal period WM5](weighted-moments-and-the-spherical-energy-projection.md#a-positive-all-cusp-dirichlet-series-for-the-actual-intensity).

The remaining measure is $`A^2/(2\sqrt D V_{\rm src})`$ times the finite Haar and the height integral $`J_d((DR^2)^{-1/d})`$. The rational sign accounts for the two in this denominator. Insert $`\xi(1)=\sqrt h`$ in (RC4), square, multiply by this measure and by $`hL^2`$, and use $`V_{\rm src}=D^{3/2}\zeta_F(2)/\pi^d`$. The factor $`A^{-4}R^{-2}=R^2`$ gives (RC3). In particular the more distant rational index on the unscaled integral cusp and the unit row on this cusp have different physical frequencies.

## Comparison in the original volume normalization

Relative to $`(4\pi)^{-2d}`$, the loss in the height integral of (RC3) is at most $`(4\pi)^d/(D R^2)`$ by the inverse first moment of independent shape-two, rate-one gamma variables. The totally real discriminant bound makes this less than one half for all sufficiently large $`d`$. The dyadic unit averages in (AG9) and the explicit local lower bounds there give
```math
                \prod_{v\mid2} w_v\ge4^{-d}
                          \exp\left(-C\sum_{v\mid2}q_v^{-1}\right).
```
Indeed for $`q_v\ge32`$ each is at least $`q_v^{-2}(1-O(q_v^{-1}))`$, with a positive uniform fraction at the threshold. Deepening at the bounded residue sizes costs at most an absolute constant per such place. Also $`\prod_{v\mid2}q_v=2^d`$. Thus (RC3) bounds $`L\mu_1`$ below by $`cD^{-2}(64\pi)^{-d}R^2e^{-CT}`$. [Explicit dyadic unit-index estimate](sharp-period-scale-from-the-dyadic-weil-action.md#a-matching-lower-bound-on-unit-index-rows). [Totally real discriminant bound following LF11](relative-lvalue-damping.md).

For clarity, with $`s`$ the number of odd relatively ramified places, the estimates needed in the denominator are
```math
 \|\mathcal R\|\le4^{-d}2^s R^{-2}e^{CT},\qquad
 C_{\rm vol}\le C\left(\frac{3}{512\pi^3}\right)^d R^2\,2^{-s}e^{CT}.
                                                                        \tag{RC5}
```
At a good odd place the spherical norm has logarithm at most $`C q^{-2}`$. Each odd ramified factor is at most $`2(1+q^{-1})^2/((q^2-1)(1-q^{-1}))`$ by (SC1), (SC7). Each dyadic factor costs at most $`q^{-2}\exp(C/q)`$ by the relatively unramified compact comparison. For the second bound use the finite-split computation in (AG8): the relative discriminant factors from the target volume and the source normalization are $`R^{5/2}`$ and $`R^{-1/2}`$. At each odd ramified place a binary uniformizer reflection composed with a quaternion unit reflection supplies the extra spinor class, hence the factor $`1/2`$. The local ramified Spin parahoric has volume correction at most one, the remaining Euler products are bounded by fixed powers of $`\zeta_F(2)`$, and the seed mass factor $`\rho_{\mathfrak m}`$ is at most one. This form of the computation uses no implicit constant per ramified place. [Local compact estimates SC1–SC7](split-quaternion-comparison-with-the-binary-compact-gram.md). [Volume and spinor factors in AG8](arithmetic-gaps-in-the-spectrum-of-coplanar-returns.md#uniform-global-comparison-on-the-plastic-progression). [Normalized global volumes PN2, PN7](direct-probability-norm-budget.md).

Since $`c(1)=\frac{3}{8\pi^2}D^{-2}(2\pi^2/3)^d\zeta_F(2)/\zeta_F(4)`$, substitution gives (RC1). More explicitly, the archimedean base is $`4(512\pi^3)/(64\pi\cdot3)=16(2\pi^2/3)`$. The spectral inequality for $`z`$ gives $`\langle\mathcal R^\dagger z,z\rangle\ge\|z\|^2/\|\mathcal R\|`$. The period-two pairing before this relaxation gives $`B_s(g_*)\ge\mathcal E_{\rm inv}`$ at every radius $`s\ge1`$.

By (LP11) the two principal tangent contributions sum to $`\mathcal M(g_*)(1-o_B(1))`$. Each is at most $`2c(1)16^d R^2 \prod_{v\mid2}(1+\epsilon_v/q_v+q_v^{-2})`$: at an odd ramified place the density-weighted factor is at most $`q_v^2`$ by (LP2), and (LP3), (LP7) give the dyadic bound in the full frame. Here $`\epsilon_v=1`$ for the split and $`-1`$ for the field case. Passing to the realized quotient can only lower each projected squared norm. This proves (RC2). The comparison concerns the physical principal input and its exact inverse energy. A field-independent bound on $`T`$ along every possible small-period sequence has not been derived. [Actual frame, local factors and arithmetic tail LP2–LP11](local-factors-and-angles-of-the-two-salem-projections.md).

## A positive proportion of the plastic progression

In (AG4) let $`p\equiv59\bmod120`$ be prime and, if desired, impose $`p\equiv1\bmod49`$. On a positive lower proportion of either fixed progression one has, with absolute constants for this family,
```math
 \mathcal M(g_*)\ll \mathcal E_{\rm inv},\qquad
 \inf_{s\ge1}B_s(g_*)\ge\mathcal E_{\rm inv}
                      \gg 16^d c(1)R^2,\qquad p\le R\le p(3p+4).
                                                                        \tag{RC6}
```
Indeed (AG8) bounds $`\zeta_F(2)`$ and $`\sum_{v\mid2}q_v^{-1}`$ absolutely. The ramified primes lie above rational primes dividing $`p(3p+4)`$. The number of primes at each residue size $`q`$ is $`O(\sqrt q)`$ by (AG8), so
```math
 \sum_{v\mid\mathfrak r}\frac1{q_v}
          \ll 1+\sum_{\ell\mid 3p+4\ ;\ \ell\ {\rm prime}}\ell^{-1/2}.
```
For a fixed progression $`p\equiv a\bmod M`$, average over its primes up to $`x`$. For $`\ell\le x^{1/4}`$ coprime to $`6M`$, the condition $`\ell\mid3p+4`$ adds a single reduced congruence modulo $`M\ell`$. The prime number theorem in the fixed progression and the Brun–Titchmarsh inequality bound its proportion by $`C/(\ell-1)`$ once $`x`$ is sufficiently large in terms of $`M`$. Here $`C`$ is absolute since $`\log(x/(M\ell))\ge(\log x)/2`$ eventually. The weighted sum over these $`\ell`$ is bounded by the convergent series $`C\sum_{\ell}\ell^{-1/2}/(\ell-1)`$. The primes above $`x^{1/4}`$ dividing $`3p+4`$ contribute $`O(x^{-1/8})`$ because their number is bounded. The finitely many divisors of $`6M`$ contribute at most $`\sum_{\ell\mid6M}\ell^{-1/2}`$. Markov's inequality gives a bounded sum on at least half the primes for all sufficiently large $`x`$. [Montgomery and Vaughan, The large sieve, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf).

The same absolute bounds can hold while the first line's share of all unsigned coplanar returns tends to zero and its share of the signed arithmetic mass tends to one. In the progression including the condition at seven, impose the additional congruences $`3p+4\equiv\ell_j\bmod\ell_j^2`$ of (LP11) on a growing finite list of distinct primes $`\ell_j>7`$ chosen with $`\sum_j\ell_j^{-1/2}\le1`$. At each stage first fix that modulus and then let $`x`$ grow. The preceding absolute expectation bound is uniform over those stages because the divisors of the successive moduli have uniformly bounded reciprocal-square-root sum. One may therefore choose a strictly increasing sequence of primes obeying all the bounds. Along it the first unsigned share tends to zero by the density product in (LP11), while the second signed projection vanishes at seven and the arithmetic tail tends to zero. This yields (RC6) even under that separation of the two kinds of mass. The generating Salem numbers in this example tend to the plastic number. [The two-locus concentration and prescribed primes LP11](local-factors-and-angles-of-the-two-salem-projections.md#a-negligible-fraction-of-geometric-returns-can-carry-the-signed-mass).
