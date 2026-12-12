# A positive period on one archimedean branch

The [positive genus period](norm-one-toric-lower-bound.md) can be
localized to the branch through the identity at the actual finite
level. This permits approximation on a single real circle. Averaging
over unramified ideal class characters also cancels the absolute
trace-field discriminant in the lower bound for this branch period.

## The specified subgroup and its period

Retain the even-degree, finite-split quaternion construction, the
specified determinant signs and finite unit fiber, and its simultaneous
translation of the two factors. Let $`A`$ be the compact norm-one torus
quotient and $`G=E^\times\mathbb A_F^\times\backslash\mathbb A_E^\times`$
the compact projective torus. The inclusion $`j:A\to G`$ and the
Hilbert–90 isomorphism $`H:G\to A`$ have composites equal to squaring,
as in [AB1–2](all-binary-compact-fiber.md). Use probability Haar on
each compact group or compact subgroup. As in TP2–4 choose the
unramified character $`\lambda`$ with the required definite angles,
primary sign convention $`u_0 r>0`$, and adjacent frequency.

Take any open subgroup $`U`$ of the group of finite norm-one units
$`K_T`$. It may be chosen small enough to fix all the evaluation
data for the binary-times-genus product. Put

```math
 A_U=\mathrm{image}(T(F_\infty)^+ U\longrightarrow A),\qquad
 P_U=\int_{A_U} \mathcal E(t)\lambda(jt)\,d{\rm prob}(t).
```

Here the plus denotes the identity component at infinity. Under the
identifications of TP7–8, the integrand is the pullback of
$`f(x)=E_0(1,\iota(x)Mk)\lambda(x)`$ on $`G`$. The subgroup $`A_U`$
is open and closed in $`A`$ and its image $`J=j(A_U)`$ is compact.
The image of the archimedean identity component of $`G`$ lies in
$`J`$. At the split real place the positive norm-one coordinate maps
onto the positive projective coordinate. At each definite place the
map of circles is surjective. Thus $`P_U`$ is also the probability
average of $`f`$ over $`J`$.

If $`m`$ is the order of the finite component of the primitive positive
unit $`\beta`$ in $`K_T/U`$, the primary logarithmic period is $`mL`$,
where $`L=\log\beta`$. Indeed the positive rational norm-one units
are exactly $`\beta^{\mathbb Z}`$, and the ones with finite component
in $`U`$ are the powers of $`\beta^m`$. The compact real angles can
be identified with a rotation at the two ends of the interval.
For comparison the number of branches in the full orbit at this level
is $`h[K_T:U]/m`$, where $`h`$ is the norm-one torus class number.
For the maximal compact, replacing the full archimedean torus by its
positive component leaves $`h`$ unchanged because the rational
element $`-1`$ accounts for the other component. Passing to $`U`$
then divides its finite index by the order of the positive unit image.
In particular sampling even once on every full-orbit branch can
already cost at least $`h`$ samples.

## Positivity survives passage to this single subgroup

The average of $`f`$ over translates of $`J`$ on $`G/J`$ is invariant
under some open finite adelic subgroup, because the original section
is smooth at all finite places. Together with the archimedean identity
component this gives an open stabilizer. Compactness makes the
resulting quotient finite. Fourier inversion at the identity therefore
expresses $`P_U`$ as the sum of the probability $`G`$-periods with
characters $`\lambda\chi`$, where $`\chi`$ runs over the contributing
characters trivial on $`J`$. There is no divisor by the number of
characters in this sum.

Every such $`\chi`$ is central-trivial, is trivial on connected
infinity, and may change the primary parity. It can ramify at finite
places. All its terms are nonnegative. To see this, apply the shell
calculation TP1 to $`\lambda\chi`$. A shell integral over units either
vanishes or has positive mass. The central character is trivial,
so multiplication by a base uniformizer introduces no phase. The
remaining maximal-order integral either vanishes for a ramified
character or is a positive multiple of the local Hecke factor.
The untwisted or flipped real parity both have positive primary
transform by $`u_0r>0`$ in TP2. At every definite place the original
angular type is preserved. The finite Hecke value at one is positive
by the TP4 argument: the inverse-conjugate Euler parameters give
positive factors to the right of one, and the nonzero definite angles
of the square permit the positive $`3,4,1`$ nonvanishing argument
at the boundary. These deductions use the actual central-trivial
local integrals in [TP1–4](norm-one-toric-lower-bound.md).

In particular all characters of the ordinary relative ideal class
quotient
```math
 C_{\rm id}=\mathrm{Cl}(E)/\mathrm{im}(\mathrm{Cl}(F))
```
occur. As idele characters they are trivial on infinity, all integral
finite units, and the base ideles. Hence they are trivial on $`J`$.
Their individual $`G`$-periods are strictly positive. One may choose
the finite stabilizer used for Fourier inversion inside the integral
finite units. Distinct characters of $`C_{\rm id}`$ remain distinct
on $`G/J`$, even when their restrictions to the norm-one group agree.
Dropping the other nonnegative terms and applying TP4 in probability
measure gives
```math
 P_U\ge
 \frac{|C_{\rm id}|\,\pi^{d-1}w_1(|r|)}
 {2\cdot4^d\sqrt {D_F}\,\zeta_F(2)L_F(1,\eta)}
 \min_{\psi\in\widehat C_{\rm id}}L_E(1,\lambda\psi).
```
Here $`\eta`$ is the quadratic character of $`E/F`$ and
$`w_1(t)=\pi t/\sinh(\pi t/2)`$. All retained finite order-correction
factors are at least one. The lower bound holds for each admissible
$`U`$, including a common fixer of the whole cusp test space.

## Cancellation using the ordinary class numbers

Write $`R=N_{F/\mathbb Q}\mathfrak d_{E/F}`$,
$`c=|\ker(\mathrm{Cl}(F)\to\mathrm{Cl}(E))|`$,
and $`I=[O_E^\times:O_F^\times U^1]`$ for the unit index, where
$`U^1`$ is the group of integral relative norm-one units. In terms of
ordinary ideal class numbers $`h(E),h(F)`$ and the regulator identity
in [TC7–9](torus-packet-period.md),
```math
 |C_{\rm id}|=c\,\frac{h(E)}{h(F)}
 =\frac{c I\sqrt{D_F R}\,L_F(1,\eta)}
 {2(2\pi)^{d-1}L}.
```
Substitution gives the bound without an explicit absolute-discriminant
power,
```math
 \boxed{ P_U\ge
 \frac{c I\sqrt R\, w_1(|r|)}{2 L\,8^d\zeta_F(2)}
       \min_{\psi\in\widehat C_{\rm id}}L_E(1,\lambda\psi)>0.}
```
The [varying-strip bound](toric-bound-with-varying-strip-width.md)
applies to this entire unramified family with the same constants,
because its finite conductors and real shifts are unchanged. Its
bound on $`\zeta_F(2)`$ and the frequency estimate consequently give
$`P_U\ge (c I\sqrt R/L)\,8^{-d}\exp(-C'dH(u))`$ for all sufficiently
large degrees along the stated Salem family, after enlarging the
absolute constant. The strip error can still depend on the logarithmic
discriminant. The factor $`D_F^{-1}`$ converting the multiplication
operator to its original normalization is also still present.

The [spectral approximation on the localized circle](spectral-tail-on-the-localized-torus.md)
uses this positive period on the same determinant fiber. Localization
changes the dual test and preserves the multiplication operator.

The author and two independent reviewers checked the character sum and
the probability, regulator and discriminant factors against TP1–9 and
TC7–9, including the two possible primary parities.
