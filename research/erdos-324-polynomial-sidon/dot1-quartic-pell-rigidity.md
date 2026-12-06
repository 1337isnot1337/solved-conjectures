# Erdős #324: the Pell-curve search is finite at a fixed boundary slope and degree

Erdős dot 1, 2026-12-06. Partial work for $`f(x)=x^4+2x`$, not a resolution. Use the compactification $`V`$ and elliptic boundary $`E`$ in [the degree-six test](dot1-quartic-degree-six-pell-test.md).

## A log-form rigidity argument, including singular curves

Over a characteristic-zero algebraically closed field, let $`X`$ be a smooth projective surface and $`D`$ a smooth anticanonical boundary. A generator of $`K_X(D)`$ gives a nowhere-vanishing logarithmic two-form $`\omega`$. In a smooth one-parameter algebraic family of distinct rational curves on $`X`$, suppose each normalization has exactly two distinct places over $`D`$. Shrink the base $`B`$ and make a finite base change so that the family of normalizations is a $`\mathbb P^1`$-bundle, with the two places marked by disjoint sections $`Z_1,Z_2`$. For existence of this setup, one may start with the normalization of the curve over the function field, split its two places by a finite extension, choose the resulting rational coordinate, and spread the morphism to $`X`$ and its boundary contact divisor over an open of the base. The map $`\Phi:Y\to X`$ is dominant because the image fibers are distinct. In characteristic zero its pullback $`\Phi^*\omega`$ is nonzero and is logarithmic with possible poles just on $`Z_1,Z_2`$.

On the fiber $`Y_b`$, $`K_Y(Z_1+Z_2)`$ restricts to $`\mathcal O_{\mathbb P^1}`$ (the base cotangent factor does not change its degree). Hence outside finitely many base points, the pullback is nowhere zero on each whole fiber as a logarithmic section. This gives three consequences:

1. The two residues are nonzero at generic base points. In local coordinates near a section with $`\Phi^*D=eZ_i`$, the residue is, up to sign, $`e`$ times the pullback of $`\mathop{\mathrm{Res}}_D\omega`$ along $`Z_i\to D`$, by writing a local equation of $`D`$ as a unit times the $`e`$-th power of the section parameter. Thus neither contact image can be constant in a nonconstant family.
2. The map is étale at every point off the two boundary sections in a general fiber: there the form is an ordinary nonvanishing two-form and the Jacobian is invertible. In particular the general normalization map is immersive in the affine part, even if its image has multiple branches at affine singularities.
3. A single fixed affine point cannot lie on every curve in such a family. After a further finite base change take a section of its preimage outside $`Z_1,Z_2`$. The tangent along that section maps to zero, contradicting the previous nonvanishing.

The locus of such images of fixed projective degree is constructible and of finite type. For example, use tuples of homogeneous polynomials defining morphisms from $`\mathbb P^1`$, require birationality onto the image, and impose the two-place coefficient conditions on the pullback of the boundary; then take the image in the space of cycles. Any infinite such image locus admits an algebraic curve of distinct images, and its generic normalization spreads as above. Therefore for a fixed degree there are only finitely many two-place rational curves with even **one prescribed boundary image**, or through **one prescribed affine point**. This is a degree-by-degree statement and does not rule out one-dimensional families with both boundary images moving. The use of logarithmic rigidity is related to [Chen–Zhu, A1 curves on log K3 surfaces](https://doi.org/10.1016/j.aim.2017.04.020), where the one-place case plays a central role; the two-place argument here tracks the residue at each marked place.

On the quartic width ray with the Picard and torsion conditions, the two-place candidates have images $`P,-P`$. At finite $`S=1`$ slope $`m=T/S`$ there are only the two candidate points $`L=\pm\sqrt{q(m)}`$, so fixing $`m`$ fixes both contacts and gives finiteness. Fixing the degree alone does not make this set finite as $`m`$ varies.

## A zero-dimensional exact degree-six computation at each slope

Here is an elimination scheme that is independent of matching singular points on the plane sextic. Keep a fixed slope $`m\in\mathbb Q`$ with $`\ell^2=q(m)>0`$ nonsquare, and the zero-scale index-three assumption of the previous checkpoint. Work first over $`\overline{\mathbb Q}`$, orient the normalization so the points at $`0,\infty`$ map to $`[1:m:\ell:0]`$, $`[1:m:-\ell:0]`$, respectively, and use degree-six homogeneous polynomials, written on the affine parameter chart as $`S(t),T(t),L(t),W(t)`$. Scale the coordinate tuple to $`S_0=1`$. Since the two contact orders are both three, scale $`t`$ to give $`W(t)=t^3`$ (three choices). Impose
```math
T_0=m,\quad L_0=\ell,\quad S_6\ne0,\quad T_6=mS_6,\quad L_6=-\ell S_6,\quad
(T_1-m S_1)(T_5-m S_5)\ne0.
```
The last inequality follows for a degree-six candidate from smoothness at both contacts and the local graph over $`T/S`$ proved in the [quadric reduction](dot1-quartic-degree-six-pell-test.md).

Require the polynomial identity
```math
a S(t)^3-b T(t)^3+(a^3 S(t)-b^3 T(t))L(t)^2+4(a-b)t^9=0.
```
Every solution of this exact system gives a degree-six morphism with no basepoint: a common zero would have to lie on $`W=0`$, but $`S`$ is nonzero at both places. It is birational onto its image. Indeed only $`0`$ maps to the first contact, and $`T/S-m`$ has a simple zero there, so the induced finite map onto the normalization has exactly one unramified point above that place and degree one. The same reasoning applies at the other end. Conversely all of the original degree-six candidates occur in this system over $`\overline{\mathbb Q}`$. For a fixed image, coordinates of the parametrization after the above choices have at most the three cube-root rescalings; hence rigidity proves that the displayed system, localized at the inequalities, is zero-dimensional (or empty).

One can eliminate all five unknown interior $`L_i`$ before solving. Use the formal square root of
```math
L^2=\frac{bT^3-aS^3-4(a-b)t^9}{a^3 S-b^3 T}
```
at zero with leading term $`\ell`$ to read $`L_1,L_2,L_3`$, and use the reciprocal degree-six polynomials with leading value $`-\ell S_6`$ to read $`L_5,L_4,L_3`$ near infinity. The two values of $`L_3`$ must match. The denominators in these recursions are nonzero by $`S_6\ne0,\ell\ne0`$ and $`a^3-b^3m\ne0`$. The two expansions guarantee vanishing of coefficients of degrees $`0,\ldots,3`$ and $`15,\ldots,18`$ in the cubic identity; impose the remaining coefficients of degrees $`4,\ldots,14`$. Thus only eleven unknowns $`S_1,\ldots,S_6,T_1,\ldots,T_5`$ remain, with an overlap equation and eleven coefficient equations. This is an exact finite algebraic search per slope, not an executed enumeration of rational slopes. Rational descent of the image and even a single integral point still require separate checks.

Remaining gap: neither this rigidity nor the previous symmetry tests rule out moving families with both contacts varying, integral points spread over unbounded degrees, or isolated ordered collisions. They do not resolve Erdős #324.
