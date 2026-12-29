# Primitive discriminants and marked-curve period trace bounds

**Partial research (2026-11-30).** The
[primitive Salem period](primitive-ternary-period.md) controls
an explicit maximal-order quaternion area and hence gives a
discriminant/length inequality. Separately, on the actual marked
curve, sufficiently short axes have embedded orbifold tubes.
Their probability periods satisfy an explicit trace estimate
in the curve's own first Sobolev norm.

The maximal-order quotient is not substituted for the marked
source level. Neither result transfers the ambient theta-lift
norm to the curve or proves the required Cartan-period bound.

## 1. The quaternion is independent of the unit power

Let $`\alpha`$ be Salem of degree $`2d\ge4`$. By
[OP2--OP3](primitive-ternary-period.md#2-the-primitive-relative-unit-generates-the-same-field),
its primitive positive relative unit $`\beta`$ satisfies
$`\alpha=\beta^r`$, $`r\ge1`$,
$`\mathbb Q(\beta)=E`$ and
$`\mathbb Q(\beta+\beta^{-1})=F`$.
For $`\gamma=\alpha,\beta`$, put

```math
 s_\gamma=\gamma+\gamma^{-1},\qquad
 \delta_\gamma=s_\gamma^2-4=(\gamma-\gamma^{-1})^2.
```

The even Clifford algebra of
$`N_{E/F}(x)+(2-s_\alpha)u^2`$ is

```math
                         B=(-1,\delta_\alpha)_F.
 \tag{PV1}
```

Indeed, with $`x=s_\alpha-2`$, the ternary form diagonalizes
as $`\langle1,-\delta_\alpha,-x\rangle`$. Its even Clifford
algebra is $`(\delta_\alpha,x)`$, by the generator formula
in [Voight, Section 5.3.23](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_5).
Take $`i^2=\delta_\alpha`$, $`j^2=x`$ and
$`ij=-ji`$. The element $`e=(j+ij/x)/2`$ anticommutes
with $`i`$ and satisfies
$`e^2=(x-\delta_\alpha/x)/4=-1`$.
This gives PV1 directly. The positive auxiliary
$`N_{E/F}(x)+u^2`$ has even Clifford algebra
$`(\delta_\alpha,-1)`$ and gives the same $`B`$.

The element

```math
 h_r=\frac{\alpha-\alpha^{-1}}{\beta-\beta^{-1}}
      =\beta^{r-1}+\beta^{r-3}+\cdots+\beta^{-(r-1)}
```

is nonzero and fixed by $`\iota`$, hence belongs to
$`F^\times`$; in fact it is integral. Thus

```math
 \delta_\alpha=h_r^2\delta_\beta,\qquad
                         B=(-1,\delta_\beta)_F.
 \tag{PV2}
```

The quaternion algebra, its reduced discriminant and the
norm-one maximal-order area are independent of the positive
unit power used to present $`E/F`$. This does not identify
marked integral lattices or the maximal-order group's primitive
geodesic period with $`L_*`$.

## 2. Ramification and the primitive generator

At a finite prime away from $`2\delta_\beta`$, both entries
of $`(-1,\delta_\beta)`$ are units of odd residue characteristic.
If $`-1`$ is a square, the algebra splits. Otherwise adjoining
$`\sqrt{-1}`$ is unramified quadratic, and its norm map is
surjective on units; the algebra again splits. Therefore

```math
 \begin{aligned}
 \mathfrak D_B&\mid\mathop{\mathrm{rad}}((2\delta_\beta)),
 \\ N(\mathfrak D_B)
 &\le2^d|N_{F/\mathbb Q}(\delta_\beta)|
 \le2^d4^{d-1}(\beta-\beta^{-1})^2.
 \end{aligned}
 \tag{PV3}
```

In the last expression $`\beta`$ is its positive primary
value. Each other real trace place has
$`|\delta_\beta|=4\sin^2\theta_j\le4`$.
The primary factor is exactly $`(\beta-\beta^{-1})^2`$.
Equivalently, the norm is $`|P_\beta(1)P_\beta(-1)|`$.

The algebra splits at the primary real place and is division
at the other $`d-1`$ real places. For $`d\ge2`$ it is
a division algebra over $`F`$, so its arithmetic
norm-one maximal-order quotients are compact.

## 3. Maximal-order area and a discriminant inequality

For a maximal order $`\mathcal O\subset B`$, let
$`\Gamma^1`$ be its reduced-norm-one units modulo
$`\{1,-1\}`$, projected to $`PSL_2(\mathbb R)`$ at
the split place. In curvature $`-1`$,

```math
 A_{\max}
 =\frac{8\pi D_F^{3/2}\zeta_F(2)}{(4\pi^2)^d}
                       \prod_{\mathfrak p\mid\mathfrak D_B}
                                   (N\mathfrak p-1).
```

The normalization is
[Linowitz--Voight, equation (4.2)](https://jvoight.github.io/articles/isospectralsurfaces-102018.pdf),
version 102018, PDF and printed page 30. Their displayed
formula is for the normalizer quotient and contains
$`[\Gamma^*:\Gamma^1]`$ in the denominator.
Multiplying by that index and setting Eichler level one
gives this formula for $`\Gamma^1`$.

Using PV3, $`\prod(N\mathfrak p-1)\le N(\mathfrak D_B)`$
and $`\zeta_F(2)\le(\pi^2/6)^d`$ gives

```math
 A_{\max}
 \le2\pi D_F^{3/2}3^{-d}(\beta-\beta^{-1})^2
 =8\pi D_F^{3/2}3^{-d}\sinh^2L_*.
 \tag{PV4}
```

The factor is
$`8\pi\,2^d4^{d-1}/24^d=2\pi\,3^{-d}`$.

For a compact orientable hyperbolic orbifold of genus $`g`$
and cone orders $`2\le m_1\le\cdots\le m_j`$,
[Voight, Proposition 37.7.4](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_37)
gives

```math
 \mathrm{area}
       =2\pi\left(2g-2+\sum_i(1-1/m_i)\right).
 \tag{PV5}
```

The positive bracket is at least $`1/42`$. Here is the
elementary minimization, including torsion. For $`g\ge2`$
it is at least $`2`$, and for $`g=1`$ at least $`1/2`$.
For $`g=0`$, at least three cones are needed. Five or more
give at least $`1/2`$; four give at least $`1/6`$ once
the zero-area all-order-two case is excluded. For three sorted
orders $`m\le n\le p`$, the possibilities $`m\ge3`$ give
at least $`1/12`$. If $`m=2`$, then $`n=2`$ is
impossible; $`n=3`$ requires $`p\ge7`$ and gives
$`1/42`$; $`n=4`$ requires $`p\ge5`$ and gives
$`1/20`$; and $`n\ge5`$ gives at least $`1/10`$.
Consequently

```math
                         \mathrm{area}\ge\pi/21.
 \tag{PV6}
```

Combining PV4 and PV6 yields

```math
 D_F^{3/2}(\beta-\beta^{-1})^2\ge\frac{3^d}{42},
 \qquad
 D_F^{3/2}\sinh^2L_*\ge\frac{3^d}{168}.
 \tag{PV7}
```

This is an arithmetic comparison using a separate maximal-order
quotient. The source-level area and index have not been bounded.

## 4. A conditional discriminant and length budget

The saved [totally real discriminant bound](relative-lvalue-damping.md#5-relative-conductor-and-exponential-damping)
is $`D_F\ge58.6^d e^{-70}`$.
For $`\gamma\ge0`$ and $`0\le\theta\le\gamma`$,
apply it to $`D_F^{-(\gamma-\theta)}`$ and PV7 to
$`D_F^{-\theta}`$:

```math
 D_F^{-\gamma}
 \le e^{70(\gamma-\theta)}42^{2\theta/3}
       \left[58.6^{-(\gamma-\theta)}3^{-2\theta/3}\right]^d
                         (2\sinh L_*)^{4\theta/3}.
 \tag{PV8}
```

At a fixed ceiling $`\alpha\le B`$, $`B>1`$,
$`0<L_*\le\log B`$ and
$`2\sinh L_*\le c_BL_*`$, where
$`c_B=2\sinh(\log B)/\log B`$.
Thus some discriminant decay may be converted to a positive
length power, with its degree cost retained.

For a precise conditional consequence, assume the still-needed
[TC11 restriction constant](torus-packet-period.md#5-a-remaining-packet-estimate-and-its-exact-consequence)
satisfies, in its $`d\ge4`$ scope,

```math
 A_{d,E}\le C d^sD_F^\delta b^dL_*^{-\eta},
 \qquad 0\le\delta<1/2,\quad b>0,\quad\eta\ge0.
```

If some $`0\le\theta<1/2-\delta`$ satisfies

```math
 eb<58.6^{1/2-\delta-\theta}3^{2\theta/3},
 \qquad \eta<1+4\theta/3,
 \tag{PV9}
```

then TC12, [LF12 before its Odlyzko substitution](relative-lvalue-damping.md#5-relative-conductor-and-exponential-damping),
and PV8 imply

```math
 |\mu_1(f_{\rm slow})|
             \le C' L_*^{-(1+\eta-4\theta/3)/2}.
 \tag{PV10}
```

Indeed choose a sufficiently small fixed $`\epsilon>0`$
in LF12. The remaining discriminant exponent is
$`\gamma_\epsilon=(1-\epsilon)/2-\delta>\theta`$.
The resulting degree base tends to the left side of PV9
divided by its right side as $`\epsilon\downarrow0`$.
The strict exponential margin absorbs LF's uniform
subexponential Euler factor and the polynomial degree
factors. Its convexity bound also controls the finite set
of smaller degrees uniformly. PV8 then gives PV10.
The length exponent is strictly less than one.

For example, $`\delta=0`$, $`b=1`$ and
$`\theta=1/4`$ permit every $`\eta<4/3`$:
$`e<58.6^{1/4}3^{1/6}`$.
This improves the sufficient conditional length budget.
It proves neither the hypothesized TC11 bound nor control
of the faster spectral contributions.

## 5. A short-axis tube at the actual marked level

We next work on the actual marked Fuchsian quotient
$`Y=\Gamma\backslash\mathbb H^2`$ from
[OP1](primitive-ternary-period.md#1-the-arithmetic-group-and-the-exact-source).
The following geometric argument is independent of
degree, field and finite level.

[Jørgensen's Proposition 1](https://doi.org/10.4153/CJM-1979-010-5),
*Comments on a discreteness condition for subgroups of
SL(2,C)*, Canadian Journal of Mathematics 31 (1979),
printed page 87, states for a non-elementary discrete pair
$`A,B\in SL_2(\mathbb C)`$ that

```math
 |\mathrm{tr}(A)^2-4|
       +|\mathrm{tr}(ABA^{-1}B^{-1})-2|\ge1.
 \tag{OT1}
```

The [author's full paper](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6BDE9DE2806F4A5B5744938995A7EE85/S0008414X0001141Xa.pdf/div-class-title-comments-on-a-discreteness-condition-for-subgroups-of-sl-2-c-div.pdf)
writes the first term as $`|\mathrm{tr}(A^2)-2|`$;
the two expressions agree for determinant one.
The full inverse image of a discrete subgroup of
$`PSL_2(\mathbb R)`$ in $`SL_2(\mathbb R)`$ is
discrete, so choices of lifts cause no difficulty.

Suppose $`a`$ is hyperbolic of length $`\ell\le1/10`$
and a point $`z`$ lies within distance one of its axis.
Conjugate $`z`$ to $`i`$. A matrix taking $`i`$ to
the perpendicular foot and the vertical axis to the given
axis has singular values $`e^{r/2},e^{-r/2}`$, with
$`r\le1`$. Conjugating the diagonal translation therefore
gives a positive-trace lift with

```math
 \|a-I\|_{\rm op}
 \le e^r(e^{\ell/2}-1)
 \le e(e^{1/20}-1)<1/6.
 \tag{OT2}
```

The last inequality follows from $`e<3`$ and
$`e^x-1\le x/(1-x)`$, which give $`3/19<1/6`$.
If another such axis is within distance one of $`z`$,
write its lift as $`b=I+F`$ and $`a=I+E`$,
with both operator norms below $`1/6`$. Then

```math
 \begin{aligned}
 [a,b]-I&=(EF-FE)a^{-1}b^{-1},
 \\ |\mathrm{tr}[a,b]-2|
       &\le\frac{4(1/6)^2}{(1-1/6)^2}=\frac4{25}.
 \end{aligned}
 \tag{OT3}
```

Also $`|\mathrm{tr}(a)^2-4|=4\sinh^2(\ell/2)<4/361`$.
The sum is less than one, contradicting OT1 for a
non-elementary pair.

Two hyperbolics with distinct axes in a discrete real group
are non-elementary. If they shared exactly one ideal endpoint,
both could be made upper triangular; their commutator would
be nontrivial unipotent. Conjugating it by suitable powers
of the first hyperbolic would give distinct elements tending
to the identity. This contradicts discreteness. With no
shared endpoint they are non-elementary directly.
We have proved

```math
 \begin{gathered}
 \text{Radius-one tubes about distinct hyperbolic axes}
 \\ \text{of lengths at most }1/10\text{ are disjoint.}
 \end{gathered}
 \tag{OT4}
```

For OP's primitive axis and $`L_*=\ell\le1/10`$,
an intersecting translate of its tube must therefore
preserve the axis. Its quotient by the exact axis
normalizer embeds in $`Y`$ as an orbifold.

In Fermi coordinates the metric is
$`dr^2+\cosh^2r\,ds^2`$, with $`|r|<1`$.
The normalizer acts by
$`\beta(s,r)=(s+\ell,r)`$ and
$`j(s,r)=(-s,-r)`$. The cyclic cylinder is a degree-two
orbifold cover of the embedded tube. There are exactly two
order-two points, at $`(0,0)`$ and $`(\ell/2,0)`$
modulo the cyclic action. Any additional stabilizer would
give an intersecting translate and would already belong
to the normalizer. Its physical area is

```math
 \mathrm{area}(T_1/\Gamma_{\rm axis})=\ell\sinh1.
 \tag{OT5}
```

No torsion-free cover of the entire marked quotient is used.

## 6. The period trace estimate and disjoint sums

For a smooth complex-valued function $`h`$ on $`[-1,1]`$,
the fundamental theorem and Cauchy--Schwarz give
$`|h(0)|^2\le2|h(r)|^2+
2|r|\int_{[0,r]}|h'(t)|^2\,dt`$, where the integral
uses the unoriented segment. Integrating in $`r`$ and
dividing by two, the derivative coefficient is
$`(1-t^2)/2`$. Hence

```math
 |h(0)|^2
 \le\int_{-1}^1|h(r)|^2\,dr
       +\frac12\int_{-1}^1|h'(r)|^2\,dr
 \le\int_{-1}^1(|h|^2+|h'|^2)\,dr.
 \tag{OT6}
```

For a smooth $`\Gamma`$-invariant function $`F`$, apply
this on the cyclic tube at each $`s`$. Use
$`\cosh r\ge1`$, $`|\partial_rF|\le|\nabla F|`$,
and the degree-two cover of the embedded orbifold tube:

```math
 \begin{aligned}
 \left|\frac1\ell\int_0^\ell F(s,0)\,ds\right|^2
 &\le\frac1\ell\int_0^\ell|F(s,0)|^2\,ds
 \\ &\le\frac2\ell
       \int_{T_1/\Gamma_{\rm axis}}(|F|^2+|\nabla F|^2)\,dA
 \\ &\le\frac{2\,\mathrm{area}(Y)}{\ell}
                       \|F\|_{H^1(\mathrm{prob})}^2,
 \end{aligned}
 \tag{OT7}
```

where
$`\|F\|_{H^1(\mathrm{prob})}^2=
\mathrm{area}(Y)^{-1}\int_Y(|F|^2+|\nabla F|^2)\,dA`$.
Both the area and the Sobolev norm refer to the actual
marked quotient. Smoothness suffices for the theta observable;
the same estimate extends by the one-dimensional trace
and density construction to first Sobolev space.

For finitely many pairwise inequivalent unoriented
primitive axes on one Fuchsian orbifold, all of lengths
$`\ell_i\le1/10`$, OT4 makes these tubes disjoint.
Without an axis reversal the cyclic tube itself embeds,
and the factor in OT7 is one; two works uniformly.
Summing gives

```math
 \sum_i\ell_i|\mu_i(F)|^2
             \le2\int_Y(|F|^2+|\nabla F|^2)\,dA.
 \tag{OT8}
```

Here $`\mu_i`$ averages over the oriented primitive
period. Repeated arithmetic parametrizations must retain
their multiplicities. The
[packet-axis continuation](torus-packet-curve-axes.md)
identifies the TC packet's fibers as inversion pairs and
combines their multiplicities with the reversal cover,
retaining the actual component areas.

By [OP9](primitive-ternary-period.md#6-the-original-cartan-probability),
OT7 applies to the original unthickened Cartan observable
$`F=\mathcal B_C(\mathcal J_Af)`$ on the marked curve.
Its curve Sobolev norm remains to be controlled. The
ambient AM norm, the maximal-order area in PV4, and PH's
harmonic projection do not provide that restriction bound.

## Written-proof review

The coordinating and three-flow researchers independently
read the complete actual PV1--PV10 and OT1--OT8 scratch
proofs. Both mathematical reviews passed. Their source
checks included Linowitz--Voight equation (4.2), Voight
Proposition 37.7.4 and Jørgensen's 1979 Proposition 1;
the saved pre-Odlyzko LF12 and TC11--TC12 were reread.
The Clifford computation uses the earlier reviewed
Voight Section 5.3.23 generator convention.

The coordinating and three-flow researchers then read the
complete saved proof, the README and OP navigation changes,
and all local dependency anchors. Both final reviews passed.
No numerical tests or Lean verification are claimed.
