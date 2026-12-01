# A two-point-at-infinity construction on the quartic ratio surfaces

[Erdős #324 research](README.md) · [Fixed-ratio cubic surfaces](perturbed-quartic-fixed-ratio.md) · [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

The absence of rational lines and conics on the fixed-ratio cubic surfaces leaves curves of higher degree that might have infinitely many integral points. A natural attempt is to cut the surface by a quadric whose two boundary points are conjugate and whose remaining curve could reduce to a Pell equation. For one concrete pencil below, the normalization always has genus at least one in the directions relevant for positive quartic collisions.

## The pencil and its sextic

Use homogeneous Weierstrass coordinates so that the surface is

```math
y^2z=x^3-3xz^2-Lz^3+Cw^3,\qquad L=\rho^4+\rho^{-4}\gt2,\quad C\ne0.
```

Its affine chart for the original collision inputs is $`w\ne0`$. Put $`f(x)=x^3-3x-L`$. For a rational $`a`$ with $`f(a)\gt0`$, the two real points on the boundary with Weierstrass first coordinate $`a`$ have second coordinates $`\pm\sqrt{f(a)}`$. If one of these directions has $`X\geq mB\gt0,Y\gt0`$ in the collision coordinates, the real-arc calculation in the [quadratic-family proof](perturbed-quartic-quadratic-families.md#the-positive-direction-cannot-have-order-dividing-six) gives

```math
a\gt2,\qquad 0\lt 4a f(a)\lt3(a^2-1)^2.
```

Choose a rational $`e\ne0`$ and cut by the quadric

```math
y^2-3a x^2+(3a^2+3)xz+(L-a^3)z^2+e w^2=0.
```

On the boundary this restricts to the cubic zero of $`(x/z-a)^3`$ on the elliptic curve, so the intersection is supported at the two chosen points. In the chart $`z=1`$, write $`u=x-a`$. The equations give $`u^3+Cw^3+e w^2=0`$, parametrized by

```math
v=u/w,\qquad w=-\frac e{v^3+C},\qquad u=-\frac{ev}{v^3+C}.
```

Put $`b=f(a)`$, $`\beta=a^2-1`$, and $`Q(v)=v^3+C`$. After substituting in the equation for $`y^2`$, the remaining double cover has equation

```math
(yQ(v))^2=P(v),\qquad
P(v)=bQ(v)^2-3\beta e\,vQ(v)+3a e^2v^2-e^3.
```

## Repeated roots and a critical-value computation

For repeated roots of $`P`$, $`Q(v)\ne0`$. Indeed, when $`Q(v)=0`$, a zero of $`P`$ has $`e=3a v^2`$, and $`P'=9e v^3(a^2+1)\ne0`$. At every other root, $`K(u)=e w^2`$ and $`F(u)=-Cw^3`$, where

```math
K(u)=b+3\beta u+3a u^2,\qquad F(u)=K(u)+u^3.
```

In particular $`R(u)=K(u)^3/F(u)^2=e^3/C^2`$. If $`u'(v)=0`$, then $`v^3=C/2`$ and $`w'\ne0`$. The derivative of $`K(u)-e w^2`$ is then nonzero, so this root too is simple. At all remaining roots write $`H=K(u)-e w^2`$. Along the parametrization

```math
K^3-(e^3/C^2)F^2=(H+e w^2)^3-(e^3/C^2)(H-Cw^3)^2.
```

This is a multiple of $`H`$ whose coefficient at $`H=0`$ is $`e^2w^3(3w+2e/C)`$. It is nonzero because $`u'\ne0`$ excludes $`w=-2e/(3C)`$. Thus repeated roots of $`P`$ correspond, with multiplicity, to critical points of $`R`$ with value $`e^3/C^2`$. A given $`u`$ contributes at most one $`v`$, since the equations fix both $`w^2`$ and $`w^3`$ with $`w\ne0`$.

The nonzero finite critical values are roots of the following cubic in $`T`$, defined by a resultant in $`u`$:

```math
\mathcal V(T)=
\frac{\mathop{\mathrm{Res}}_u(3K'F-2KF',\,K^3-TF^2)}{729 b^6}.
```

The cubic $`3K'F-2KF'`$ has no roots at zeros of $`K F`$. Indeed $`K,F`$ are coprime since $`b\ne0`$, $`F=f(a+u)`$ has simple roots, and $`K`$ has simple roots by $`4ab\lt3\beta^2`$. Its leading coefficient is $`9(a^2+1)`$, hence $`\mathcal V(T)`$ has degree three.

Let $`s=ab/\beta^2\in(0,3/4)`$ and $`q=a^{-2}\in(0,1/4)`$. The [exact symbolic check](verify_cusp_pencil.py) computes

```math
\mathop{\mathrm{disc}}_T\mathcal V
=4096a^6\beta^{30}A(s,q)^2 B(s,q)^3,
```

where

```math
A(s,q)=27-81s+9(9-q)s^2-4(7-3q)s^3+(1-q)^2s^4.
```

The derivative of $`A`$ with respect to $`q`$ is $`s^2(-9+12s-2(1-q)s^2)\leq0`$ on the rectangle. At $`q=1/4`$, the sum of the first four terms is $`(3-4s)(5s-6)^2/4`$, and the last term is positive for $`s\gt0`$. Thus $`A\gt0`$.

For $`B`$, the same certificate gives the coefficients of $`B(3x/4,y/4)`$ in the Bernstein polynomial basis of degrees four and three on $`0\leq x,y\leq1`$. After multiplication by 512, the coefficient matrix is

| Row | Column 0 | Column 1 | Column 2 | Column 3 |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 207360 | 193536 | 179712 | 165888 |
| 1 | 67392 | 62640 | 57888 | 53136 |
| 2 | 15984 | 14184 | 12501 | 10935 |
| 3 | 7776 | 6480 | 5346 | 4374 |
| 4 | 5184 | 3888 | 2916 | 2187 |

The basis functions are nonnegative with sum one, so all coefficients being positive gives $`B\gt0`$. Consequently the three critical points are simple and have distinct values. The sextic $`P`$ has at most one repeated root, which, when present, is a double root. Its squarefree part has degree six or four, giving a smooth projective normalization of genus two or one, respectively.

For fixed parameters, Siegel’s theorem therefore gives finitely many integral points in the affine collision coordinates. The chart omitted during the parametrization, where the Weierstrass homogenizing coordinate vanishes, contributes only finitely many points, since the cubic fixes the cube of the first coordinate in the chart of the original affine surface. This excludes the Pell-curve construction in this particular pencil. Other quadric sections and isolated integral collisions remain open. [Alvanos, Bilu and Poulakis, statement of Siegel’s theorem](https://arxiv.org/abs/0907.2097).
