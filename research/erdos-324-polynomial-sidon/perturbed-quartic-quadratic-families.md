# Quadratic polynomial families for the perturbed quartic

[Erdős #324 research](README.md) · [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

Let $`f(X)=X^4+2X`$. Suppose that four polynomials in $`\mathbb Q[t]`$ of degree at most two give a nonconstant pair-sum identity for $`f`$. Suppose also that they are distinct and eventually nonnegative as $`t`$ tends to positive infinity. Then the identity has no specialization with all four inputs integral. This addresses polynomial parametrizations in degrees one and two. Isolated collisions and higher-degree families remain possible.

## The two gap polynomials

Order the inputs on the positive tail as $`x,x+g,y,y+h`$ with $`x+g\lt y`$. By strict increase the equal sums pair the outer inputs and the inner inputs, and strict convexity gives $`g\gt h\gt0`$ there. Put $`X=2x+g`$ and $`Y=2y+h`$. The identity is

```math
g(X^3+g^2X+4)=h(Y^3+h^2Y+4).
```

On the positive tail $`X\geq g`$ and $`Y\geq h`$, so there is no leading coefficient cancellation in each summand within parentheses. Therefore $`\deg g+3\deg X=\deg h+3\deg Y`$. With degrees at most two, this means $`\deg g=\deg h`$ and $`\deg X=\deg Y`$.

Constant gaps would give a nonconstant rational map from the projective line to the smooth [fixed-gap plane cubic](fixed-gap-curves.md). A genus-one curve admits no such map by Riemann–Hurwitz. The remaining gaps have degree one or two.

## The elliptic obstruction at a root of a gap

At an unshared root $`\theta`$ of $`g`$, the identity gives $`Y(\theta)^3+h(\theta)^2Y(\theta)+4=0`$. Setting $`z=-Y(\theta)`$ then gives a finite point $`(4/z,4h(\theta)/z)`$ on

```math
E:\quad v^2=u^3-16.
```

The same statement holds with the gaps and midpoints interchanged. The curve is Cremona $`432a1`$, with Mordell–Weil rank zero and trivial torsion. As an independent check, PARI/GP 2.19.1 on `ellinit([0,0,0,0,-16])` returns `[0,0,0,[]]` from `ellrank` and `[1,[],[]]` from `elltors`. The first two rank entries are unconditional lower and upper bounds from descent. [Cremona's data](https://raw.githubusercontent.com/JohnCremona/ecdata/master/allcurves/allcurves.00000-09999) · [PARI/GP documentation](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ellrank).

Thus a rational root of either gap must be shared. For a quadratic root, a point $`P`$ on $`E`$ over its quadratic field satisfies $`P+\overline P=O`$, since the sum is rational. Its second coordinate has trace zero and its first is rational. Consequently if $`g,h`$ are distinct irreducible quadratics up to scale, the trace of $`h`$ at a root of $`g`$ is zero, and vice versa.

Write $`g=A((t-\alpha)^2+\gamma)`$ and $`h=B((t-\beta)^2+\delta)`$ over $`\mathbb Q`$. At a root of $`g`$, the trace of $`h`$ divided by $`2B`$ is $`(\alpha-\beta)^2-\gamma+\delta`$. At a root of $`h`$, the reversed trace divided by $`2A`$ is $`(\alpha-\beta)^2-\delta+\gamma`$. Both zero would force $`\alpha=\beta`$ and $`\gamma=\delta`$, making the gaps proportional after all. For reducible gaps of equal degree at most two, equality of their sets of rational roots also gives proportionality. A reducible and an irreducible quadratic would have an unshared rational root. This proves that $`g,h`$ must be proportional in every remaining case.

## Proportional linear gaps

If the midpoints are affine, the [affine-family obstruction](linear-quartic-families.md) applies. Otherwise they are quadratic and the leading coefficient of the gap identity shows that $`g/h`$ is a rational cube. Write $`g=m^3 T`$, $`h=n^3 T`$ with coprime integers $`m\gt n\gt0`$, treating the nonconstant affine common factor $`T`$ as the parameter. With $`U=mX,\ V=nY,\ A=m^8,\ C=n^8`$, the identity is

```math
U^3-V^3+T^2(AU-CV)+4(m^3-n^3)=0.
```

The leading coefficients of $`U,V`$ are equal. If $`V-U`$ had degree one, the cubic difference would have degree five and all other terms degree at most four. Thus $`V-U=z`$ is constant. Zero is impossible by the constant term of the equation. Comparing degrees four, three, and two gives $`U=(A-C)T^2/(3z)-Az/(A-C)`$. The constant term therefore forces

```math
z^3=\frac{4(m^3-n^3)(m^8-n^8)^2}{m^{16}+m^8n^8+n^{16}}.
```

This rational number is never an integer. The integer $`m^4-m^2n^2+n^4\gt1`$ has a prime divisor $`p\ne2,3`$; coprimality also gives $`p\nmid mn`$. The residue $`m/n`$ has order 12 modulo $`p`$, as it is a root of the twelfth cyclotomic polynomial in characteristic prime to 12. It follows that $`p`$ divides the denominator of the displayed fraction and is coprime to its numerator. But at an integral specialization $`X,Y`$ would be integers, making $`z=nY-mX`$ an integer. This excludes integral specializations with linear gaps.

## Proportional quadratic gaps

Write $`g=mB,\ h=nB`$ with coprime integers $`m\gt n\gt0`$ and a quadratic polynomial $`B`$. Dividing by $`B`$ gives $`H(X,Y,B)=C_0`$, with $`C_0=-4(m-n)\ne0`$ and

```math
H(X,Y,B)=mX^3-nY^3+B^2(m^3X-n^3Y).
```

Let $`P`$ be the common vector of leading coefficients of $`(X,Y,B)`$, as a point of the plane cubic $`H=0`$. Here $`P`$ has $`X\geq mB\gt0`$ and $`Y\gt0`$. We first show that a parametrization of degree two would make $`6P=O`$ on that cubic, with origin $`O=[0:0:1]`$.

If the three coefficient vectors of $`(X,Y,B)`$ span a space of dimension at most two, restrict $`H`$ to that space. A homogeneous binary cubic over $`\mathbb C`$ factors into linear forms. Its value on the polynomial tuple is a nonzero constant, making every linear factor constant on the tuple. If two factors are independent, the tuple is constant. If all factors are proportional, the tuple is contained in an affine line. The same line conclusion holds if the original span has dimension one. An unbounded polynomial tuple in that line with positive ordered inputs on a tail gives an affine collision identity on a real ray of the line, excluded by the affine-family result.

Otherwise use the three coefficient vectors as a rational basis, with coordinates $`U,V,W`$ in which the parametrization is $`(t^2,t,1)`$. Homogeneity gives $`H-C_0 W^3=(UW-V^2)L`$ for a rational linear form $`L`$, since the left side vanishes on the conic. The plane cubic $`H=0`$ is smooth, as shown by the Weierstrass model below, so $`L`$ is nonzero and is not proportional to $`W`$. The line $`L=0`$ is a flex tangent at $`R=L\cap\{W=0\}`$, since $`H=C_0W^3`$ on that line. Thus $`3R=O`$. On $`W=0`$ the cubic restricts to $`-V^2L`$, so its intersection divisor is $`2P+R`$. The line rule for the group law gives $`2P+R=O`$, hence $`6P=O`$.

### The positive direction cannot have order dividing six

Put $`\rho=m/n\gt1`$, $`Z=m^3X-n^3Y`$, and $`A_0=n(m^8-n^8)`$. A Weierstrass model of $`H=0`$ is

```math
\eta^2=\xi^3-3\xi-(\rho^4+\rho^{-4}),\qquad
\xi=\frac{A_0Y/Z-n^6}{m^4n^2},\qquad
\eta=\frac{m^4A_0B/Z}{m^6n^3}.
```

Indeed $`m^8 B^2 Z=n m^8Y^3-(Z+n^3Y)^3`$. The displayed change is projective linear after homogenizing the Weierstrass equation, and carries $`O`$ to infinity. It is nonsingular since $`\rho^4+\rho^{-4}\gt2`$.

For a point satisfying $`X\geq mB\gt0`$ and $`Y\gt0`$, let $`b=B/X\in(0,1/m]`$ and $`r=Y/X`$. Then $`r^3+n^2 b^2r=\rho(1+m^2b^2)`$, with $`\rho^{1/3}\lt r\lt\rho`$ by evaluation at the two endpoints. In particular $`Z\gt0`$ and $`\eta\gt0`$. The positive solution $`r`$ increases with $`b`$, since the derivative with respect to $`b^2`$ is $`(\rho m^2-n^2r)/(3r^2+n^2 b^2)\gt0`$. Also $`\xi=(\rho^5r-1)/(\rho(\rho^3-r))`$ increases with $`r`$. It suffices to bound $`\xi`$ at $`b=1/m`$.

Let $`p=\rho^2,\ R=r/\rho,\ S=pR`$ at that endpoint. The equation for $`r`$ becomes $`p^2=(S^3+S)/2`$, with $`S\gt1`$. The Weierstrass coordinates are

```math
\xi=\frac{p^3R-1}{p(p-R)},\qquad
\eta=\frac{p^4-1}{p^2(p-R)}.
```

Since $`(p^3R-1)^2-p^2(p-R)^2=(p^4-1)(p^2R^2-1)`$, they satisfy

```math
\frac{4\xi\eta^2}{3(\xi^2-1)^2}
=\frac{4(p^3R-1)(p-R)}{3p(p^2R^2-1)^2}
=\frac{2(S^2+2)}{3(S^2+1)}\lt1.
```

Write $`e\gt2`$ for the unique real root of $`F(\xi)=\xi^3-3\xi-(\rho^4+\rho^{-4})`$. A real affine point of order three has $`x`$-coordinate $`x_3\gt e`$ satisfying

```math
G_3(\xi)=4\xi F(\xi)-3(\xi^2-1)^2=0.
```

This follows from the tangent formula $`x(2P)=x(P)`$. The polynomial has a unique such root because $`G_3(e)=-3(e^2-1)^2\lt0`$, $`G_3'=4F\gt0`$ above $`e`$, and the leading coefficient is positive. The preceding strict inequality gives $`\xi\lt x_3`$ at the endpoint, and hence throughout the region.

There is a single real point of order two, $`T_2=(e,0)`$, outside the region $`\eta\gt0`$. A real point of order six translates by $`T_2`$ to a point of order three. The chord formula gives its $`x`$-coordinate $`e+3(e^2-1)/(x_3-e)`$, which exceeds $`x_3`$. Indeed for $`d=\sqrt{3(e^2-1)}`$, integrating $`G_3'(e+u)=4u(u^2+3eu+3(e^2-1))`$ from $`0`$ to $`d`$ shows $`G_3(e+d)\gt0`$, so $`x_3-e\lt d`$. Thus $`\xi\lt x_3`$ excludes points of orders three and six as well. This contradicts $`6P=O`$ and rules out quadratic gaps.
