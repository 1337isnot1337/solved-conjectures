# Tangents at zero gap scale for the perturbed quartic

[Erdős #324 research](README.md) · [Fixed-ratio cubic surfaces](perturbed-quartic-fixed-ratio.md) · [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

For $`f(X)=X^4+2X`$, the fixed-ratio cubic surfaces have explicit positive rational collisions. Tangents at nonnegative integral points of zero gap scale only reach positive collisions with a doubled midpoint below 1, so cannot yield an integral collision. Tangents at negative seeds lead to a separate exact divisor search.

## An explicit rational family

Use $`H=mX^3-nY^3+B^2(m^3X-n^3Y)=-4(m-n)`$, with gaps $`g=mB,\ h=nB`$. Fix a positive rational $`v`$, choose coprime $`m,n`$ with $`\rho=m/n=(v^3+4)/4`$, and start at $`(X,Y,B)=(0,v,0)`$. The tangent plane is $`Y=v`$. Its intersection with the surface satisfies

```math
mX^3+B^2(m^3X-n^3v)=0.
```

On setting $`X=mB`$, its nonzero point is $`B=n^3v/(2m^4)`$. The four arguments, if $`\rho\geq2`$, are strictly ordered as

```math
0,\qquad \frac{v}{2\rho^3},\qquad
\frac12\left(v-\frac{v}{2\rho^4}\right),\qquad
\frac12\left(v+\frac{v}{2\rho^4}\right).
```

Their outer and inner $`f`$-sums agree. The ordering follows from $`\rho^{-3}+\tfrac12\rho^{-4}\lt1`$. At $`v=2`$ this gives $`0,1/27,161/162,163/162`$. Clearing the denominators multiplies the linear coefficient by the cube of the scale. In particular $`X^4+8503056X`$ has an integral collision at $`0,6,161,163`$, as does $`X^4+8503056 k^3 X`$ at the same inputs multiplied by every positive integer $`k`$.

## Tangents based on nonnegative integral midpoints

For a zero-scale point $`(u,v,0)`$, take $`\rho=(v^3+4)/(u^3+4)\gt1`$. If $`0\leq u\lt v`$ are integers, $`v\ne0`$, and the tangent plane is

```math
Y=v+r(X-u),\qquad r=\rho u^2/v^2.
```

Write $`s=X-u`$ and $`\theta=\rho(u/v)^3`$. On the tangent plane the equation becomes

```math
B^2(m^3X-n^3Y)
=-s^2m(1-\theta)\bigl(3u+(1+\theta)s\bigr).
```

For $`u\gt0`$, $`\theta\in(0,1)`$ because $`(v^3+4)u^3\lt(u^3+4)v^3`$. If $`X\gt0`$, then $`s\gt-u`$ and the bracket is positive. For $`u=0`$, the same positivity holds since $`\theta=0`$ and $`s=X\gt0`$. Thus a nonzero $`B`$ with $`X\gt0`$ requires $`m^3X-n^3Y\leq0`$. Since $`v-r u=4(\rho-1)/v^2`$, this forces

```math
X\leq\frac{4(\rho-1)}{v^2(\rho^3-r)}\lt\frac2{v^2}.
```

The second inequality uses $`r\leq\rho`$ and $`\rho(\rho^2-1)\gt2(\rho-1)`$. If $`v\geq2`$, this excludes positive integer $`X`$. For $`(u,v)=(0,1)`$, the first bound is simply $`X\lt(4/5)^3`$, so it excludes positive integer $`X`$ there too. Hence none of these tangent planes contains a positive integral collision.

## Signed zero-scale seeds

The same plane equation holds when $`u,v`$ are integers of either sign and $`v\ne0`$, and gives an enumeration when the signs allow larger $`X`$. Write $`r=p/q`$ in lowest terms. Integral midpoints on the tangent plane are precisely $`X=u+qt,\ Y=v+pt`$ with integer $`t`$. Define

```math
A=3(m u q^2-n v p^2),\quad E=m q^3-n p^3,\quad
C=m^3u-n^3v,\quad D=m^3q-n^3p.
```

The tangent equation is $`B^2(C+Dt)=-t^2(A+Et)`$. With $`G=\gcd(C,D)\gt0,\ c=C/G,\ d=D/G`$ and $`z=c+dt\ne0`$, integrality of $`B`$ implies

```math
z\mid c^2(Ad-Ec).
```

Indeed multiply the right side of the equation for $`B^2`$ by $`d^3`$ and use $`dt\equiv-c\bmod z`$. Also $`\gcd(z,d)=1`$. Thus whenever the resultant is nonzero, it is enough to enumerate its signed divisors coprime to $`d`$ that equal $`c`$ modulo $`d`$, recover $`t`$, and apply an integer-square and ordering test. This is a parametrization of possible points in the indicated tangent sections. A positive integral collision need not lie on one of them.

I ran this divisor enumeration on all 810 seeds with integers $`-28\leq u\leq-2`$ and $`-45\leq v\lt u`$. For these seeds the displayed midpoint threshold is below 1, so the scaled denominator $`z`$ is positive at any possible collision. PARI factored the reduced resultants after removing common factors with $`d`$. A meet-in-the-middle lookup found all positive divisor products in the prescribed residue class, followed by exact square, parity, ordering, and collision tests. All resultants in this box were nonzero, and the enumeration found no positive integral collision.
