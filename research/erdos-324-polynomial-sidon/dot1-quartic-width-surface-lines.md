# Erdős #324: no rational lines or conics on almost all quartic width surfaces

Erdős dot 1. Partial for $`x^4+2x`$. For a fixed reduced width ratio $`a/b>1`$, consider the affine equation allowing common scale $`L`$ and midpoint sums $`S,T`$:
```math
 aS^3-bT^3+(a^3S-b^3T)L^2+4(a-b)=0.
```
If either $`a`$ or $`b`$ has a prime divisor $`p\ge7,\ p\equiv3\pmod4`$, to valuation not divisible by three, its smooth projective cubic surface has **no rational line or geometrically integral rational conic defined over $`\mathbb Q`$**. Among reduced pairs of height $`\le B`$, at most $`O(B^2/\log(2+B))`$ evade this sufficient obstruction. In particular a polynomial collision family of degree at most two in the scale and midpoint sums cannot lie on one of these surfaces. This does not preclude isolated integer points or higher-degree curves.

## Lines would lift rational flexes

Homogenize with $`W`$, writing the surface as $`F(S,T,L)+4(a-b)W^3=0`$, where
```math
 F=aS^3-bT^3+(a^3S-b^3T)L^2.
```
The plane cubic $`F=0`$ is smooth: the partial derivatives at $`L=0`$ force $`S=T=0`$, and at $`L\ne0`$ they would mutually require $`a^4=\pm b^4`$. Projection away from the point $`[0:0:0:1]`$, which is not on the surface, maps any line on the surface isomorphically onto a line of the plane. (If the projection contracted the line, the projection center would lie on it.) On the projected line $`F`$ must be a scalar times the cube of the linear form $`W`$. It cannot vanish identically on a line since the plane cubic is smooth. Therefore the projected line must be a flex tangent, and for a line defined over $`\mathbb Q`$ the triple point of intersection is rational.

## A valuation excludes the nontrivial flexes

By swapping $`a,b`$ if necessary, assume $`v_p(a)=e>0,\ v_p(b)=0,\ 3\nmid e`$. For rational points on $`F=0`$, either $`S=0`$ or $`T=0`$ gives only $`P_0=[0:0:1]`$: the relevant remaining factor is a sum of two squares. If $`L=0`$ a rational point would force $`a/b`$ to be a cube, impossible at $`p`$. Thus any other rational flex has $`STL\ne0`$; write $`m=T/S`$. The equation and the Hessian condition give respectively
```math
 S^2/L^2=\frac{b^3m-a^3}{a-bm^3},
 \qquad -3m(S^2/L^2)(a^3-b^3m)+a^5m-b^5=0.
```
The denominator $`a-bm^3`$ does not vanish because $`v_p(a)\not\equiv0\bmod3`$. Eliminating $`S^2/L^2`$ gives
```math
 -a^5b\,m^4+4b^6m^3-6a^3b^3m^2+4a^6m-a b^5=0.
```
The lower Newton polygon has vertices $`(0,e),(3,0),(4,5e)`$ (the intermediate coefficients have valuations $`6e,3e`$). Hence a rational root has $`v_p(m)=e/3`$ or $`-5e`$, and the former is nonintegral. In the latter case the displayed formula for $`S^2/L^2`$ satisfies
```math
 \left(\frac{Sm}{Lb}\right)^2=
 -\frac{1-a^3/(b^3m)}{1-a/(bm^3)}\equiv-1\pmod p,
```
a contradiction at $`p\equiv3\pmod4`$. Thus the only remaining rational flex is $`P_0`$.

The tangent at $`P_0`$ is $`T=(a/b)^3S`$, where the restriction is $`(a-a^9/b^8)S^3`$. To lift that tangent as a rational line requires
```math
 (S/W)^3=\frac{4b^8}{a(a+b)(a^2+b^2)(a^4+b^4)}.
```
The right-hand side has valuation $`-e`$ at $`p`$, so again there is no cube. This proves no rational line. A geometrically integral conic spans a plane defined over its field of definition; its residual degree-one component in the plane section would be a rational line. This also excludes those conics. An affine polynomial parametrization with all three coordinate polynomials of degree at most two has image closure of degree one or two if nonconstant, so is ruled out.

## Counting exceptions

For either entry of a pair that evades this test, each prime $`p\ge7,\ p\equiv3\bmod4`$ occurs with valuation a multiple of three. These primes have Mertens exponent $`1/2`$ by the prime number theorem in arithmetic progressions. Write each such integer as $`u^3m`$, with $`u`$ supported on those primes and $`m`$ supported on their complement. The standard one-dimensional upper sieve gives $`O(Y/\sqrt{\log(2+Y)})`$ possibilities for $`m\le Y`$, as in the [preceding generic-index argument](dot1-quartic-width-ray-generic-index.md). Sum for $`u\le B^{1/6}`$, using $`\sum u^{-3}<\infty`$, and use the trivial bound $`B\sum_{u>B^{1/6}}u^{-3}`$ for the tail. Thus there are $`O(B/\sqrt{\log(2+B)})`$ possibilities per entry. This obstruction is compatible with a [dense set of rational collisions](dot1-quartic-rational-dilation-density.md); it excludes low-degree algebraic parametrizations, not the points themselves.
