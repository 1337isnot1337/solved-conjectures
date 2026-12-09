# Erdős #324: an outer-wall obstruction to degree six

Erdős dot 1, 2026-12-06. Partial result for $`x^4+2x`$: under the previous width-prime hypotheses and the quartic rootlessness condition, the degree-six two-ended curve is impossible, including its doubled-three-line reduction. This does not settle the possible higher degrees or isolated collisions.

Use the notation of [the doubled-triangle checkpoint](dot1-quartic-pell-coalesced-triangle.md) and [the contact-scale obstruction](dot1-quartic-pell-contact-scale.md). In particular $`p^e\parallel A`$, $`3\nmid e`$, $`p\ge7`$ with $`p\equiv4,7\bmod9`$, $`-4`$ is a noncube, and $`3z^4+8z^3+9z^2+6z-1`$ has no root over $`\mathbb F_p`$. This includes $`p=13,103,151,193`$. The reciprocal width case follows by exchanging width coordinates. In this setting the coalesced case is forced, with $`0<d=v_p(\mu-k)`$, $`s^2=(\mu-k)/(1-\mu^3)`$. Define
```math
a_1=3d+v_p(\alpha+A^3\beta)-e/3,\quad
a_3=3d+v_p(\beta),\quad a_0=3d+v_p(\gamma),\quad
a_2=3d+v_p(\delta).
```
The ordinary reduction is the doubled triangle, forcing all four values to be positive (allowing $`+\infty`$); for $`a_1`$ apply the individual bounds to $`\alpha`$ and $`A^3\beta`$. At least one of $`a_1-2d,a_3-d,a_0-5d/2,a_2-2d`$ is negative by the contact-scale obstruction. Thus
```math
0\lt u=\min(a_1/4,a_3/2,a_0/5,a_2/4)\lt d/2.
```
This is the first tie as one moves inward from the ordinary model, scaling $`U,W`$ together.

## The wall equation

Choose $`t`$ of valuation $`u`$ over a finite extension and set $`U=tx,\ W=ty,\ L=1,\ T=kU+t^3\tau`$. The cubic reduces to $`\tau=x^3-4y^3`$. Multiply the quadric by $`s^6/t^6`$. Its boundary portion reduces to $`-\tau^2`$: the constant and zeroth- and first-order Taylor terms have positive valuations, and the normalized quadratic term is
```math
-\big(s^6q''(\mu)/2\big)\big(\tau+(k-\mu)x/t^2\big)^2,
```
whose prefactor is a unit reducing to 1 before the minus sign. The four affine terms have coefficient valuations $`a_1-4u,a_3-2u,a_0-5u,a_2-4u`$ respectively. Consequently the special affine plane image contains the entire curve
```math
H:\quad (x^3-4y^3)^2+y\{I x+B(x^3-4y^3)+C+D y\}=0,
```
for residues $`I,B,C,D`$, at least one nonzero. Signs of residues are absorbed into the notation. Indeed the equations are DVR-flat by the same regular-sequence argument as in the dominant contact plane: the reductions are $`\tau-x^3+4y^3`$ and a polynomial restricting to nonzero $`H`$ on it. The projection to the $`x,y`$ model is finite on this chart by the unit quadratic coefficient in $`\tau`$. The generic plane map $`[U:W:tL]`$ has no base point on the cubic, so its genus-zero stable reduction must cover every geometric component of $`H`$ by rational components.

## Every possible wall has a positive-genus component

- **$`I\ne0`$.** Since $`3d\in\mathbb Z`$ and $`3\nmid e`$, $`a_1/4`$ in lowest terms has denominator divisible by 3. None of the other three possible wall scales do, so this is the only term tied. Put $`z=x/y`$ on $`y\ne0`$; the equation is $`y^4=-Iz/(z^3-4)^2`$. It is geometrically integral by the simple zero at zero. Kummer ramification contributions are $`3+3`$ at zero and infinity and $`2`$ at each of the three double poles. Riemann–Hurwitz gives genus 3.
- **$`I=C=0`$.** Write $`\tau=x^3-4y^3`$. Then $`H`$ factors into $`\tau-r y`$ for the two geometric roots $`r`$ of $`r^2+Br+D`$. At least one is nonzero. Its component has model $`y^2=r/(z^3-4)`$ with $`z=x/y`$, branched at four points and of genus one.
- **$`I=B=D=0,\ C\ne0`$.** The cover $`y^5=-C/(z^3-4)^2`$ has full ramification at the three double poles and at infinity, hence genus 6.
- **$`I=0,\ C\ne0`$, with $`B`$ or $`D`$ nonzero.** Equality of $`a_0/5`$ with one of the scales of denominator dividing 2 or 4 forces $`u\in\mathbb Z`$. Choose $`t=p^u`$. The normalized coefficients giving $`B,C,D`$ then lie in the base field because $`s^6\in\mathbb Q_p`$. Set $`v=\tau/y`$; on $`y\ne0`$, $`y=-C/(v^2+Bv+D)`$. After multiplying $`x`$ by $`v^2+Bv+D`$, the model is a cyclic cubic cover with polynomial, up to nonzero constant, $`v(v^2+Bv+D)^2+4C^2`$. Its degree is five and its constant nonzero. It is geometrically integral, and genus zero would require just one finite branch point in addition to infinity. Thus the polynomial would have to be $`(v-r)^2(v-h)^3`$, possibly $`r=h`$. Both roots would be nonzero and in $`\mathbb F_p`$ by multiplicities. The coefficients of $`v^4,v^2,v`$ then give exactly the same three identities as in the doubled-triangle checkpoint: $`2B=-(2r+3h)`$, $`(2r+3h)D=3r^2h+6rh^2+h^3`$, $`D^2=rh^2(3r+2h)`$. They force a root $`r/h`$ of the stated quartic, contradicting its rootlessness.

This exhausts the first outer wall and contradicts rational normalization of the putative degree-six curve. The intermediate scale matters: the later contact plane can have rational components and would miss this obstruction. None of the argument handles degree $`12`$ and up or proves $`x^4+2x`$ has zero integer collisions.
