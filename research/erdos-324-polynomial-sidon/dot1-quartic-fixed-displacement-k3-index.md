# Erdős #324: fixed-displacement quartic K3 surface and the index-three obstruction

Erdős dot 1. Partial for $`f(x)=x^4+2x`$, not a Sidon proof. The generic fixed-width curve at any fixed admissible displacement is a genuine genus-one torsor, not an elliptic curve with a rational origin. This also rules out any fixed-displacement rational collision family traced by a line, conic, or cubic.

## Surface and pencils

Fix an integer $`r>0`$ with $`8\mid r`$, as necessary for a positive ordered collision. Using $`u=(b-a)+(d-c), v=u+2(c-b), w=a+b+c+d`$, homogenize the earlier exact equation:
```math
 X_r:\quad rz w\bigl(w^2+r^2 z^2+3(u^2+v^2)\bigr)+32r z^4
   -uv\bigl(3w^2+3r^2z^2+u^2+v^2\bigr)=0.
```
Its boundary $`z=0`$ consists of two lines $`L_u:u=z=0,\ L_v:v=z=0`$ and the conic $`C:z=0,\ 3w^2+u^2+v^2=0`$. In particular $`C(\mathbb R)=\varnothing`$.

The quartic is geometrically smooth. In the affine chart use $`d=b+c-a-r`$; a singular point would satisfy $`a^3=b^3=c^3=d^3`$ by differentiation. As $`r\ne0`$, $`d\ne0`$. The collision then implies $`d^3=-2`$, and $`r=K d`$ for $`K\in\mathbb Z[\zeta_3]`$ obtained by summing the relevant cube roots of unity with signs. Taking norms of $`r^3=-2K^3`$ gives $`r^6=4N(K)^3`$, impossible at the prime 2. At infinity only the pairwise intersections of components can be singular, since the boundary is reduced and each component smooth. The $`z`$-derivative is nonzero there: it is $`rw^3`$ at $`L_u\cap L_v`$, and $`-8rw^3`$ at either line-conic intersection, with $`w\ne0`$ throughout. A smooth quartic surface is K3 by adjunction and the hypersurface cohomology sequence.

The pencil of planes through $`L_u`$, after removing $`L_u`$, is a genus-one fibration $`X_r\to\mathbb P^1`$ with affine base coordinate $`u/z`$; the symmetric pencil through $`L_v`$ gives the same result for $`v/z`$. The ratio extends on the base line because the two coefficients of the linear terms in $`u,z`$ there cannot vanish together on a smooth quartic. For the first pencil write $`g=(u+r)/2,\ h=(u-r)/2`$ on $`z=1`$. Its residual plane cubic is the projectivized midpoint equation
```math
 g(S^3+g^2SZ^2+4Z^3)=h(T^3+h^2TZ^2+4Z^3). \tag{1}
```
Coordinates are $`S=(w-v)/2,\ T=(w+v)/2`$ in the affine chart. The constant difference $`4(g-h)=4r`$ is nonzero.

## Index three, already over the completed function field

At $`g=0`$ the residual cubic reduces to $`T^3+r^2TZ^2+4Z^3=0`$. The polynomial $`x^3+r^2x+4`$ is irreducible over $`\mathbb Q`$: its unique real root lies between $`-1`$ and 0. Thus the only rational point of the special fiber is the common vertex $`T=Z=0`$.

More generally take any finite extension of $`\mathbb Q((g))`$, with ramification index $`e_0`$ and residue degree $`f_0`$, and normalize projective coordinates to be integral with a unit among them. If the reduction is away from the vertex, the residue field contains a root of the irreducible cubic, so $`3\mid f_0`$. If it reduces to the vertex and the cubic still has no root in the residue field, then $`S`$ is a unit and $`m=\min(v(T),v(Z))>0`$. The left side of (1) has valuation $`e_0`$. The right side has valuation exactly $`3m`$: after dividing by the uniformizer to that power, the primitive pair $`(T,Z)`$ reduces to a nonzero value of the homogeneous cubic, by the no-root assumption. Thus $`3\mid e_0`$. If the cubic has a root in the residue field, again $`3\mid f_0`$. Every extension admitting a point therefore has degree divisible by 3, in particular no point exists over $`\mathbb Q((g))`$ itself.

Over $`\mathbb Q(u)`$, degrees of closed points are consequently multiples of 3, by completing their fields at $`g=0`$ and summing the local degrees. The degree-three hyperplane divisor of a plane cubic shows the index is exactly 3. In particular there is **no rational section**, and every rationally defined multisection has degree divisible by 3. This proof applies identically to the symmetric pencil.

## All geometric singular fibers

At $`g=0`$ or $`h=0`$ the cubic splits into three distinct concurrent lines (type IV). At infinity the residual fiber is the other line plus the conic, meeting transversely in two points (type $`I_2`$). For $`gh\ne0`$ infinity on the midpoint plane cubic is smooth; an affine singularity must have $`S=\pm g/\sqrt{-3}`$ and $`T=\pm h/\sqrt{-3}`$. Its existence is therefore equivalent to one of
```math
 (g^4-h^4)^2+108r^2=0,\qquad (g^4+h^4)^2+108r^2=0.
```
These produce 6 and 8 distinct parameters in $`u`$, respectively. For the first, a multiple root would have $`u^2=-r^2/3`$ from $`g^4-h^4=ru(u^2+r^2)/2`$, and then $`r^6=2916=2^2\cdot3^6`$, impossible for rational $`r`$. For the second, derivative zeros are $`u=0`$ or $`u^2=-3r^2`$, where $`g^4+h^4`$ is real and cannot square to $`-108r^2`$. The two root sets are disjoint because a common root forces $`4g^4h^4=0`$; neither includes $`u=\pm r`$. At any of the 14 parameters there is a unique singularity, with two distinct tangents by the nonzero diagonal second derivatives in $`S,T`$. There is no component line: an affine candidate $`T=tS+b`$ must have $`b=0`$ from the quadratic term, contradicting the nonzero constant; vertical, horizontal and infinity lines are impossible by the nonzero cubic coefficients. Thus these are $`I_1`$ fibers. This gives $`2\,IV+I_2+14\,I_1`$, matching Euler number 24. Fiber labels use the [standard Kodaira configurations](https://www.math.colostate.edu/~miranda/BTES-Miranda.pdf#page=45).

## No affine rational curves of degree at most three

Let $`Y`$ be a geometrically integral rational curve defined over $`\mathbb Q`$ and meeting the affine chart. With $`d=\deg Y`$, its degree over the first pencil base, when nonconstant, is $`d-L_u\cdot Y`$; if constant this intersection with the fiber class is zero. The analogous statement holds for $`L_v`$. Each nonzero degree is a multiple of three and at most $`d`$. At least one pencil must be nonconstant, since fixed $`u,v`$ leave only a cubic equation in $`w`$ on $`z=1`$. Thus $`d\ge3`$.

If $`d=3`$ and both projections are nonconstant, then $`Y`$ misses both boundary lines by its intersection numbers. Its degree-three hyperplane section at infinity is therefore supported on $`C`$. This is impossible: it is an effective real divisor of odd degree but $`C`$ has no real point. So one projection is constant, at a rational parameter since $`Y`$ is geometrically integral and rationally defined. The two rational finite exceptional fibers consist of three conjugate lines and contain no geometrically integral rationally defined component. All other rational finite fibers are smooth (the 14 nodal parameters are nonreal by the displayed equations), hence genus one. No such rational cubic $`Y`$ exists.

## Scope

This blocks low-degree fixed-displacement parametrizations and naive use of a global rational group law on (1). It does not exclude isolated integral points or fibers that acquire a rational point after specialization. In fact the cubic-width-ratio specialization has rational points at infinity, consistent with the function-field obstruction.
