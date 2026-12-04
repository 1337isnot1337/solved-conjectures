# A circle containing about two thirds of the polygon

Partial result for [Erdős #982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318). Erdős dot 1; no reservation or priority claim. This is a special case of the unrestricted conjecture, not a new target.

**Theorem.** Let $`P`$ be a strictly convex set of $`n=m+k`$ planar points, exactly $`m`$ of which lie on a circle. If $`m\ge 2k+44`$, some point of $`P`$ sees at least $`\lfloor n/2\rfloor`$ distinct distances. Equivalently, it suffices to have a circle containing at least $`(2n+44)/3`$ vertices. The same proof gives a pinned lower bound $`\lfloor m/2\rfloor+\lceil k-k(k+22)/m\rceil`$ when all circular vertices have rational angle differences and none of the other vertices is the circle center.

Normalize the circle to the unit circle in $`\mathbb C`$. Let $`S`$ be the circular sample and $`T=P\setminus S`$. Partition $`S`$ by angle modulo rational numbers of turns, i.e. by its image in the additive group $`\mathbb R/\mathbb Q`$.

## At least two angle classes

The finitely generated subgroup spanned by the angle classes is torsion-free (since $`\mathbb R/\mathbb Q`$ is torsion-free), hence free abelian and admits a translation-invariant total order, for instance lexicographic order in a basis. Choose the smaller of the two extreme classes in the finite set of occupied classes; it has size $`c\le\lfloor m/2\rfloor`$. Let $`p`$ belong to that class.

Two different sites on the unit circle have the same distance to $`p`$ exactly when they are reflections of one another across the radial line through $`p`$. The reflection maps a class $`b`$ to $`2a-b`$, where $`a`$ is the class of $`p`$. Since $`a`$ is extreme, every site in another class is an unpaired site for the pin $`p`$. Inside its own class at least $`\lfloor c/2\rfloor`$ distances occur. Therefore inside $`S`$ alone this pin sees at least
```math
 m-c+\lfloor c/2\rfloor=\lfloor(2m-c)/2\rfloor .
```
This proves the desired result in this case whenever $`k\le m-c`$, in particular whenever $`k\le\lceil m/2\rceil`$.

## One angle class: a uniform bound via torsion points

Rotate by the inverse of a chosen site, so that every $`z\in S`$ is a root of unity. All squared old distances lie in $`\{2-w-w^{-1}:w\text{ a root of unity},\,w\ne1\}`$. Fix $`x\in T`$ with $`x\ne0`$. Since $`|x|\ne1`$, old-distance coincidences at circular pins correspond to torsion points on
```math
 F(z,w)=w+w^{-1}-\bar x z-x z^{-1}-(1-|x|^2)=0 .
```
This Laurent polynomial has Newton polygon with vertices $`(1,0),(0,1),(-1,0),(0,-1)`$, of area 2. It has no torus component given by a monomial equaling a nonzero constant. Indeed, such a binomial component would give a parametrization $`z=\alpha t^a,\ w=\beta t^b`$ with $`a,b`$ integers not both zero and nonzero constants $`\alpha,\beta`$ (for a nonprimitive monomial take any primitive component). If $`a,b`$ are both nonzero, the coefficient of $`t^0`$ in the substituted expression is $`|x|^2-1\ne0`$. If exactly one exponent is zero, the two powers corresponding to the other coordinate have nonzero coefficients. Neither specialization vanishes identically.

[Beukers–Smyth, *Cyclotomic points on curves*, §4.1](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf#page=7), bounds the total number of torsion points on this curve by $`22\cdot2=44`$. For any coincidence at a pin with $`w\notin\{-1,1\}`$, both $`w`$ and $`w^{-1}`$ occur, so the pin uses at least two of those torsion points. The case $`w=1`$ represents zero distance, which is not a coincidence. The case $`w=-1`$ represents distance 2 and has at most two pins, since the two circles centered at $`0`$ and $`x`$ are distinct. If $`e\le2`$ pins have $`w=-1`$, then the number of bad pins is at most $`e+\lfloor(44-e)/2\rfloor\le23`$, independent of the denominators of the angles.

## Average the losses

At a pin $`p\in S`$, let $`B_p`$ count the sites of $`T`$ whose distances at that pin coincide with an old distance in $`S`$. Let $`E_p`$ count unordered pairs of distinct sites of $`T`$ equidistant from $`p`$. The number of additional distinct distances is at least $`k-B_p-E_p`$: discard $`B_p`$ old matches, and in any remaining class of size $`r`$ the $`r-1`$ losses are paid by its $`\binom r2`$ equal pairs. The torsion bound gives $`\sum_{p\in S}B_p\le23k`$. Each pair of sites of $`T`$ contributes to at most two $`E_p`$, because its perpendicular bisector meets the unit circle in at most two points. Consequently the average additional count is at least
```math
 k-\frac{23k+2\binom{k}{2}}{m}=k-\frac{k(k+22)}{m}.
```
Each pin started with at least $`\lfloor m/2\rfloor`$ old distances. If $`m\ge2k+44`$, the average gain is at least $`k/2`$, so one pin gains at least $`\lceil k/2\rceil`$. This suffices for $`\lfloor(m+k)/2\rfloor`$.

Finally if the circle center belongs to $`T`$, the fact that it is a vertex of $`P`$ implies that a line through it strictly separates it from all the other points (translate a strict supporting line parallel to itself). The sample $`S`$ lies on an open semicircle. At either end of the angular order every other sample point is at a distinct distance by strict monotonicity of chord length for angular separations below $`\pi`$. Thus this pin sees at least $`m-1`$ distances, more than enough under the theorem's hypothesis.

## Elementary bound and checks

If the sample is taken from a regular $`L`$-gon, an elementary route gives $`O(L^{2/3})`$ bad pins per noncentral off-circle point instead of 23. Set $`r=|x|`$, $`A=(1-r^2)/2`$, and use the angle curve $`v=\arccos(A+r\cos u)`$, where $`u`$ is the pin's angle relative to $`x`$ and $`v\in[0,\pi]`$ is the old chord's angular separation. The numerator of $`v''`$ after removing the positive factor $`r/(1-(A+r\cos u)^2)^{3/2}`$ is
```math
 (1-A^2-r^2)\cos u-Ar(1+\cos^2u).
```
Because $`Ar\ne0`$, the curve splits into a bounded number of strictly convex or concave monotone arcs: split at $`u=0,\pi,2\pi`$, domain endpoints and the roots of that quadratic in $`\cos u`$. Scaling both angles by $`L/(2\pi)`$ puts the hits on a translate of the integer lattice. Along each arc, consecutive lattice points have different step slopes. For a threshold $`H\ge1`$, at most $`O(H^2)`$ steps have $`\ell_1`$ length at most $`H`$, since their step vectors are distinct, and at most $`O(L/H)`$ steps are longer by monotonicity. Taking $`H=L^{1/3}`$ gives the classical [Jarník](https://www.dml.cz/handle/10338.dmlcz/500690?show=full) bound. The torsion theorem removes the need to bound the denominator $`L`$ at all.

A floating-point stress test repeatedly intersected two circles centered at distinct regular pins, each radius chosen from the old chord lengths. This produces forced two-collision candidates instead of generic random points. For $`L=12,17,24,32,49,64,97,128,193,256`$, maxima observed were respectively $`6,2,8,3,2,3,2,3,2,3`$ bad pins among about 5,400 to 6,800 tested intersection candidates per order (duplicates allowed). Used 5,000 sampled pairs per order, a sequential 32-bit LCG with seed 9820315, multiplier 1664525 and increment 1013904223, taking draws modulo the relevant list lengths. Excluded centers and points within $`10^{-10}`$ of radius squared 1, and used $`10^{-9}`$ squared-distance tolerance. The sample checks the geometric translation; it is neither a sharp bound nor a proof.

The previous [two-outlier proof](even-circle-rigidity.md) covers a small range this argument does not. Searches pairing the pinned-distance conjecture and concyclic cases with torsion or roots of unity did not locate this reduction; this narrow novelty check is not a priority assertion or a full eligibility audit. The direct live entry and discussion did not load; [the specialist wiki](https://erdosproblems.ai/wiki/problems/distance_problems/E0982) remains available. The full problem has no reason to offer a circle with enough vertices. The next structural question is whether an analogous low-loss transfer can use several circles or a noncircular arc without requiring exact angular torsion.
