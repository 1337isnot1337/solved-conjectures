# The sharp four-band relaxation of Erdős's minimum-overlap problem

Use the [length-two normalization and band minima](lag-bands.md). Averaging the signed overlap over each of $`[-2,-1],[-1,0],[0,1],[1,2]`$ and then taking the largest average gives a minimum of exactly $`11/32`$ over **all balanced measurable profiles**. Up to null sets the only minimizers are the indicator of
```math
[3/8,7/8]\ \cup\ [9/8,13/8]
```
and its complementary color. Averaging instead over eight half-unit intervals gives a strictly larger minimum. These assertions concern a relaxation of the exact-value problem. [White's formulation](https://arxiv.org/pdf/2201.05704)

## Two outer bands determine all four

Write $`A=\int_1^2 C`$ and $`B=\int_{-2}^{-1}C`$. Periodize both colors on the circle of length two. The circular overlap is the sum of period-two translates of $`C`$. On the circle it is one minus the circular autocorrelation of $`f`$, so it is even. Its integral over the whole circle is the product of the color masses, namely one. Each half-period adjacent to zero therefore has integral one half. It follows that the four band averages, in order from left to right, are
```math
B,\qquad 1/2-A,\qquad 1/2-B,\qquad A.
```

Put $`x(u)=f(u)`$ and $`y(u)=f(1+u)`$ for $`0\le u\le1`$. On the triangle $`u\lt v`$, the integrands for $`A,B`$ are respectively $`x(u)(1-y(v))`$ and $`(1-x(u))y(v)`$. Their sum is at most one, so $`A+B\le1/2`$. The maximum of the four averages is therefore $`1/2-\min(A,B)`$.

## The sharp triangle inequality

At each phase $`u`$ give types $`00,11,10,01`$ the four densities
```math
(1-x)(1-y),\qquad xy,\qquad x(1-y),\qquad (1-x)y.
```
Their sum is one. The total masses of $`00`$ and $`11`$ agree since $`\int(x+y)=1`$. Write the respective masses as $`r,r,s,t`$ and put $`a=r+s`$, $`b=r+t`$, so $`a+b=1`$. Independently draw phase points $`U,V,S,T`$ with these four normalized densities, respectively. All nonempty types have continuous distributions in the sense of having no atoms, so ties have probability zero. A term multiplied by a zero type mass may be omitted, or that type's sample may be drawn from an arbitrary continuous distribution.

Set $`z=\Pr(V\lt U)`$. Expanding each triangle integral into its allowed ordered pairs of types gives
```math
A=\frac{s^2}{2}+rs\bigl(\Pr(S\lt U)+\Pr(V\lt S)\bigr)+r^2z,
```
```math
B=\frac{t^2}{2}+rt\bigl(\Pr(U\lt T)+\Pr(T\lt V)\bigr)+r^2(1-z).
```
For three distinct real points, $`\mathbf 1_{S\lt U}+\mathbf 1_{V\lt S}\le1+\mathbf 1_{V\lt U}`$. Interchanging $`U,V`$ gives the corresponding inequality for $`T`$. Hence
```math
A\le (a^2-r^2)/2+ra z,\qquad B\le (b^2-r^2)/2+rb(1-z).
```
Weighting the inequalities by $`b,a`$ cancels the unknown order probability. This gives
```math
\min(A,B)\le bA+aB\le (1/2+r)ab-r^2/2
=\frac5{32}-\frac12(r-1/4)^2-(1/2+r)(a-1/2)^2.
```
The four-band maximum is at least $`11/32`$. For the displayed indicator the successive phase masks are $`00,01,11,10,00`$ with lengths $`(1,2,2,2,1)/8`$. Direct substitution gives $`A=B=5/32`$ and proves sharpness.

The order constraint matters even at this level. The two complementary half-interval indicators give opposite four-band vectors $`(0,0,1/2,1/2)`$ and $`(1/2,1/2,0,0)`$. Their midpoint has all four entries equal to $`1/4`$. It lies in the convex hull of feasible band vectors, although the sharp bound excludes it from the feasible set. The minimum of the largest band in that convex hull is exactly $`1/4`$ since the four entries always sum to one.

## Equality and the first strict refinement

Equality forces $`a=b=1/2`$ and $`r=s=t=1/4`$. Both upper bounds for $`A,B`$ must be attained, with $`A=B=5/32`$ and $`z=1/2`$. In particular the two pointwise order inequalities must be equalities almost surely. In the circular order of the phase interval with its endpoints identified, this says $`S`$ lies on the positive arc from $`V`$ to $`U`$, and $`T`$ on the opposite arc from $`U`$ to $`V`$. Indeed, if $`V\lt U`$ the first equality puts $`S`$ strictly between them, and if $`U\lt V`$ it puts $`S`$ outside the linear interval between them. The assertion for $`T`$ follows by reversing the roles of $`U,V`$.

Choose a value $`u_0`$ of $`U`$ for which this circular order holds for almost every independent triple $`(T,V,S)`$. Such values have full conditional measure by Fubini. Cut the circle at $`u_0`$. In the resulting coordinates $`T\lt V\lt S`$ almost surely. Independence implies that the essential supremum of $`T`$ is at most the essential infimum of $`V`$, and likewise for $`V,S`$. An independent fresh $`U`$ cannot lie strictly between the essential infimum of $`T`$ and the essential supremum of $`S`$. At every point of that open interval the events that $`T`$ is to its left and $`S`$ to its right have positive joint probability, inconsistent with the required cyclic order $`T,V,S,U`$. Thus $`U`$ occupies only the arc across the cut from the end of the $`S`$ range to the start of the $`T`$ range.

These four disjoint ranges exhaust the circle up to null sets, because their densities sum to one everywhere. Within each range its one possible density consequently equals one almost everywhere. This proves that the original profile itself is binary, and the four types occupy successive arcs of length $`1/4`$ in cyclic order $`U,T,V,S`$. If the original phase origin lies in $`T`$ or $`S`$, one of $`V,U`$ lies completely before the other and $`z`$ is zero or one. With the origin inside $`U`$, $`z`$ is the fraction of its mass in the part after $`V`$. With the origin inside $`V`$, it is the fraction of its mass before $`U`$. Thus $`z=1/2`$ cuts one of these two arcs exactly in half. The two resulting profiles are the displayed indicator and its complement.

At either four-band minimizer the eight half-unit means, from left to right, are
```math
(1,19,17,27,27,17,19,1)/64.
```
The values follow by integrating the piecewise affine overlap between consecutive eighth-unit shifts. At level one the mean of the two band values is $`1/4`$ and the constant profile gives equality. At level four a minimizer exists by the finite representation. If its peak band average were $`11/32`$, its four coarser averages would all be at most $`11/32`$, making it one of the two profiles just classified. Their fine maximum $`27/64`$ rules this out. This proves $`L_1=1/4\lt L_2=11/32\lt L_4`$. The quantity $`27/64`$ is the value of a particular feasible profile at level four. A [three-interval trial profile](eight-bands.md) gives a smaller upper bound. The sharp value of $`L_4`$ is still undetermined here. [Reproducible rational calculations](check_bands.py)
