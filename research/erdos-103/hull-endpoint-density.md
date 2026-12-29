# Hull size and active diameter constraints

**Related work.** [Mingyu Jeong, Theorem 4](https://hexagonmath.org/pdf/2612.00324v1#page=17) gives the same $`\Omega(n^{1/4})`$ lower bound on the number of extreme points without a multiplicity hypothesis. The first argument below uses finite multiplicity to identify the boundary sites as diameter endpoints.

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. None of the conclusions below gives a multiplicity lower bound at orders where all the stated necessary conditions hold.

## Every boundary point must be a diameter endpoint at a finite-multiplicity order

Write $`X`$ for an exact minimizer, $`D=D(n)`$, and $`K=\mathop{\mathrm{conv}}X`$. If a site $`x`$ does not participate in any diametral pair, and $`x`$ is not in the planar interior of the convex hull of its unit neighbors, then $`x`$ can move while every other site stays fixed. In fact choose a nonzero vector $`w`$ with $`(x-y)\cdot w\ge0`$ for every unit neighbor $`y`$, using weak separation (if there are no neighbors, any vector works). Each incident unit distance strictly increases at $`x+tw`$, $`t>0`$, by the positive quadratic term. All other incident inequalities were strict and stay satisfied for small $`t`$. At least one pair distance varies, so the motion supplies infinitely many incongruent exact minimizers. Conversely, if $`x`$ is in the planar interior of the convex hull of its unit neighbors, each unit displacement direction $`w`$ has $`(x-y)\cdot w<0`$ for at least one such neighbor, with a negative bound uniform over $`w`$ by compactness. The quadratic term cannot offset this for sufficiently small nonzero displacements. This converse is about moving only $`x`$.

For a site $`x`$ on $`\partial K`$, an outward supporting normal provides $`w`$, regardless of its contact degree. Hence, if $`h(n)<\infty`$, the sites on $`\partial K`$ are exactly the diameter endpoints and exactly the vertices of $`K`$: any diameter endpoint is extreme by strict convexity, while every boundary site must be a diameter endpoint. Also every interior site (which cannot be a diameter endpoint) is in the planar interior of the convex hull of its unit neighbors, so it has at least three and cannot have them all in a closed half-plane through itself.

## The hull has at least order $`n^{1/4}`$ vertices

Let $`m`$ be the number of hull vertices. For $`n\ge 3`$ an exact optimizer is noncollinear: for $`n=3`$ compare the equilateral triangle to the collinear diameter lower bound 2; for $`n\ge4`$ take $`n-1`$ consecutive points on a unit-spaced horizontal line and add one point directly above one of its middle points at height 1. All distances are at least one, and the diameter is strictly less than $`n-1`$, the lower bound for a collinear packing.

Use a triangular lattice with minimum distance one and fundamental area $`\sqrt3/2`$. The mean number of lattice sites in a translated disk of area $`n\sqrt3/2`$, averaging the center over a fundamental cell, is $`n`$. This follows by integrating the sum of the lattice-translated disk indicators and partitioning the plane into fundamental cells. At least one translate contains at least $`n`$ sites. Thus
```math
 D^2 \le \frac{2\sqrt3}{\pi}n,
 \qquad
 n\ge \frac{2}{\sqrt3}\frac{\pi D^2}{4}.
```
By [Oler's packing inequality](https://doi.org/10.4153/CMB-1969-096-7) and the bound $`P(K)\le\pi D`$ from the Cauchy perimeter formula (all widths are at most $`D`$),
```math
 n \le \frac{2}{\sqrt3}A(K)+\frac{P(K)}2+1,
 \qquad
 \frac{\pi D^2}{4}-A(K) \le \frac{\sqrt3}{2}\left(\frac{\pi D}{2}+1\right).
```
But the [polygonal isoperimetric inequality](https://arxiv.org/abs/1402.4460) gives $`A(K)\le P(K)^2/(4m\tan(\pi/m))`$. Taking $`u=\pi/m\le\pi/3`$ and using $`\tan u\ge u+u^3/3`$ gives
```math
 \frac{\pi D^2}{4}-A(K)
 \ \ge\ \frac{\pi D^2}{4}\left(1-\frac{u}{\tan u}\right)
 \ \ge\ \frac{\pi^3 D^2}{4(3+\pi^2/9)m^2}.
```
Here the tangent inequality follows by integrating $`1+\tan^2 t\ge1+t^2`$. Therefore $`m\ge c\sqrt D`$ for an absolute $`c>0`$ since $`D\ge1`$. Finally, the disks of radius $`1/2`$ at the $`n`$ sites have disjoint interiors and fit inside a disk of radius $`D+1/2`$ centered at any one site, so $`D\ge(\sqrt n-1)/2`$. This proves $`m=\Omega(n^{1/4})`$ for every exact minimizer, without assuming finite multiplicity.

Combining the two arguments, every exact optimizer at a finite-multiplicity order has at least $`\Omega(n^{1/4})`$ diametral **pairs**: at least $`m/2`$ pairs are needed to cover all hull vertices. Importantly, this is not a lower bound on the number of incongruent optimizers. Together with the [articulation criterion](articulation-rotation.md), such an optimizer must have a connected unit-contact graph without any hull vertex that disconnects it. The connected case with many active diameters remains the obstacle.
