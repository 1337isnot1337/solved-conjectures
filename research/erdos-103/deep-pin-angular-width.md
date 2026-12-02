# Deep contact cuts must see wide boundary blocks

Partial result for [Erdős #103](https://www.erdosproblems.com/103), tracked in [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This applies even when the rigid branch motion is blocked by the [exact bridge test](bridge-exact-lock-test.md).

Let $`X`$ be an exact optimizer at an order with finitely many incongruent optimizers, $`K`$ its hull, $`p`$ a cut vertex of the unit-contact graph $`G`$, and $`C`$ a component of $`G-p`$. Write $`B_C=C\cap\partial K`$. Prior results give $`p\in\mathop{\mathrm{int}}K`$, $`B_C\ne\varnothing`$, and
```math
 C\subset\mathop{\mathrm{conv}}(B_C\cup\{p\}).
```
Here every interior site lies strictly inside the convex hull of its unit neighbors, and the inclusion follows by the [maximum principle](interior-separators.md). Also $`B_C`$ is a single consecutive hull block because both $`C`$ and $`X\setminus C`$ are connected by unit edges.

**Angular width bound.** If $`C`$ contains an interior unit neighbor $`x`$ of $`p`$, then some two sites of $`B_C`$ subtend an angle of at least $`\pi/6`$ at $`p`$. In particular, setting $`h=\mathop{\mathrm{dist}}(p,\partial K)`$,
```math
                        \mathop{\mathrm{diam}}(B_C)\ge 2h\sin(\pi/12).
```

To prove this, put $`p=0,\ x=(1,0)`$. Since $`x`$ is in the interior of the convex hull of its unit neighbors, it has at least two distinct unit neighbors $`z_1,z_2`$ other than $`p`$; they are both in $`C`$. Write $`z_j=r_j(\cos\psi_j,\sin\psi_j)`$. The conditions $`|z_j-x|=1`$ and $`|z_j|\ge1`$ imply $`r_j=2\cos\psi_j`$ and $`|\psi_j|\le\pi/3`$. Moreover $`z_j-x=(\cos(2\psi_j),\sin(2\psi_j))`$. Because $`|z_1-z_2|\ge1`$, the smaller angle between these unit vectors about $`x`$ is at least $`\pi/3`$, hence $`|\psi_1-\psi_2|\ge\pi/6`$. Since both $`\psi_j`$ belong to $`[-\pi/3,\pi/3]`$, this is also the smaller angle between the rays from $`p`$.

If every pair of rays from $`p`$ to $`B_C`$ had smaller angle less than $`\pi/6`$, all those rays would fit in an open sector of width less than $`\pi/6`$. In fact choose one ray as angle zero: all angle representatives lie in $`(-\pi/6,\pi/6)`$, and the representatives of the extreme two then differ by less than $`\pi/6`$, by the pairwise assumption. The convex cone of that sector contains $`C\setminus\{p\}`$ by the hull inclusion, contradicting the separation of the rays to $`z_1,z_2`$. This proves the angular bound. For endpoints $`a,b\in B_C`$ witnessing it, their radii about $`p`$ are each at least $`h`$; the squared-distance identity
```math
 |a-b|^2=(|a-p|-|b-p|)^2+4|a-p||b-p|\sin^2(\angle apb/2)
```
gives the diameter bound. The constant angle is sharp for the local unit constraints alone: take $`z_j=x+(\cos(\pi/6),\pm\sin(\pi/6))`$. Those two sites have distance 1, their rays about $`p`$ are separated by $`\pi/6`$, and $`x`$ is strictly inside the triangle of its three unit neighbors $`p,z_1,z_2`$.

## Consequence at large depth

If $`h>1`$, every unit neighbor of $`p`$ is interior, so the theorem applies to every branch. Put $`R=D(n)/2`$. The [near-disk estimate](circular-minors-diameter-matching.md) supplies a center about which all hull radii are in $`R[1-\varepsilon,1+\varepsilon]`$, $`\varepsilon=O(R^{-1/2})`$, and every angle is within $`\eta=O(R^{-1/4})`$ of a hull-vertex ray. Therefore consecutive rays have gaps at most $`2\eta`$. If $`B_C`$ contains $`m_C`$ hull vertices, consecutiveness and the radial bound give
```math
 2h\sin(\pi/12)
       \ \le\ \mathop{\mathrm{diam}}(B_C)
       \ \le\ 2R\varepsilon+2R(1+\varepsilon)\eta(m_C-1).
```
The right-hand inequality follows by bounding radial difference and then bounding the chord length at the larger radius by its arc length along the block. Hence for any fixed $`\alpha>0`$, a cut pin at depth $`h\ge\alpha D(n)`$ has $`\Omega_\alpha(n^{1/8})`$ hull vertices in **each** branch, using $`D(n)\gg \sqrt n`$.

For a genuine nonpendant bridge, either side is a branch at the opposite bridge endpoint. If one endpoint is at depth $`\alpha D(n)`$, the other is within one unit and therefore both sides require $`\Omega_\alpha(n^{1/8})`$ boundary vertices for large $`n`$. This rules out deep bridges with a bounded number of hull sites on one side, but says nothing about deep bridges with two large blocks or about cut-free optimizers. It does not establish the conjecture.
