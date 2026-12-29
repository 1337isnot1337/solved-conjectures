# A uniform lattice-boundary obstruction to finite multiplicity

**Related work.** [Mingyu Jeong, Theorem 5](https://hexagonmath.org/pdf/2612.00324v1#page=18) quantifies the obstruction. For all sufficiently large $`n`$, every optimizer has at least $`3\sqrt n/500`$ points outside every isometric copy of every unit-separated lattice. This includes the triangular lattice and requires no assumption on multiplicity.

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This is a consequence at exact optimizing orders, not a statement that general optimal packings are lattice-shaped.

**Theorem.** Fix $`A\ge0`$. At a finite-multiplicity order, let an exact optimizer have diameter $`D`$ and $`m`$ hull vertices. Suppose $`m-b`$ of these vertices lie in $`k`$ translates of one rank-two lattice $`\Lambda`$, whose shortest nonzero vector has length at least $`D^{-A}`$. Then for every $`\eta>0`$, uniformly in the lattice, the $`k`$ translates and the order,
```math
 m-b \ \le\ C_{A,\eta} (k^2+kb)D^\eta .
```
In particular, for every fixed $`\delta>0`$, if one finds a sufficiently large exact optimizer with $`k\le D^{1/4-\delta}`$ and $`kb\le D^{1/2-\delta}`$, then that order has infinitely many incongruent optimizers. The special case of one lattice ($`k=1,b=0`$) needs only the hull sites to lie on it; it includes lattices that vary with the order or whose mesh is smaller than one.

This extends the scope of [Jeong's triangular-lattice bridge](https://github.com/rathmango/erdos-103/blob/151464d8b74e12284ff6d11a2a4de154be4bcd6c/paper/erdos103_paper.tex), which establishes infinite multiplicity when a sufficiently large exact optimizer is contained in the unit triangular lattice, and is distinct from that manuscript's covolume exclusion (which rules out whole-set configurations in any fixed larger-covolume lattice). The proof below uses arbitrary translated circles and a uniform estimate independent of the lattice's Gram coefficients.

## Uniform circle bound for varying lattices

Let $`s>0`$ be the shortest length of a rank-two lattice $`\Lambda`$. For any translate $`u+\Lambda`$ and any Euclidean circle of radius $`D`$, the number of common points is
```math
  O_\epsilon\big((1+D/s)^\epsilon\big)\qquad\text{for every }\epsilon>0,
```
with a constant independent of the shift, center, lattice and radius.

For the proof choose a shortest lattice vector $`v_1`$ and extend it to a lattice basis with $`v_2`$. The shortest vector is primitive (otherwise it has a shorter positive integral divisor). Wedge or integer basis reduction gives the extension, and subtracting a multiple of $`v_1`$ puts the parallel component of $`v_2`$ in $`[-s/2,s/2]`$. Since $`|v_2|\ge s`$, its perpendicular component has magnitude at least $`\sqrt3\,s/2`$. Thus a lattice vector of Euclidean length at most $`2D`$ has both basis coordinates of absolute value at most $`4D/s`$: bound its second coordinate by the perpendicular projection, and then bound the first using the parallel projection and the reduction of $`v_2`$.

If there are fewer than five common points the bound is trivial. Otherwise subtract one common point as origin, so all other common points have integer basis coordinates $`(a,b)`$ with $`|a|,|b|\le H=\max(2,4D/s)`$. The circle becomes an ellipse through the origin in these basis coordinates. The five coefficients of a polynomial
```math
  U a^2+V ab+W b^2+E a+F b
```
vanishing on the origin and any four further distinct points of that ellipse are uniquely determined up to a common scalar. Indeed the restriction of a quadratic polynomial to an affine parametrization of the ellipse by $`(\cos t,\sin t)`$ is a trigonometric polynomial of degree at most two. Five distinct zeros force it to vanish identically (multiply by $`e^{2it}`$ to get a polynomial of degree at most four). A quadratic polynomial vanishing identically on the unit circle is a scalar multiple of its defining equation, by comparison of the constant and first and second harmonic coefficients. The affine change of coordinates yields the same result for the ellipse. Thus the four integer rows $`(a^2,ab,b^2,a,b)`$ have rank four. Taking their signed maximal minors gives integer coefficients of the ellipse equation with absolute values at most $`24H^8`$. Choose the sign so that the homogeneous quadratic part is positive definite.

Set $`\Delta=4UW-V^2>0`$, $`K=2UF-VE`$. Completing squares sends each solution by an injective map to integer pairs $`(X,Y)`$ with
```math
 X^2+\Delta Y^2=N,\qquad
 X=\Delta b+K,\quad Y=2Ua+Vb+E,\quad N=K^2+\Delta E^2 .
```
This identity follows by expanding $`(\Delta b+K)^2+\Delta(2Ua+Vb+E)^2`$ and using the ellipse equation. The map is injective because $`\Delta,U`$ are positive. Also $`N>0`$, or the ellipse equation would have at most one solution, and $`N=O(H^{32})`$ absolutely.

For any positive integer $`\Delta`$, such pairs inject into the elements of norm $`N`$ in the ring of integers of the imaginary quadratic field $`\mathbb{Q}(\sqrt{-\Delta})`$, via $`X+Y\sqrt{-\Delta}`$. This remains an injective map if $`\Delta`$ is not square-free. There are at most six elements per principal ideal of norm $`N`$, because there are at most six units in an imaginary quadratic field. By unique factorization of ideals, the number of ideals of norm $`N`$ is at most $`\tau(N)`$: over each split rational prime $`p^e\|N`$ there are $`e+1`$ allocations between the two prime ideals, and an inert or ramified prime has at most one choice. The divisor estimate $`\tau(N)=O_\epsilon(N^\epsilon)`$ is uniform and yields the asserted circle bound after replacing $`\epsilon`$ by $`\epsilon/32`$. The field and its discriminant need not be fixed.

## Apply the bound only on the optimizer's hull

If multiplicity is finite, the [hull lemma](hull-endpoint-density.md) gives both $`m\gg \sqrt D`$ and that every hull vertex participates in a diameter edge. Put $`G`$ for the $`m-b`$ hull vertices covered by the lattice translates. A diameter edge with both endpoints in $`G`$ has its length-$`D`$ displacement vector in one of $`k^2`$ translates of the difference lattice $`\Lambda`$. Distinct unordered diameter edges cannot have parallel directions, by the planar diameter crossing property and the common length, so choosing any orientation for each is injective into these displacement vectors. The circle bound, with $`s\ge D^{-A}`$ and a smaller exponent if needed, gives at most $`O_{A,\eta}(k^2D^\eta)`$ such edges. They cover at most twice this many vertices in $`G`$.

For each of the $`b`$ exceptional hull vertices, its radius-$`D`$ circle contains at most $`O_{A,\eta}(kD^\eta)`$ points of $`G`$ by the same estimate centered at that vertex. Every vertex in $`G`$ not already counted in a diameter edge within $`G`$ has one of these exceptional vertices as a diameter neighbor. This proves the displayed upper bound. Since $`b\le kb`$ if $`k\ge1`$, under the stated power savings $`b=o(\sqrt D)`$ and the upper bound contradicts $`m\gg\sqrt D`$ for a sufficiently small fixed $`\eta`$. No lattice property of the interior sites was assumed.

A connected edge-sharing patch of unit equilateral triangles lies in one unit triangular lattice by propagation across shared edges. Thus, for example, if such a patch in some exact optimizer includes every hull site except $`O(D^{1/2-\delta})`$, the theorem applies even if the remaining interior packing is unrestricted. The essential open step is to control the hull of actual exact optimizers; even a statement that $`1-o(1)`$ of all points are triangular-lattice sites would not by itself ensure the needed boundary coverage.
