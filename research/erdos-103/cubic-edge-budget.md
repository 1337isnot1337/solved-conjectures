# A cubic hull-edge budget, and larger deep branches

**Related work.** [Mingyu Jeong, Remark 3.5](https://hexagonmath.org/pdf/2612.00324v1#page=18) uses the cubic sum of hull lengths to bound each length by $`5D^{2/3}`$ unconditionally. With finite multiplicity the same remark gives the stronger bound $`2\sqrt{2D-1}`$ with strict inequality.

Partial result for [Erdős #103](https://www.erdosproblems.com/103), tracked in [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This improves the deep-branch exponent in the [angular-width checkpoint](deep-pin-angular-width.md) from $`1/8`$ to $`1/4`$.

## A sum-of-cubes inequality for a polygon of fixed diameter

Let $`K`$ be any nondegenerate convex polygon of diameter $`D`$ and with edge lengths $`\ell_1,\ldots,\ell_m`$. Then
```math
               \sum_{i=1}^m \ell_i^3
                   \ \le\ 12 D\bigl(\pi D^2/4-A(K)\bigr).
 \tag{1}
```
To prove it, extend $`K`$ to a maximal compact convex set $`C\supset K`$ of diameter $`D`$. Such a set exists by the chain upper-bound argument: every chain lies inside the closed radius-$`D`$ disk centered at a chosen point of $`K`$, and the closure of its union is convex and still has diameter $`D`$. Maximality gives
```math
                          C=\bigcap_{z\in C}\overline B_D(z).
```
Indeed a point on the right could be adjoined without increasing the diameter, and convex hull does not increase diameter. No description of the boundary of $`C`$ is needed.

For one edge $`ab`$ of length $`\ell`$, write $`q=(1-t)a+tb`$, $`0<t<1`$. For any $`z\in C`$,
```math
 |q-z|^2=(1-t)|a-z|^2+t|b-z|^2-t(1-t)\ell^2\le D^2-t(1-t)\ell^2.
```
Thus the radius $`D-\sqrt{D^2-t(1-t)\ell^2}`$ disk about $`q`$ is in every $`\overline B_D(z)`$, hence in $`C`$. That radius is at least $`t(1-t)\ell^2/(2D)`$. Let $`n_{ab}`$ be the outward unit normal at the edge. The strip of points $`q+s n_{ab}`$ with $`0<s<t(1-t)\ell^2/(2D)`$ therefore lies in $`C\setminus K`$, and has area $`\ell^3/(12D)`$. These strips are disjoint across distinct edges: the unique closest point in $`K`$ to each such point is its foot $`q`$, in the relative interior of the associated edge. Sum the strip areas and use $`A(C)\le\pi D^2/4`$ by the planar isodiametric inequality. This proves (1).

For every exact optimizer, the [Oler and triangular-lattice area comparison](hull-endpoint-density.md) gives $`\pi D^2/4-A(K)=O(D)`$. Hence $`\sum_i\ell_i^3=O(D^2)`$, in particular every hull edge is $`O(D^{2/3})`$. More importantly, every chain of hull edges with total length $`L`$ has at least $`\Omega(L^{3/2}/D)`$ edges, since $`L^3\le k^2\sum_i\ell_i^3`$ for a chain of $`k`$ edges. This is a local vertex-count bound on any hull arc of length comparable to $`D`$, even when hull vertices are not uniformly spaced.

## Application to the cut argument

At finite multiplicity the boundary vertices of a cut branch $`C_0`$ form a consecutive hull block. If the cut pin has depth $`h>1`$, the [angular-width argument](deep-pin-angular-width.md) shows $`\mathop{\mathrm{diam}}(C_0\cap\partial K)\ge2h\sin(\pi/12)`$. The hull chain along that block has at least that length. It follows that it contains $`\Omega(h^{3/2}/D)`$ edges. In particular, at depth $`h\ge\alpha D(n)`$ for fixed $`\alpha>0`$, **every branch contains $`\Omega_\alpha(n^{1/4})`$ hull vertices**, using $`D(n)\gg\sqrt n`$. A deep nonpendant bridge thus needs this many hull vertices on both sides. A branch with a bounded number of hull vertices can have its cut pin only at depth $`O(D^{2/3})`$.

The cube budget does not itself exclude a bridge splitting the hull into two large blocks, and the conjecture remains unresolved.
