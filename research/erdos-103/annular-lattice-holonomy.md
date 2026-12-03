# A lattice translation defect has a growing cost across a near-hexagonal annulus

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This tests whether local triangular charts can be continued around a hole. It does not prove that the required annular meshes exist around general defects in optimal packings.

## Annular criterion

Let a finite embedded triangulation cover a round annulus $`A=\{x:r<|x-x_0|<2r\}`$, $`r\ge1`$, and assume every face meeting the open annulus has sides in $`[1,1+\eta]`$ for a sufficiently small absolute $`\eta`$. Write $`s_\tau=\sum_{e\subset\tau}(\ell_e-1)`$, and in sums below count each face whose interior meets $`A`$ once. A *coherent labeling* replaces each directed edge by one of the six unit vectors in a fixed triangular lattice, with reverse orientation sign, such that on each face the three directed vectors give a positively oriented equilateral triangle. Only compatibilities on faces and edges in the annular band are needed. A coherent labeling need not come from a globally defined lattice coordinate of each vertex.

For any coherent labeling there is a well-defined lattice vector $`b`$ obtained by developing once around the annulus, often called the Burgers vector. For every fixed $`1<p\le2`$,
```math
       \sum_\tau s_\tau^p \ \ge\ c_p\,r^{2-p}|b|^p . \tag{1}
```
In particular if $`b\ne0`$, then $`|b|\ge1`$ and $`\sum_\tau s_\tau\ge c_p r^{2-p}/(3\eta)^{p-1}`$. Taking $`p=3/2`$ gives growth at least of order $`\sqrt r`$ for fixed $`\eta`$. If instead the *total* $`\sum s_\tau`$ is below a sufficiently small absolute threshold, the coherent labeling is automatic and $`b=0`$. In that case local charts patch together to a single-valued bi-Lipschitz piecewise-affine coordinate on the annulus, taking mesh vertices there to lattice sites after a translation.

## The inverse affine field and its period

On each actual face choose an affine map onto its equilateral face specified by the labels, translating so one vertex maps to the lattice origin. Its gradient $`\beta_\tau`$ is independent of that translation. The three actual squared side lengths determine the forward Gram matrix as in [the box fit](square-root-scale-hexagonal-patches.md); taking the inverse gives $`\mathop{\mathrm{dist}}(\beta_\tau,\mathrm{SO}(2))\le C s_\tau`$. At a shared edge the two affine maps can differ by a translation along the edge but their derivatives along it agree, by the common edge label.

Thus the row-wise distributional curl of the piecewise-constant field $`\beta`$ is zero in $`A`$: facewise integration by parts leaves opposite edge integrals that cancel. The circulation $`b=\int_{|x-x_0|=t}\beta\,dx`$ is the same for every generic $`t\in(r,2r)`$, by summing the facewise boundary integrals on the slab between two circles. It is in the lattice because at each edge crossing the two local affine potentials differ by a lattice translation on the edge. Indeed they each map its endpoints into the lattice and their difference is constant along the edge. The evaluations on consecutive circle arcs telescope to the sum of those lattice translations. Generic circles avoid the finite vertex set and tangencies, so suffice throughout.

## Rigidity on the annulus without assuming a global potential

For $`p=2`$, one may use [Conti–Garroni, Theorem 1](https://www.numdam.org/item/10.5802/crmath.161.pdf) directly for curl-free fields on the connected Lipschitz annulus. For all $`1<p\le2`$ the following argument also shows explicitly why the unknown period causes no problem. Cover $`A`$ by two angular sectors each strictly shorter than $`2\pi`$, whose union is $`A`$ and whose overlap has area at least $`c r^2`$. Each is a fixed connected Lipschitz shape scaled by $`r`$, and each is simply connected. On each sector $`\beta`$ is the gradient of a Lipschitz map obtained by path integration (the local affine potentials agree up to translation and the circulation around contractible curves is zero). Apply [Conti–Dolzmann–Müller, Theorem 1.1 with its second input zero](https://arxiv.org/abs/1203.1138) on each sector to get rotations $`R_1,R_2`$ with $`L^p`$ error bounded by $`C_p\|\mathop{\mathrm{dist}}(\beta,\mathrm{SO}(2))\|_{L^p(A)}`$. Scaling the potentials by $`1/r`$ when rescaling the sector makes the constant independent of $`r`$. The overlap bounds $`r^{2/p}|R_1-R_2|`$ by the sum of those errors. Thus
```math
 \|\beta-R_1\|_{L^p(A)}^p\le C_p\sum_\tau s_\tau^p,
```
using the uniformly bounded face areas. A constant matrix integrates to zero around each circle. By Hölder on each circle and then integration in $`t`$,
```math
 r |b|^p \le C r^{p-1}\int_A|\beta-R_1|^p,
```
which proves (1).

## Why a very low total stretch gives one global label system

Each face has an axes angle modulo $`\pi/3`$: choose the polar rotation of its forward affine map from an oriented equilateral triangle. Changing which directed side starts the equilateral labeling changes this angle by a multiple of $`\pi/3`$. For adjacent faces its distance modulo $`\pi/3`$ is at most $`C(s_\tau+s_\sigma)`$, by comparing their common actual edge direction to the ideal ones. The faces intersecting the open annulus in their interiors are edge-connected through such faces (use generic paths through the open annulus that cross edges away from vertices). Sum along a simple face path from one reference face. If $`\sum s_\tau`$ is sufficiently small, every edge direction is within $`C\sum s_\tau`$ of one of the six reference directions and hence is labeled uniquely by proximity. On a face these are the directions of a single rotated equilateral triangle, so the resulting labels are coherent.

Now (1) at $`p=2`$ forces $`b=0`$ when $`\sum s_\tau`$ is small enough. A closed piecewise-affine field on the annulus with zero period is globally integrable since all loops are homologous to multiples of the circle. Its derivative is within $`C\sum s_\tau`$ in operator norm of the one reference inverse rotation, by the orientation comparison and the facewise affine estimate. The round annulus is uniformly quasiconvex: replace the portion of a segment that crosses the inner disk by a shorter circular arc just outside it, with length at most a fixed times the segment length in the limit. Integrating the derivative error along such paths implies that the map differs from a rigid rotation by a function with Lipschitz constant $`C\sum s_\tau`$. For a small threshold the map is bi-Lipschitz. A single translation fixes the lattice coset of its face vertex charts because all adjacent chart translations belong to the lattice.

A nonzero period therefore cannot be sustained cheaply across a thick near-equilateral band. However, a chain of bad Voronoi stars can break the band, and defects with period zero are not excluded. The remaining step would be to show that relevant exact optimizers furnish enough complete bands, or to bridge their gaps by another argument. No solution to #103 is claimed.
