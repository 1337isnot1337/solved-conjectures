# Side anchors must pay for the area lost by inward-bending boundary chains

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. Extends the [cotangent area test](pinned-polygons-cotangent-area.md) to marked sites anywhere along the sides. It does not exclude arbitrary side anchor arrangements.

Let $`P_0`$ be a convex polygon in a unit triangular lattice, with true lattice corners and all sides on lattice axes. Label every lattice site of $`P_0`$ by distinct sites of a finite-multiplicity exact optimizer within $`\epsilon`$ of the nominal sites in a common frame, for a sufficiently small absolute $`\epsilon`$. Mark all corners and any additional side sites, including all side sites having an exterior unit contact or lying on the hull of the optimizer. There is no restriction on contacts of the strictly interior sites of $`P_0`$. Let $`Q`$ be the actual corner polygon and $`M`$ the full transported nominal unit mesh. Put $`T=\sum_e(|p_{e_1}-p_{e_2}|-1)`$ over the fine mesh edges, so $`A(M)-A(P_0)\ge cT`$ as in the earlier area test.

For each side $`i`$ use its actual corner chord as an $`x`$-axis, going counterclockwise around $`Q`$, with positive $`y`$ inward. In these coordinates let $`y_F`$ be the piecewise-linear function through all side sites and $`y_A`$ the function through only the marked ones. Projected $`x`$-coordinates increase in side order: each nominal unit step is perturbed by $`O(\epsilon)`$, and the chord direction differs from nominal by $`O(\epsilon)`$. Define
```math
 O=-\sum_i\int y_A\,dx,\qquad
 I=\sum_i\int(y_F-y_A)\,dx,\qquad
 O_+=\sum_i\int\max(0,-y_A)\,dx.
```
These are signed outward area supplied by the anchor polygon, inward indentation of the fine boundary relative to it, and a nonnegative upper bound on outward area supplied. Let $`B`$ sum the stretches of fine side edges whose two endpoints are both marked.

**Theorem.** $`I\ge0`$, strictly positive if any side site is unmarked. For any nominal corner triangulation with cotangent weights $`w_e`$ and actual and nominal corner chord lengths $`r_e,r_e^0`$,
```math
 O+\tfrac14\sum_e w_e(r_e^2-(r_e^0)^2)
 = A(M)-A(P_0)+I+\mathop{\mathrm{Conf}}(Q)\ \ge\ cT+I. \tag{1}
```
The nonnegative term $`\mathop{\mathrm{Conf}}(Q)`$ is the half-Dirichlet energy minus area of the coarse affine map. In particular, for cyclic nominal corners with circumcenter in or on the polygon and circumradius $`R`$,
```math
 O_++(1+\epsilon)R B\ \ge\ cT+I. \tag{2}
```
If the entire side chains are unit contacts (for example, no two marked sites are consecutive along any side), then $`B=0`$. In that case either some marked site protrudes to the exterior of its corner chord or $`T=I=0`$. Thus the corner-only exclusion survives extra marks that stay on or inward of those chords, whenever at least one side site remains unmarked. No lower bound independent of the bend angles is claimed.

## Local turning and the exact indentation

At an unmarked side site there are no unit contacts outside the patch. The nominal nearest-neighbor slots are contained in the inward half-plane, with two extreme slots tangent to the side. Both tangent contacts must be present. Otherwise all allowable directions span at most $`120^\circ+O(\epsilon)<180^\circ`$, and the site can move away from them with the optimizer hull fixed. More generally all contacts of this strictly interior site cannot lie in any closed half-plane, by the same one-site motion.

Write $`s_-`$ and $`s_+`$ for the slopes immediately before and after an unmarked site. The other allowable contact directions are in the inward interval between the two tangent contacts (the perturbation retains their positive angular margins). The inward interval has angular length $`\pi+\arctan s_- -\arctan s_+`$. It must exceed $`\pi`$; hence $`s_->s_+`$. Therefore each chain between consecutive marks is strictly concave at its unmarked breakpoints and lies inward of its anchor chord. It also gives an exact sum for $`I`$: an unmarked vertex of projection $`x`$ between consecutive anchor projections $`a,b`$ contributes
```math
 \tfrac12(x-a)(b-x)(s_--s_+).
```
Indeed subtract the chord, and represent the remaining piecewise-linear graph as a sum of tents vanishing at $`a,b`$. A unit slope drop at $`x`$ gives a tent with height $`(x-a)(b-x)/(b-a)`$; integrating gives the factor. As an arithmetic check, at projections $`0,1,3,4`$ with heights $`0,3,4,0`$, the two slope drops are $`2.5,4.5`$; both trapezoid and tent formulas give area $`10.5`$.

## Signed area and the adjacent-mark correction

Integrating the signed boundary contributions side by side gives $`A(M)=A(Q)-\sum_i\int y_F\,dx=A(Q)+O-I`$. This is the shoelace formula for the pieces relative to their individual corner chords and does not presume the polygon through the marked sites is convex. Combine it with the [corner cotangent identity](pinned-polygons-cotangent-area.md) to get (1).

For cyclic nominal corners all interior weights are zero and each boundary weight $`w_i=\cot(\delta_i/2)\ge0`$, where $`\delta_i\le\pi`$ is the angular gap of that side at the circumcenter. If the nominal side length is $`L_i`$, this gives $`w_iL_i=2R\cos(\delta_i/2)\le2R`$. All side edges with an unmarked endpoint have length one by the tangent-contact argument. Hence $`r_i\le L_i+B_i`$, where $`B_i`$ is the stretch contributed to $`B`$ by side $`i`$ and $`B_i\le2\epsilon L_i`$. Therefore
```math
 \tfrac14 w_i(r_i^2-L_i^2)
 \le \tfrac14w_i(2L_i+B_i)B_i\le (1+\epsilon)RB_i.
```
Use $`O\le O_+`$ in (1) to obtain (2). The open obstacle is that the optimizer can place genuine anchors slightly outward and the small bend terms need not give a macroscopic cost. Neither near-lattice closeness nor local finite multiplicity bounds that outward contribution by something smaller than the right side.
