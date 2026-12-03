# A rotation defect across a near-hexagonal annulus costs linear stretch

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. Complements the [translation-period bound](annular-lattice-holonomy.md): this test does not assume a coherent global labeling of the six lattice directions.

## Orientation winding and its cost

Suppose an embedded mesh covers $`A=\{r<|x-x_0|<2r\}`$, $`r\ge1`$, and each triangle whose interior meets $`A`$ has all lengths in $`[1,1+\eta]`$, for a sufficiently small absolute $`\eta`$. Let $`s_\tau`$ be the sum of the three length excesses of face $`\tau`$. Each triangle has a local triangular axes angle $`\theta_\tau\bmod p`$, $`p=\pi/3`$, given by the polar rotation of the affine map from an oriented equilateral triangle. Every directed edge angle differs modulo $`p`$ from $`\theta_\tau`$ by at most $`C s_\tau`$ (the Gram estimate used in [the box fit](square-root-scale-hexagonal-patches.md)). Adjacent triangles therefore have a unique small signed difference
```math
  \delta_{\tau,\sigma}\in(-p/2,p/2),\qquad
  |\delta_{\tau,\sigma}|\le C(s_\tau+s_\sigma).
```
Transport along an oriented transverse curve by summing these differences at its edge crossings.

For a closed curve this sum is in $`p\mathbb Z`$. Around an interior vertex of $`A`$, all incident faces are near-equilateral (the annulus is open), so exactly six meet there, by their angular sum $`2\pi`$. The sum of the six small differences is less than $`p`$ in modulus for sufficiently small $`\eta`$; being a multiple of $`p`$ it is zero. During a homotopy within $`A`$, crossing an edge tangency inserts two opposite increments and crossing an interior mesh vertex adds or subtracts its zero circulation. Hence the transport on a generic counterclockwise circle of radius $`t\in(r,2r)`$ is $`kp`$ for a fixed integer $`k`$. Equivalently the small differences define a closed orientation cochain on the annular dual mesh.

For each such circle,
```math
 |k|p\le C\sum_{\tau:\ \tau^\circ\cap \partial B(x_0,t)\ne\varnothing}s_\tau.
```
To see the bounded multiplicity in this sum, a triangle has three line segments as boundary and each can have at most two transverse intersections with the circle. Also a triangle intersects circles at only a set of radii of span at most its diameter, less than two. Integration over $`t`$ gives the linear lower bound
```math
                  \sum_{\tau:\ \tau^\circ\cap A\ne\varnothing}s_\tau
                   \ \ge\ c r |k| . \tag{1}
```
If $`k=0`$, the axes angle instead has a real lift on the band: fix one face lift and sum the differences along any face path, since every closed path has zero sum. If a face meets the round band in more than one piece, the lift has the same value on all pieces. In fact any two of its points in the band can be joined by an arbitrarily small generic perturbation of the direct segment with the inner-disk portion replaced by a short circular detour. This path stays in a ball of absolute radius about the face, by the chord-to-arc length bound. It crosses only a bounded number of near-equilateral faces, each a bounded number of times (the path uses finitely many straight segments and one arc, and all crossed faces have area bounded below and diameter below two). Thus the possible difference on two pieces of one face is a multiple of (p) of size (O(\eta)<p). The equilateral edge labels then agree across shared edges. Indeed the same actual edge angle is within $`O(\eta)`$ of one direction indexed by each lift, and the two lifts differ by $`O(\eta)`$, so the index modulo six is identical. This brings the band under the translation-period bound. No assumption of small *total* stretch is needed in either conclusion.

## The winding detects coordination charge inside a mesh loop

Suppose there is a simple positively oriented mesh edge cycle $`\Gamma`$ in the band winding once about $`x_0`$, with its interior-side boundary star also in the near-equilateral mesh (for example take the cycle at clearance more than two from the annular boundaries). The enclosed disk can contain arbitrary other mesh triangles; no length bound is imposed there. For a boundary vertex $`v`$ of that triangulated disk let $`m_v`$ count its incident triangles inside the disk and write $`\alpha_v`$ for the interior angle of the cycle there. Then transport along an inward push-off of $`\Gamma`$ contributes $`m_v p-\alpha_v`$ around $`v`$, summed over the cycle. To check this, go from the reversed incoming edge to the outgoing edge clockwise through the $`m_v`$ interior angles. Each angle $`\alpha`$ contributes the unique small step $`p-\alpha`$ for the edge direction classes modulo $`p`$. Adding face directions between pairs of edge directions gives the same sum via the increments $`\delta`$: the face-to-edge offsets at shared edges cancel. The reversal of an incoming edge adds $`\pi=3p`$, which does not change its direction class. Since the turns of a positively oriented simple polygon sum to $`2\pi`$,
```math
 kp=\sum_{v\in\Gamma}(m_v p-\alpha_v)
    =p\left(6-\sum_{v\in\Gamma}(3-m_v)\right).
```
Writing $`d_v`$ for the mesh degree at an interior vertex, Euler's disk identity gives
$`\sum_{\Gamma}(3-m_v)+\sum_{\mathrm{int}}(6-d_v)=6`$: the angle counts sum to three per face and the disk has $`2V_{\mathrm{int}}+V_{\partial}-2`$ faces. Thus
```math
 k=\sum_{v\in\mathrm{int}(\Gamma)} (6-d_v).
```
For instance a disk fan with a single interior degree-five vertex gives $`k=+1`$. The interpretation of five- or seven-coordinated sites as rotation defects is standard; see [Irvine, Hollingsworth, Grier and Chaikin](https://pmc.ncbi.nlm.nih.gov/articles/PMC3785718/). The inequality above uses total linear mesh stretch rather than a physical energy ansatz.

## Consequence for a clear band in an exact optimizer

By [the Delaunay clearance criterion](delaunay-mesh-away-from-bad-stars.md), a round band inside the hull, more than one from the hull boundary and more than two from every bad site, has a regular mesh, and its total face stretch is bounded by the truncated Voronoi deficits within distance two of it. For finite multiplicity, any such band with $`k\ne0`$ therefore spends $`\Omega(r|k|)`$ of that local deficit. For collections of these bands with disjoint buffered annuli, the sum of $`r|k|`$ is $`O(D)`$ by the global deficit. If $`k=0`$ and the translation period is nonzero, the previous sublinear-power bound applies instead. Bad-site chains may block complete bands, and clusters with neither kind of period remain possible. This does not prove the conjecture.
