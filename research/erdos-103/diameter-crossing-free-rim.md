# Proper diameter crossings avoid an almost unit-width hull rim

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This gives geometric scope to the [exterior-cell comparison](boundary-contact-face-separation.md) independently of a crystalline model.

For a sufficiently large exact optimizer of diameter $`D`$, every proper intersection $`x`$ of two distinct diameter chords has
```math
                    \mathop{\mathrm{dist}}(x,\partial K)\ge 1-O(D^{-1/2}),
```
where $`K`$ is the hull. For any $`t<1-C D^{-1/2}`$ with a suitable absolute $`C`$, inside the open rim of depth $`t`$ the diameter chords are disjoint except at common endpoints on the hull. Every line-arrangement cell meeting the rim whose closure does not include a hull side segment can do so only in a sector between two diameter chords issuing from one shared hull endpoint. In particular, if the diameter graph is a matching, the entire open rim is in the union of the closed exterior line cells used in the lifting comparison.

## Near-boundary diameters point outward

Use $`R=D/2`$. The optimizer hull contains and is contained in concentric disks of radii $`R-\epsilon,R+\epsilon`$, with $`\epsilon=O(\sqrt D)`$, after translating their common center to zero. For completeness, the [area estimate](quantitative-hexagonal-interior-patches.md) gives $`A(K)\ge \pi D^2/4-O(D)`$, and Cauchy's width formula gives $`P(K)\le\pi D`$. [Bonnesen's inequality](https://faculty.uml.edu/dklain/Klain-Bonnesen.pdf#page=1) bounds the difference between circumradius and inradius by $`O(\sqrt D)`$. These two radii bracket $`D/2`$; the centers of the inscribed and circumscribed disks are separated by at most the difference of their radii because the smaller disk is contained in the larger. This gives the concentric version with an enlarged constant.

Let $`x`$ have hull depth $`\delta\le1`$, and choose a unit support normal $`n`$ with $`h_K(n)-x\cdot n=\delta`$. Such a normal exists because the depth is the radius of the largest centered disk at $`x`$. We have $`x\cdot n\ge R-\epsilon-1`$ and $`|x|\le R+\epsilon`$, so $`n`$ and $`x/|x|`$ differ by $`O(\sqrt{(\epsilon+1)/D})`$. Any diameter line has distance from zero at most $`\sqrt{(R+\epsilon)^2-R^2}`$, since its two endpoints at distance $`2R`$ both lie in the outer disk. Therefore a diameter line through $`x`$ makes angle $`O(\sqrt{(\epsilon+1)/D})`$ with the radial line. Orient its unit direction $`u`$ outward, so
```math
              u\cdot n\ge 1-C_0(\epsilon+1)/D=:c_D .
```
Its outward endpoint is at distance at most $`\delta/c_D`$ from $`x`$ by the support inequality.

At a proper crossing, the two outward endpoints are different. Their distances from $`x`$ are at most $`L=\delta/c_D`$. Both unit directions $`u,v`$ are close to $`n`$, in particular $`|u-v|\le1`$ for large $`D`$. The maximum of the convex function $`(a,b)\mapsto |a u-b v|`$ on $`[0,L]^2`$ is attained at a corner and is at most $`L`$, by checking the four corners. Unit separation yields $`L\ge1`$. Thus $`\delta\ge c_D=1-O(D^{-1/2})`$. If $`\delta>1`$, the bound already holds.

## Corridor decomposition of the rim

For $`0<s\le t`$, write $`K_s`$ for the inner parallel body of points of depth at least $`s`$. Every diameter meets the interior of $`K_t`$: its midpoint has distance $`O(\sqrt{D\epsilon})=o(D)`$ from zero, by the parallelogram identity and the outer radius bound. The chord thus gives two terminal arcs joining the outer hull to $`\partial K_t`$. Each terminal arc meets each offset curve $`\partial K_s`$ in exactly one point. This follows from concavity of hull depth along the chord: from an endpoint to the midpoint its first passage through a level strictly below the midpoint depth is strictly increasing and unique. The crossings of the offset curves vary continuously with $`s`$.

There are no proper intersections in the rim by the previous estimate. Hence the circular order of terminal arcs on $`\partial K_s`$ is constant for $`0<s<t`$. The open regions between consecutive arcs are sectors across the rim: one can parameterize each by the connected interval on $`\partial K_s`$ between its two consecutive crossings as $`s`$ varies. If the two outer endpoints are different, the sector limits onto the intervening hull arc, which contains a hull side segment and is on the boundary of that arrangement cell. To see the limit, use radial parameterization of the nested convex curves from the common inner-disk center: their radial functions converge uniformly to the hull's as $`s\downarrow0`$ (the scaled hull $`(1-s/(R-\epsilon))K`$ is contained in $`K_s`$). The other possibility is that the two arcs terminate at the same hull vertex, which is then incident to at least two diameter chords. This proves the claimed localization of nonexterior cells, including the matching case by taking closures across the terminal arcs.

Thus nonaligned shared edges of two contact faces bordering nonunit hull sides cannot lie in this rim except in shared-endpoint sectors or at isolated cable intersections as allowed by the earlier comparison. A matching over a subset of diameters is not enough: omitted chords may create the shared-endpoint sectors. The behavior deeper in the hull and the effect of repeated diameter endpoints remain open.
