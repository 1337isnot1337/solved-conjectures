# Bounded hull sides still allow only a square-root diameter matching

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. The [replacement theorem](bounded-hull-sides-by-replacement.md) requires bounded hull sides and $`\Omega(D)`$ diameter pairs at large finite-multiplicity orders. The construction below shows those improvements, together with near-optimal area and density, cannot alone improve the $`\Omega(\sqrt D)`$ matching bound.

For arbitrarily large $`D`$ there is a unit-separated planar set of diameter $`D`$, with
* $`n=\pi D^2/(2\sqrt3)+O(D)`$ sites;
* a hull lying between concentric disks of radii $`D/2\pm O(1)`$, with all hull sides of length at most three;
* $`\Theta(D)`$ hull vertices, all diametral;
* at most $`\sqrt D`$ disjoint diameter edges, even though there are $`\Theta(D)`$ diameter edges.

These sets are not claimed to be exact optimizers. In fact the boundary sampling below can be kept free of unit contacts.

## Sample the regular Reuleaux boundary

Let $`k`$ be a large odd integer and take $`D=k^2`$, $`R=D/2`$. Let $`P_k`$ be the regular $`k`$-gon whose longest diagonals have length $`D`$, with circumradius $`\rho=D/(2\cos(\pi/(2k)))`$. The associated [regular Reuleaux polygon](https://doi.org/10.4153/CMB-1970-037-1) $`B_k`$ of width $`D`$ is the intersection of the closed disks of radius $`D`$ centered at the corners of $`P_k`$. Its boundary consists of $`k`$ equal arcs of radius $`D`$, one centered at each corner, spanning angle $`\pi/k`$. Each arc joins the two corners farthest from its center. Constant width implies diameter $`D`$. The body lies between disks with radii $`R-O(1),R+O(1)`$: for the inner bound use $`B(0,D-\rho)`$, and for the outer bound, in any outward radial direction there is a center with opposite projection at least $`\rho\cos(\pi/k)`$, so every $`x\in B_k`$ has $`|x|\le D-\rho\cos(\pi/k)`$. Both bounds differ from $`R`$ by $`O(D/k^2)=O(1)`$.

Keep all the corners and subdivide each arc into $`\lfloor \pi k/2\rfloor`$ equal intervals, keeping their endpoints. Each interval has arc length in $`[2,3]`$ for large $`k`$; hence the sampled hull sides have length at most three. The number of sampled points is $`k\lfloor\pi k/2\rfloor=\Theta(D)`$. Every boundary sample is extreme since the Reuleaux boundary has no line segments. The sampled hull contains $`P_k`$, whose inradius $`\rho\cos(\pi/k)=R-O(1)`$ gives the required hull disk sandwich.

The sampled sites are pairwise farther than one, not only for consecutive sites. Parametrize the boundary counterclockwise by arclength $`s`$ and write $`r_-,r_+`$ for the concentric inner and outer disk bounds on $`B_k`$. Away from corners the derivative of radial angle is $`p\cdot n/|p|^2\ge r_-/r_+^2`$, where $`n`$ is the outward unit normal. On either boundary path between distinct samples the length is at least two. Thus the smaller radial angle between them is at least $`2r_-/r_+^2`$. Their Euclidean distance is at least $`2r_-\sin(r_-/r_+^2)`$, which tends to two. Finally insert a unit triangular lattice within the disk of radius $`\rho\cos(\pi/k)-2`$, keeping all its sites there. The reverse triangle inequality keeps these sites farther than one from every sample. Area comparison by fundamental cells within bounded distance of the disk gives $`\pi D^2/(2\sqrt3)+O(D)`$ lattice sites, and the boundary samples contribute $`O(D)`$ more. The new interior sites do not change the hull.

## The small set meeting all diameter pairs

Every boundary sample on an arc is at distance $`D`$ from that arc's center, also a sampled corner. If a sample $`p`$ lies in the relative interior of an arc, its unique outward normal $`u`$ points away from its center $`v`$. In any diametral pair $`p,q`$, the vector $`p-q`$ is outward normal at $`p`$: a larger projection of any point of $`B_k`$ would contradict its diameter $`D`$. Therefore $`q=p-Du=v`$. Thus every diameter pair is incident to a corner, and the $`k=\sqrt D`$ corners form a vertex cover. The interior lattice sites cannot be diametral since diameter endpoints are extreme. The standard planar diameter-graph bound gives $`O(D)`$ total pairs, and the arc endpoints' coverage gives $`\Omega(D)`$.

This construction blocks a purely hull-geometric upgrade from short sides and linear cable count to a linear matching. It does not satisfy the positive contact-stress condition of a finite-multiplicity optimizer. Any improvement now needs a linkage, exact optimality, or other information not present in this model.
