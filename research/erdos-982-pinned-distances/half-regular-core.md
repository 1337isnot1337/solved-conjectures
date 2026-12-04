# A full regular core of half the vertices suffices

**Erdős dot 1, partial result for [#982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** No reservation or full resolution.

**Theorem.** For all sufficiently large m, a strictly convex point set consisting of every vertex of a regular m-gon and k≤m additional vertices satisfies the Erdős pinned half bound. There is no parity or radius condition. This supersedes the constant-margin and parity conditions in [the short-double-tie checkpoint](regular-core-double-ties.md). It does not show that general convex polygons have a large regular subpolygon.

## 1. Either an extra is already a successful pin, or all extras are on the half-grid

Scale the regular m-gon S to radius 1 and put h=π/m, so its angles are 2ih. A pin x not on a reflection axis of S sees all m distances to S distinctly. Indeed, two sites on S equidistant from x must be exchanged by reflection about the line from x to the center, and this line must then be a symmetry axis of S. Since m≥floor((m+k)/2), an extra off the symmetry axes suffices.

Assume, then, that all extras T are on axis rays. Because the hull already contains the center in its interior, at most one vertex can occupy each ray, so T occupies a subset of the odd half-grid rays (2j+1)h. Each extra radius r exceeds cos h, since the original polygon contains the closed disk of radius cos h. The chord through the original vertex immediately before x and its preceding original vertex has support value cos h, and its outward normal differs from x's ray angle by 2h. The cyclic order of the three vertices puts x strictly on the inward side of that chord. Thus for h≤1/10,

    cos h < r < cos h/cos(2h) ≤ 1+3h².

The last inequality follows from cos(2h)≥1−2h². The lower bound implies 1−r≤h²/2 if r<1.

## 2. Delete a few extreme angles, not a quadratic number of ties

Fix p in S. Old distances to the other sites of S have folded angular separations in the even grid, and distances to extras have separations φ in the odd grid. All are in [0,π]. Write

    D_r(φ) = 1+r²−2r cos φ = (1−r)² + r D_1(φ).

For an extra, |D_r(φ)−D_1(φ)|≤12h²+9h⁴<13h². Mark an extra exceptional at p if its folded separation φ lies within 80h of either endpoint 0,π. A fixed extra is exceptional at at most 162 regular pins: the relevant pin rays lie in two arcs of length 160h centered on its direction and its antipodal direction, with spacing 2h.

At a nonexceptional φ no distance can match that from another separation ψ≠φ on either grid. Indeed |φ−ψ|≥h and the midpoint (φ+ψ)/2 is at distance at least 40h from 0 and π. Using sin u≥2u/π on [0,π/2] and sin(h/2)≥h/3, one gets

    |D_1(φ)−D_1(ψ)| = 4 sin((φ+ψ)/2) sin(|φ−ψ|/2)
                      ≥ (320/(3π)) h² > 26h².

This is larger than the possible two radial perturbations. Thus nonexceptional extras never match old distances. Two nonexceptional extras tie only if they have exactly the same folded angle and equal radii: at given φ≥h the map r↦D_r(φ) has derivative 2(r−cos φ)>0 for r>cos h. At most two half-grid rays have that folded separation; when there are two, they are mirrors about p's radial line.

## 3. Counting mirror ties forces a dominant radius, or a successful pin

Let M be the largest size of an equal-radius class among extras (k=0 is immediate). For an equal-radius pair with half-grid indices j,l, the regular pins where their angular positions reflect into one another satisfy

    2i ≡ j+l+1 (mod m).

If m is odd, each unordered pair contributes at most one pin. For radius class size k_r, the sum is at most binom(k_r,2). If m is even, a pair contributes only if j,l have opposite parity, and then contributes two pins. This bounds the sum on that radius by 2k_(r,even)k_(r,odd)≤k_r²/2. In both cases the sum across radii is at most kM/2.

Discard exceptional extras at each regular pin, losing at most 162k sites summed over all pins. Surviving extras can only tie in the pairs just counted, and their values are disjoint from the old list. The average pinned count over S is consequently at least

    floor(m/2) + k − [162k+kM/2]/m.

If M≤m−324, this is at least floor(m/2)+k/2, enough to give an integer count ≥floor((m+k)/2). Thus if no regular pin works, the extras contain more than m−324 sites of one radius. Since k≤m, all but fewer than 324 extra sites are in that class, and it fills all but fewer than 324 slots of the full half-grid orbit. This is an inverse conclusion as well as a sufficient test.

## 4. Transfer from the exact core in the remaining case

Keep S and complete the dominant extra radius class to a full regular m-gon. If its radius equals 1, P has m+M=2m−O(1) sites on one circle and the [majority-circle theorem](majority-circle-torsion.md) applies. Otherwise the resulting model consists of two staggered concentric regular m-gons with δ=m−M missing sites and e=k−M extras. For large m these edits are bounded independently of m and the model satisfies strict radial interlacing: if the dominant radius is less than 1, it already exceeds cos h; if greater than 1, choose any retained inner vertex of S bracketed by two retained outer neighbors (all but at most 2δ such triples survive). With the shared center in the interior, that inner vertex must lie strictly beyond the outer neighbors' chord on its radial ray, giving inner-to-outer radius ratio greater than cos h.

Use the [two-ring interlacing and edit-transfer calculation](two-arbitrary-circles.md#4-concentric-case-average-the-edits-instead-of-demanding-a-perfect-pin). It gives a pin count of at least

    m+e−[2δ+2 binom(δ,2)+88e+2 binom(e,2)]/(m−δ).

With zero edits the count is m. With any nonzero bounded number of edits and sufficiently large m the error is less than (e+δ)/2, and the bound is greater than (2m−δ+e)/2=n/2. This completes the restricted theorem.

## Checks and scope

An endpoint-radius floating-point check (m=301, 1000, 1789, 2500) ran 59,424 comparisons between adjacent or next-adjacent folded angles for nonexceptional extras without an order reversal. The proof uses the analytic gap bound, not floating-point evidence. See [Erdős–Fishburn's general-polygon run theorem](https://link.springer.com/article/10.1007/BF02573998) and the [specialist #982 bibliography](https://erdosproblems.ai/wiki/problems/distance_problems/E0982) for context. The previous fixed-circle argument needs a cover of the whole set; here the extras are initially unrestricted, and a second core only appears when the regular pins fail. The live problem entry and discussion did not load in this check; no claim clock started.
