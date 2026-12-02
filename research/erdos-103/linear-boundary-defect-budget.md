# A linear boundary-defect budget for finite-multiplicity optimizers

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This rules out a large class of exact optimizing contact structures using density, rather than just the contact rank.

**Theorem.** At a finite-multiplicity order take an exact optimizer of diameter $`D`$, add its convex hull sides to its full unit-contact graph, and call simple all-unit triangle and quadrilateral faces ordinary. Let $`b_*`$ count unit-edge occurrences on the walks of nonordinary bounded faces, and let $`P_{\mathrm{gap}}`$ be the sum of lengths of the nonunit hull sides. There is an absolute constant such that, for large $`D`$,
```math
           P_{\mathrm{gap}}+6b_*\ \ge\ \pi D-O(D^{3/4}).
```
In particular a sufficiently large exact optimizer with unit hull sides and only ordinary faces has infinitely many incongruent companions. More generally the same follows if $`P_{\mathrm{gap}}+6b_*=o(D)`$. The theorem does not exclude optimizers with a linear-size boundary/face defect budget.

## Clean orientation classes and a mixed area identity

The [finite multiplicity hull lemma](hull-endpoint-density.md) gives a connected contact graph and no sites on hull sides except their endpoints. Use triangular orientation classes, so edge directions in one class differ by multiples of $`\pi/3`$ (unoriented directions modulo $`\pi`$). Call a class **clean** if none of its unit edges occurs on the boundary walk of a nonordinary bounded face. There are at most $`b_*`$ nonclean classes. Every clean class's oriented edge vectors sum to zero separately on every bounded face: an ordinary triangle is entirely one class, opposite sides of an ordinary rhombus cancel in their classes, and a defect has no such edge. By summing all face boundaries the clean class's hull edge vectors sum to zero as well.

Assign independent rotation angles to the clean classes, leaving all other edge increments (in particular nonunit hull sides) fixed. For each angle choice the resulting increments still sum to zero around faces, so they integrate to site data by the [cycle-space argument](contact-face-rotation-modes.md). For small angles the boundary retains the cyclic order of edge directions, because its original directed edge directions are all distinct and the number of sides is finite. The signed area of the resulting boundary equals the sum of signed areas of all face walks, by cancellation of interior edges in the shoelace formula. This signed-area identity does not require a separate packing proof for the rotated positions.

For a clean class $`c`$ appearing on the hull, its hull vectors alone, in the inherited order, form a convex polygon $`K_c`$ up to translation, possibly a segment traversed in both directions. Indeed their sum is zero and their direction angles cycle monotonically. For each directed edge, the successive signed heights increase over the following half-turn and then decrease to zero, so their chain lies in its left closed half-plane. This also shows that the merged circular edge list of any two such chains is a convex chain. Equivalently, that merged list describes the Minkowski sum $`K_c+K_d`$: the supporting faces of a Minkowski sum at any normal are the sum of the supporting faces, so the area polygon's directed sides are the merge of the summands' sides (with parallel sides added when necessary).

Fix two distinct clean classes $`c,d`$ appearing on the hull. Apply $`\partial_{\theta_c}\partial_{\theta_d}`$ to the signed-area identity at the original orientations. To track this operation, the area of any closed walk with successive edge vectors $`e_i`$ is $`\frac12\sum_{i<j}\det(e_i,e_j)`$, valid also for degenerate walks. A term involving both rotations varies as a linear combination of sine and cosine of $`\theta_d-\theta_c`$, so the mixed derivative recovers the term's original value. Every other term disappears. The remaining hull terms, calculated just on the merged $`c,d`$ edge list, give the mixed part $`A(K_c+K_d)-A(K_c)-A(K_d)`$. On the face side, triangle areas are unchanged, defect walks have no edge in either class, and the only mixed terms come from rhombi whose two axes have classes $`c,d`$. Consequently
```math
       \sum_{\substack{\text{ordinary rhombi}\\\text{of classes }c,d}} A(\text{rhombus})
                  = A(K_c+K_d)-A(K_c)-A(K_d)>0 .
```
To check strict positivity without any nondegeneracy hypothesis, choose a unit side direction $`v`$ in $`K_d`$ and a nonparallel unit side in $`K_c`$ (directions of different classes cannot be parallel). Translate $`K_d`$ so it contains $`[0,v]`$. For $`t>0`$, $`K_c+tK_d`$ contains $`K_c+t[0,v]`$, whose area is $`A(K_c)+t|v|`$ times the width of $`K_c`$ perpendicular to $`v`$ in the added term. The width is positive. The shoelace formula on the merged edge list gives $`A(K_c+tK_d)=A(K_c)+t\big(A(K_c+K_d)-A(K_c)-A(K_d)\big)+t^2 A(K_d)`$. Taking the right derivative at zero proves strict positivity.

Thus every pair of distinct clean boundary classes requires at least one crossing rhombus. Put $`\delta(c,d)\in(0,\pi/6]`$ for their circular angular distance modulo $`\pi/3`$. Of the possible acute differences between their individual axes, only $`\pi/3+\delta(c,d)`$ is strictly above $`\pi/3`$. The other two are $`\delta(c,d)`$ and $`\pi/3-\delta(c,d)`$. An ordinary unit rhombus must have its acute angle strictly above $`\pi/3`$ (a shorter diagonal would be $`<1`$ or divide the face as a unit edge). Therefore each required crossing rhombus has area excess
```math
  A(\text{rhombus})-\sqrt3/2
       =\sin(\pi/3+\delta(c,d))-\sin(\pi/3)
       \ \ge\ c_0\delta(c,d)
```
for an absolute $`c_0>0`$, by the chord lower bound of this concave function on $`[0,\pi/6]`$. Rhombi counted for different pairs are distinct.

## Density allows only a linear excess budget

Let $`m`$ be the number of hull vertices, $`g`$ the number of nonunit hull sides, and $`B=b_*+g`$. A constrained triangulation of the augmented plane graph has $`2n-m-2`$ triangles by Euler's formula. Triangulate each ordinary rhombus by its short diagonal. Every ordinary triangular face contributes $`\sqrt3/4`$, and every ordinary rhombus contributes this baseline twice plus its area excess. The number of triangles filling nonordinary faces is at most $`B`$, the total number of edge occurrences on their walks. In fact if a face walk has length $`k`$, the added edges in it each split a face and contribute two new walk occurrences, giving $`k-2`$ triangles at termination, with repeated edges counted in $`k`$. This only uses that the unit graph is connected and all its vertices are already included. Nonordinary triangles have nonnegative area, so the full area is bounded below by
```math
 A(K)\ge \tfrac{\sqrt3}{4}(2n-m-2-B)
                  +\sum_{\rm ordinary\ rhombi}(A(\text{rhombus})-\sqrt3/2).
```
The triangular-lattice disk comparison gives $`n\ge (\pi D^2/4)(2/\sqrt3)`$, while $`A(K)\le\pi D^2/4`$ and $`m\le P(K)\le\pi D`$. Combining these yields
```math
      \sum_{\{c,d\}\ \rm clean\ boundary}\delta(c,d)\ll D+B .
```

## Spread of the hull edge normals

The [near-disk estimate](circular-minors-diameter-matching.md) gives a center where the support function $`h_K`$ of the hull differs from $`D/2`$ by $`O(\sqrt D)`$ uniformly. For any directional arc of width $`2w`$, take a smooth nonnegative cutoff $`\phi`$ equal to one on it, supported in twice the width, with $`\int \phi=O(w)`$ and $`\int|\phi''|=O(1/w)`$. Boundary length in this arc of outward normals is bounded above by
```math
   \int \phi\, dS_K=\int h_K(\phi+\phi'')\,d\theta
             \ll Dw+\sqrt D(w+1/w).
```
Here $`S_K`$ is the measure putting each side's length at its outward normal. The formula follows because $`h_K+h_K''=0`$ between these normals and the jump of $`h_K'`$ at a side normal equals that side's length. With $`w=D^{-1/4}`$, every such arc has total length $`O(D^{3/4})`$. A color interval modulo $`\pi/3`$ lifts to six such arcs, up to a common shift by $`\pi/2`$ from side directions to normals. Since each clean boundary class has a unit side, it follows that any color interval of radius $`w`$ contains at most $`C D^{3/4}`$ clean boundary classes.

Write $`k`$ for the number of clean boundary classes. If $`k>2C D^{3/4}`$, at least half the classes are at distance greater than $`w`$ from any fixed class. The preceding area bounds then give $`wk^2\ll D+B`$. If $`P_{\rm gap}+6b_*\le 2\pi D`$ we have $`B\le P_{\rm gap}+b_*=O(D)`$, so in this case $`k=O(D^{5/8})`$, contrary to $`k>2C D^{3/4}`$ for large $`D`$. Thus $`k=O(D^{3/4})`$ whenever the combined defect budget is at most $`2\pi D`$.

A triangular orientation class can account for at most six directed unit hull sides, because the strict convex hull uses any directed direction at most once. Clean unit sides therefore contribute total length $`O(D^{3/4})`$; nonclean unit sides contribute at most $`6b_*`$. The hull perimeter is $`\pi D-O(1)`$ or larger, by the area lower bound $`A(K)\ge\pi D^2/4-O(D)`$ and the isoperimetric inequality. Consequently $`P_{\rm gap}+6b_*\ge\pi D-O(D^{3/4})`$, as claimed. If $`P_{\rm gap}+6b_*>2\pi D`$ the claim is automatic.

This bound leaves open whether exact optimizers can pay such a defect budget and remain rigid. It does not identify the location of the nonordinary faces, and it does not follow from an asymptotically optimal density alone that their boundary incidences are sublinear.
