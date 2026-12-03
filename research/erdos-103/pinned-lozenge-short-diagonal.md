# A four-corner pinned lozenge must stretch its short lattice diagonal

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This determines a specific expanding anchor pair for a full lozenge patch, without assuming equal effective conductances. The four anchors are four sites, not four cut contacts.

**Theorem.** Let $`P_0`$ be an equilateral triangle of integral side length $`L\ge2`$ in the unit triangular lattice, or a lozenge of side length $`L`$ formed by two such triangles sharing a side. Suppose every lattice site of $`P_0`$ is labeled by a distinct site of a finite-multiplicity exact optimizer, with pointwise displacement less than a sufficiently small absolute $`\epsilon`$ in a common frame. Let $`S`$ be all labeled sites except the three or four corners. Assume the sites of $`S`$ are strictly interior to the optimizer hull and have no unit contacts outside their labeled patch.

- The triangular case is impossible.
- In the lozenge case let $`d`$ be the actual distance between the two corners on the nominal short diagonal (the diagonal of length $`L`$). Let $`\ell_i`$ be the actual four corner-to-corner side chords, and let $`T`$ be the sum over all nominal unit edges of the patch of actual length minus one. Then $`\ell_i<L`$, $`d>L`$, and for some absolute $`c>0`$,
```math
 d-L\ \ge\ c\left(\sum_{i=1}^4(L-\ell_i)+T/L\right).
```
In particular at least one nominal edge in the short-diagonal chain is stretched. The argument does not require a contact chain on the long diagonal, and its length need not be checked.

## Pinning forces both side contacts and strict containment

A site of $`S`$ cannot have all its unit contacts in a closed half-plane through that site, by the feasible single-site motion in the [polyhex perimeter bound](polyhex-boundary-contact-budget.md). Every unit contact incident to $`S`$ stays within the patch and joins nominal nearest neighbors as the next lattice length is $`\sqrt3`$. At a nominal side site other than a corner, available steps are contained in the four consecutive directions of an inward closed half-plane. The two extreme directions are the two opposite steps along the side. If either of them is missing as an actual contact, the remaining possible directions fit in a sector of angle $`120^\circ+O(\epsilon)<180^\circ`$. Thus each side chain consists of unit edges.

Use the [pinned equilibrium](pinned-contact-boundary-expansion.md), with the corners as the fixed sites. Each component of $`S`$ has at least one attached corner; otherwise the component translates. The positive harmonic formula writes each point as a convex combination of the component's attached corners with strictly positive coefficients (via the discrete minimum principle). Those attached corners cannot be collinear: then the entire component lies on that line and moving a site transversely has zero derivative on all incident contacts, a contradiction. Thus each site of $`S`$ is strictly inside the convex hull $`Q`$ of the actual corners. An intermediate site on a side chain, which exists for $`L\ge2`$, is strictly inside $`Q`$ and not on the chord on its boundary. Triangle inequality along the unit chain gives $`\ell_i<L`$ on every side.

## The area budget singles out the short diagonal

Transport the full nominal triangular mesh to the actual sites. It remains an embedded triangulation for sufficiently small $`\epsilon`$, as in [the enclosing cycle argument](no-enclosed-near-lattice-defects.md). Each face has all side lengths in $`[1,1+2\epsilon]`$. In this cube the three partial derivatives of the area of a triangle with respect to its side lengths are bounded below by an absolute positive constant (they are positive at the equilateral triangle). Each nominal edge is counted at least once by the resulting face-area lower bounds. Therefore the area of the transported mesh exceeds or equals $`|P_0|+c_1 T`$. It is strictly smaller than $`|Q|`$: the whole mesh lies inside $`Q`$, but at least one of its boundary vertices lies strictly inside $`Q`$. Indeed if its region were all of $`Q`$ then such a vertex would not be on the region boundary. A proper closed polygonal subset of $`Q`$ omits positive area.

For a triangle, $`Q`$ has three sides less than $`L`$ and pointwise distance errors give all three lengths $`L+O(\epsilon)`$. In a neighborhood of the equilateral triangle the area is strictly increasing in each side length, so $`|Q|<|P_0|`$, a contradiction.

For a lozenge, split $`Q`$ along the actual short-diagonal chord. Its two triangles each have two sides of length $`\ell_i`$, for the corresponding distinct side indices, and the common side $`d`$. All six lengths counting repetitions are $`L+O(\epsilon)`$. By homogeneity, on that neighborhood the side derivatives of area are between $`c_2 L`$ and $`C_2 L`$. Write $`F(x,y,z)`$ for triangle area as a function of side lengths. Comparing the four actual sides to $`L`$ at fixed $`d`$ yields
```math
 |P_0|+c_1T < |Q|
 \le 2F(L,L,d)-c_2L\sum_i(L-\ell_i).
```
Since $`|P_0|=2F(L,L,L)`$ and $`F(L,L,d)`$ is strictly increasing in this range, the inequalities first imply $`d>L`$. The upper derivative bound now gives the displayed quantitative result. The actual path along the nominal short diagonal has $`L`$ edges, and its length is at least $`d`$, proving the forced stretch.

The gap for #103 is finding such boundary geometry or an equivalent area comparison for arbitrary pinned components. A nearly triangular mesh alone does not require its fixed sites to be only its corners, nor does this argument control the number of exact optimizers.
