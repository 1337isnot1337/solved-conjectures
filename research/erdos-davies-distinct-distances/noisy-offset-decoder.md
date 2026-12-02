# A noisy distance-to-offset decoder: a band-free two-coset obstruction

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). The [weighted phase inverse](density-free-weighted-phase-inverse.md) previously used distinctive nominal bands to decode offsets, and then used accurate geometric separation at the recovered grid scale. This note allows exact collisions between offsets, and the two-coset obstruction and radial conclusion have **no** accuracy hypothesis at that scale.

## Hypotheses and conclusion

Let $`A`$ be an isosceles-free set of $`n\to\infty`$ points assigned to centers on the unit circle, with maximum plane fit $`\rho=o(\mathop{\mathrm{diam}}A)`$. Suppose $`\Delta/n\to1`$. Suppose there is a decoder $`g`$ from each squared distance to a single nominal unsigned angular offset of the center sites, such that
```math
 e=\Pr_{p,q\in A}\big[g(|p-q|^2)\ne \mathop{\mathrm{unsigned}}(\theta(q)-\theta(p))\big]=o(1).
```
The independent draws are uniform and may coincide; set $`g(0)=0`$. The decoder can be chosen by taking a most common actual offset for each label. Thus a label can occur at several offsets, even for every label; the assumption is only that the minority offset pairs have total mass $`o(1)`$.

Then after deleting $`o(n)`$ points the recovered occupied centers must be a density-one subset of an exact regular polygon, with uniformly asymptotically equal populations. In that retained set, if $`h`$ is the largest site diameter, *every* site's width projected onto its radial direction is $`o(h)`$. In particular, if every point lies on the radial line of its assigned center, the above assumptions cannot all hold. The conclusion does not say that all ordinary site diameters are small relative to the newly recovered site spacing.

## 1. Decode and trim

First remove all individual pins whose original probability of a decoding error exceeds $`\sqrt e`$; when $`e=0`$ remove none. This costs $`o(n)`$ points, by Markov, and guarantees $`o(n)`$ errors uniformly per surviving pin. These bounds continue to hold after further deletions. For each pin, push its exact distance law through $`g`$, then split unsigned offsets into fair signed copies. Comparing with the true symmetrized angular row costs at most the fraction of its decoding errors in TV. The exact pinned distance laws (with self labels) have pairwise TV distance at most $`(\Delta-n+1)/n`$, so the true symmetrized rows are uniformly $`o(1)`$-close. The [density-free weighted inverse](density-free-weighted-phase-inverse.md) makes the point-weight law $`o(1)`$-close to uniform on one or two exact cosets. Trim the sites outside the cosets and those whose relative discrepancy from the common ideal mass is more than a slowly vanishing threshold; this costs $`o(n)`$ points. The retained occupied sites fill all but $`o(q)`$ sites of the model, where $`q`$ is its subgroup order, and have sizes $`m+o(m)`$ uniformly, with $`m`$ the retained mean. The near-floor property survives all deletions, and $`n=\Theta(qm)`$ below denotes the retained size.

We have $`q\to\infty`$. In the original diameter-normalized coordinates the deleted mass is $`o(1)`$, while the [near-floor limit](finite-near-floor-limits.md) is a nonatomic circle law; a bounded number of centers within vanishing rescaled fit of all surviving points is impossible. Also $`\rho=o(1)`$ since the points are within $`\rho`$ of the unit circle and $`\rho=o(\mathop{\mathrm{diam}}A)`$ implies $`\mathop{\mathrm{diam}}A=O(1)`$.

If all retained site diameters vanish exactly on a subsequence (one point per retained occupied site), the [group-offset dispersion bound](annular-packing.md#dispersion-with-group-labels-and-partial-translations) already contradicts $`\Delta=O(n)`$: angular labels are injective and the $`(1-o(1))n^2`$ correctly decoded ordered segments occupy $`O(n)`$ cells (a length label gives at most two signed offsets). So below we may take $`h>0`$, the maximum retained site diameter.

## 2. The exact label budget with misassignments

For a folded offset $`k`$ let $`\mathcal L_k`$ be the full retained palette of labels decoded to $`k`$. In a genuine two-coset case, translate the phases to $`H\cup(t+H)`$ with $`2t\notin H`$; a folded cross offset has *exactly one* ideal partner at each pin center. In a single regular polygon (also the union case $`2t\in H`$), a nonzero non-antipodal offset has two. Write $`b=1`$ for the family of cross offsets in the first case, $`b=2`$ for the bulk offsets in the second. This counts ideal partners; some may be missing.

At a fixed reference pin, every incident decoded label in $`\mathcal L_k`$ is either from the at most $`b`$ corresponding sites or a decoding error **entering** $`k`$. Every pin misses only the total palette slack, $`o(n)`$, across all decoder bins. Since the sum of incoming errors at the reference pin is $`o(n)`$, for all but $`o(q)`$ offsets of the designated family,
```math
 |\mathcal L_k|\le b m+o(m).
```
All errors are uniform after choosing thresholds tending to zero slowly. Given any two pins $`p,p'`$ at a fixed site, the sum of their true-offset errors **leaving** the bins is $`o(n)`$. For all but another $`o(q)`$ offsets, both pins therefore decode all but $`o(m)`$ of the edges to their true partners correctly. Both rows realize $`bm+o(m)`$ distances in this sense if all partners are present; at most $`o(q)`$ offsets fail this last occupancy condition. Each of these conclusions is uniform for the pair of pins, though the exceptional shifts can depend on them. No relation between the sizes of distinct nominal chord bands has been used.

Whenever the full row distances of the two pins under comparison, measured in squared units, lie in an interval of width $`O(h)`$, the full row means differ by $`o(h)`$. In fact the correctly decoded parts share all but $`o(m)`$ labels since they are contained in $`\mathcal L_k`$; the full rows have the same cardinality and each has already distinct entries. Cancel shared labels, and subtract a common origin for the remaining values to bound their sum difference by $`o(m)O(h)`$. The same cancellation works for an individual branch if the correctly decoded labels of the two possible branches are in disjoint intervals: the near-saturation by a single pin bounds the number of global labels in each branch interval by $`m+o(m)`$. To obtain this bound, subtract the $`m-o(m)`$ correctly decoded labels witnessed by the other branch from the upper bound $`2m+o(m)`$ on $`|\mathcal L_k|`$.

## 3. A genuine two-coset configuration is impossible

Take a site of diameter $`h`$ and two pins realizing it. Pick two good folded cross offsets in fixed separated bulk angle ranges, for example near $`\pi/3`$ and $`2\pi/3`$. There are $`\Theta(q)`$ candidates in each range since the cross offsets are equally spaced before folding, and each has exactly one ideal partner irrespective of how close the two cosets are to each other. At each selected partner the full squared-distance range over the two pins and partner points is $`O(h)`$: each of the two actual clusters has diameter at most $`h`$, and all distances are bounded. Consequently their row means differ by $`o(h)`$. For a receiver-site centroid $`a_k`$, subtracting the full squared-distance means yields the exact identity
```math
 (p-p')\cdot(p+p'-2a_k)=o(h).
```
The two directions $`p+p'-2a_k`$ are uniformly transverse. Indeed the original absolute fit is $`o(1)`$, and their limiting directions are the chords at the two indicated unsigned angles; modulo $`\pi`$ these directions differ by half the difference of the signed angles. For either choice of signs the ranges can be narrow enough to ensure a fixed lower bound on transversality. The projections give $`|p-p'|=o(h)`$, impossible. This argument does not depend on the phase difference being separated from zero, half a lattice step, or a full step.

## 4. Radial flattening in the remaining one-coset case

For any two pins at one retained site $`i`$, choose a good offset $`k`$ for those pins in a fixed compact bulk angle range, with both partners present. For each branch $`+k,-k`$, take the hull interval of **all** squared lengths from both pins to that branch. Each interval has width $`O(h)`$. If disjoint, the branch comparison in Section 2 and the two transverse directions at fixed $`k`$ give $`|p-p'|=o(h)`$. If the intervals meet, their union has width $`O(h)`$ and the pooled comparison gives
```math
 (p-p')\cdot(p+p'-a_{i+k}-a_{i-k})=o(h).
```
In the model polygon the second vector is $`2(1-\cos\alpha)w_i`$ up to $`O(\rho)`$, with $`w_i`$ the unit radial and $`\alpha`$ the bulk angle. The $`O(\rho)`$ term only costs $`O(\rho h)=o(h)`$ in the dot product. Hence in either case the radial projection of the difference is $`o(h)`$, uniformly for every retained site and pair of pins.

In particular if all sites are radial lines, their maximal diameter violates this conclusion. Another constraint is that for any site of diameter at least a fixed positive fraction of $`h`$, the two branch hulls for its diameter pins must meet at all but $`o(q)`$ eligible offsets in each fixed bulk range. Thus squared centroid branch chords there differ by $`O(h)`$; this uses only within-site geometry and not the accuracy of the nominal chord value.

**Remaining gap.** In the single regular polygon case, aligned tangential groups can pass these first-moment tests. The decoder controls the total missing mass at each pin but not the offsets of the missing entries throughout a multi-pin calculation. The previously proved full grid obstruction needs small fit relative to the recovered spacing or the stronger nominal band condition. Nor is there a proof that an unrestricted near-floor set admits a decoder with subconstant error.
