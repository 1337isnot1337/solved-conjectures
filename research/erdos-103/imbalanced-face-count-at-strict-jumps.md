# Strict jumps need many different faces to carry the hull imbalance

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. Uses the [linear imbalanced hull budget](no-squared-face-charge.md) at finite multiplicity, and adds strictness of the next diameter jump to forbid concentration of that budget in a few faces.

**Theorem.** Let $`X`$ be an exact optimizer of sufficiently large diameter $`D=D(n)`$, with $`h(n)<\infty`$ and $`D(n+1)>D(n)`$. Add its nonunit hull sides to the unit-contact graph. Let $`k`$ be the number of bounded faces on which at least one orientation class (angles modulo $`\pi/3`$, with actual lengths) has nonzero oriented vector sum. If $`M`$ is the maximum hull side length, then
```math
                    k\gg D^{1/4},\qquad k\gg \sqrt{D/M}.
```
In particular an all-unit hull requires $`\Omega(\sqrt D)`$ such faces; the same stronger bound holds on any sequence with total side-length excess $`P(K)-m=o(D)`$, where $`m`$ counts the hull vertices. The strict-jump condition is essential to the argument, not an assumption on the full conjecture.

## Saturation makes every contact face narrow in some direction

At finite multiplicity the contact graph augmented by the hull sides is connected and all its bounded faces are simple strictly convex polygons, by the preceding [convexity proof](no-squared-face-charge.md). No packing site lies in the open interior of any such face. If a face contained an inscribed disk of radius at least one, its center would have distance at least one from all sites of $`X`$, including all boundary sites. The center is still in $`K=\mathop{\mathrm{conv}}X`$. Adding it would give $`n+1`$ sites of diameter at most $`D`$, against the strict jump. Thus the inradius is less than one, and the minimum width of each face is less than three by the [width-to-inradius bound](convex-exceptional-faces-absorbed.md).

Choose for each imbalanced face an axis $`e`$ perpendicular to a direction of width less than three. The sum of absolute projections of all its edge vectors perpendicular to $`e`$ is less than six, by monotone boundary arcs of a convex polygon. For a threshold $`0<t<1/4`$, an edge whose unoriented direction is at angular distance more than $`t`$ from $`e`$ contributes at least $`\sin t`$, since every edge length (including auxiliary lengths) is at least one. Such edges number $`O(1/t)`$. All other orientation classes from that face are within $`t`$ of the class of $`e`$ modulo $`\pi/3`$. For all $`k`$ faces, the possible orientations of imbalanced hull edges are therefore in a union of $`O(k)`$ angular arcs of total length $`O(kt)`$, or belong to $`O(k/t)`$ exceptional orientation classes. Here we lift each class arc back to the circle of directed angles, using at most six copies.

## A localized hull arclength estimate

If $`W`$ is a union of $`J\ge1`$ arcs of total length at most $`\eta`$ in the circle of hull-normal angles, then the length of hull sides with normals in $`W`$ is
```math
                          O(D\eta+D^{2/3}J^{2/3}).
```
This estimate also applies after quarter rotation to tangent angles. To prove it, use the support-function origin and support $`h`$ for $`K`$. The [near-disk area estimates](quarter-power-induced-diameter-matching.md) give $`\|h\|_\infty=O(D)`$ and $`\|h'\|_2=O(\sqrt D)`$. The positive measure $`h+h''`$ is exactly the hull side-length measure at the edge normals; between edge normals $`h''=-h`$, and the jump of $`h'`$ is the side length. For $`\rho>0`$, take the cutoff $`\phi(\theta)=\max(0,1-\mathop{\mathrm{dist}}(\theta,W)/\rho)`$, using the closure of the arcs. It dominates the indicator, is bounded by one, has support of measure at most $`\eta+2J\rho`$, and $`\|\phi'\|_2=O(\sqrt{J/\rho})`$, since it changes only within $`\rho`$ of endpoints. Integration by parts with the measure $`h+h''`$ (or a smooth approximation of $`\phi`$) yields
```math
 \int \phi\,d(h+h'')=\int \phi h-\int\phi'h'
                 \ \ll D(\eta+J\rho)+\sqrt{DJ/\rho}.
```
Choose $`\rho=(DJ)^{-1/3}`$ to get the claim.

Each exceptional class in the narrow-face analysis can account for at most six true hull sides, by strict hull convexity. If $`r=O(k/t)`$ sides are exceptional, their combined length is at most $`Mr`$, and also at most $`O(D^{2/3}r^{2/3})`$ by Hölder and the [cubic hull edge inequality](cubic-edge-budget.md). Thus, with $`P_{\rm bad}`$ the imbalanced hull length,
```math
 P_{\rm bad}\ll Dkt+D^{2/3}k^{2/3}
            +\min\{Mk/t,\ D^{2/3}(k/t)^{2/3}\}.
```
The previous weighted count gives $`P_{\rm bad}\ge cD`$ for an absolute $`c>0`$. It also ensures $`k\ge1`$. Set $`t=\epsilon/k`$ with a sufficiently small fixed $`\epsilon>0`$ so that the first term is at most $`cD/2`$. The other two terms give
```math
 D\ll D^{2/3}k^{2/3}+\min\{Mk^2,\ D^{2/3}k^{4/3}\}.
```
If the first term on the right dominates, $`k\gg\sqrt D`$, which suffices for both claims because $`M\ge1`$. Otherwise the two alternate upper bounds on the last term imply $`k\gg D^{1/4}`$ and $`k\gg\sqrt{D/M}`$, respectively.

For a hull with $`P(K)-m=o(D)`$, the exceptional sides' total length is at most $`r+P(K)-m`$, so $`Mk/t`$ can instead be replaced by $`O(k/t)+o(D)`$. This gives $`k\gg\sqrt D`$ in that regime as well.

This rules out explanations in which one or a slowly growing number of large thin faces accounts for every imbalanced hull direction. Many narrow imbalanced faces are still consistent with the available bounds, so this is not a proof of the general multiplicity conjecture.
