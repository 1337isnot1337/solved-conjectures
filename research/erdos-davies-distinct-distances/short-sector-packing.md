# Microscopic angular packing inside short sectors

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This does not resolve the conjecture or the general near-floor case.

Normalize diameter to one and take angles and radii about the centroid. Consider a near-floor sequence of isosceles-free sets $`A`$, with $`n=|A|`$ tending to infinity and $`\delta=(\Delta-n+2)/n\to0`$. Fix any positive angular bin pitch constant $`a`$ (the bin width is asymptotic to $`a/n`$). Let $`I`$ be an angular arc of length $`\ell\le1`$, where $`n\ell\to\infty`$ and $`\delta=O(\ell)`$. Choose any radius $`R\in[1/3,2/3]`$, allowed to vary by sector. Then the points of $`A`$ in $`I`$ with $`\big||p|-R\big|\le h`$ occupy only $`o(n\ell)`$ bins, provided
```math
 n\left(h\ell+\frac{h^2}{\ell}\right)=O(1).
```
The conclusion is uniform over arcs, angular origins and radii, for fixed bounds in the two big-O assumptions and with $`n\ell\to\infty`$. The suppression scale is local: at $`\ell=n^{-1/3}`$, radial widths $`h=O(n^{-2/3})`$ suffice, not just $`O(1/n)`$. The hypothesis concerns local oscillation about $`R`$, not its distance from the radius of the limiting circle.

## 1. Local distinct-distance budget

Write $`D`$ for all positive distance labels. The complete row at any pin consists of $`n-1`$ different positive labels, so at most $`s=\Delta-n+1<n\delta`$ labels are absent. By the [near-floor circle limit](finite-near-floor-limits.md), some pin $`p`$ has $`|p|\ge1/3`$ for all large $`n`$. If $`C\ell<1/6`$, the disk of radius $`C\ell`$ centered at $`p`$ does not contain the centroid and its angular shadow has width $`O_C(\ell)`$ (use the two tangents from the centroid). The [arc-discrepancy bound](global-phase-from-local-gaps.md#3-convert-gap-control-to-discrepancy) gives at most $`O_C(n(\ell+\delta))`$ points of $`A`$ in that disk. For $`C\ell\ge1/6`$, the same bound holds using the trivial bound $`n`$. Thus for every fixed $`C`$,
```math
 |D\cap(0,C\ell]|\le |\{q\ne p:|p-q|\le C\ell\}|+s
 =O_C(n(\ell+\delta)).
```
The shell hypothesis implies $`h/\ell=O((n\ell)^{-1/2})=o(1)`$. Two points in the shell sector therefore have distance at most $`2h+R\ell=O(\ell)`$, by projecting them onto the circle. Every subset of that sector and shell uses at most $`O(n\ell)`$ positive labels under $`\delta=O(\ell)`$.

## 2. Resolved angular differences for local chords

Were the bin conclusion false, on a subsequence choose one point from each of at least $`\rho n\ell`$ occupied bins, with fixed $`\rho>0`$, to obtain a subset $`S`$ of size $`m\asymp n\ell`$; the upper bound comes from the arc length and the bin pitch. The subset has $`O(m)`$ distinct distances by step 1. Label each point by its bin in the finite cyclic group indexing the full circle, so the labels are injective. At any pin in $`S`$, the endpoints within angular separation $`c\ell`$ occupy at most $`2c\ell/(a/n)+O(1)`$ bins. Take a sufficiently small fixed $`c=c(a,\rho)>0`$. A positive fraction of all ordered segments of $`S`$ then have unsigned angular separation $`\beta\in[c\ell,\ell]`$. In this step the upper bound $`\ell\le1`$ keeps the chord map away from its stationary point.

For such a segment between radii $`r,r'`$, write $`u=2R\sin(\beta/2)`$. The exact identity
```math
 d^2-u^2=(r-r')^2+4(rr'-R^2)\sin^2(\beta/2)
```
gives $`|d^2-u^2|=O(h^2+h\ell^2)`$ since $`h=o(1)`$. The denominator $`d+u\ge u\gg_{c}\ell`$ gives
```math
 |d-u|=O_c(h\ell+h^2/\ell)=O_c(1/n).
```
Inverting $`u=2R\sin(\beta/2)`$ on this interval is uniform because $`R\ge1/3`$, $`\ell\le1`$. For each fixed exact label $`d`$, all these unsigned angular differences lie in one interval of width $`O(1/n)`$, so their signed versions lie in at most two such intervals. Rounding both endpoints to the bin lower endpoints changes a signed difference by at most one bin width in circular distance. Thus each exact distance $`d`$ uses $`O(1)`$ directed offsets among the retained segments. Across all $`O(m)`$ labels there are only $`O(m)`$ occupied (offset, label) cells. Cauchy–Schwarz forces their squared cell counts to sum to $`\Omega(m^3)`$, contradicting [dispersion for injective group labels](annular-packing.md#dispersion-with-group-labels-and-partial-translations) applied to $`S`$. This gives the uniform conclusion by contradiction.

## Consequences and gap

Suppose $`\delta=O(n^{-1/3})`$. Partition the angles into equal sectors of length $`\asymp n^{-1/3}`$. Choose a possibly different comparison radius in each sector. The union of the sectorwise slabs of half-width $`O(n^{-2/3})`$ occupies $`o(n)`$ microscopic bins of width asymptotic to $`a/n`$, for every fixed $`a>0`$. This follows by summing the uniform local bound over the sectors; counting a bin twice at a boundary only overestimates. In any such union containing a positive fraction of all points, all but $`o(n)`$ of the included points have another included point within angular distance $`a/n+o(1/n)`$, because the singleton bins account for at most $`o(n)`$ points. More generally, for any fixed integer $`L`$, all but $`o(n)`$ included points share a bin with at least $`L`$ included points, counting themselves. In particular the annular-clustering conclusion of [the global packing theorem](annular-packing.md) persists at the thicker width $`O(n^{-2/3})`$ in the near-floor regime, and can also apply to sectorwise radii.

Independently of finding a thinner slab, if $`\delta=O(n^{-2/3})`$ then the existing uniform radius error $`O(\delta)`$ about the centroid already puts every point inside one common slab with admissible width. The result then forces all but $`o(n)`$ points to have arbitrarily many angular companions in $`O(1/n)`$ bins. It does not bound the exact distances among those companions or exclude such clustering. The two error terms above trade off: shortening the sector decreases $`h\ell`$ but increases $`h^2/\ell`$ from radial differences. Balancing them gives $`\ell\asymp\sqrt h`$, which explains the strongest width $`O(n^{-2/3})`$ obtained from this estimate alone. The original palette lower bound and the open status are unchanged.
