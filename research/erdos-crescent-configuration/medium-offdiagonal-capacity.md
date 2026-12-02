# The medium rank budget rules out transverse binary profiles

**Erdős #217, issue #1188. Partial obstruction.** In the balanced four-cloud matching model, suppose the long directions have a common limit and the medium directions are nonparallel to it. Then the four transverse profiles cannot all have two atoms with weights strictly between $`2/5`$ and $`3/5`$. This applies even to exactly perpendicular medium directions and does not require separated long angles, a medium degree cap, or any symmetry between the two medium pairs' centered distances.

## Off-diagonal medium edges are low

Use the hypotheses of [common long-axis collapse](common-long-axis-collapse.md), including a common tight short scale $`r`$ negligible compared with all cross center distances. Write $`m=n/4`$. The four clouds have size $`m+o(m)`$; the two medium pairs form one matching and all medium lengths are confined to that matching, up to $`o(m^2)`$ edge deletions. The [saturation identity](diagonal-band-saturation.md) bounds the total retained low-rank pinned triples by $`o(m^2)`$. The low ranks are the original multiplicities $`j\le 2m`$.

Each transverse binary support projects to two distinct atoms along its medium partner axis. In each medium pair separately, orient its projection coordinate along the ordered center displacement. Order both endpoints' two packets increasingly in that coordinate. Edges joining opposite packet indices are called **off-diagonal**. If the high medium mass has a positive subsequential limit, the [high-edge support lemma](uncapped-high-cross-spectra.md) says both opposite medium pairs have positive high mass. In each of them the high edges have a single centered first-order difference, from aligned atom indices. Thus only $`o(m^2)`$ off-diagonal edges have high rank. If the high medium mass tends to zero, the same conclusion is automatic. We may pass to a subsequence on which the high fractions converge.

Take $`0\le\varepsilon<1/10`$ so all packet weights are in $`1/2\pm\varepsilon`$. The off-diagonal fraction in a medium pair is $`p(1-q)+(1-p)q\ge 1/2-2\varepsilon^2`$, where $`p,q`$ are its smaller-index packet masses. Thus the two medium pairs jointly have at least $`(1-4\varepsilon^2)m^2-o(m^2)`$ low off-diagonal edges.

## Pure and mixed low ranks

Within a single medium pair, the two off-diagonal first-order differences are the strict maximum and the strict minimum of the four differences. They are distinct from each other and from both aligned differences, even if the two packet gaps differ. Indeed if $`a_0<a_1`$ and $`b_0<b_1`$, then $`b_0-a_1`$ and $`b_1-a_0`$ are strict extremes. By localizing all but $`o(m)`$ points to packets with small normalized radii, and using the first-order distance expansion, we can therefore assume:
* An exact length sees at most one of the two off-diagonal packet products in a medium pair.
* If it sees an off-diagonal product, it sees no aligned product in that same pair.

No such disjointness is assumed across the *different* medium pairs.

At one low rank, a packet product with sides of sizes $`a,b`$ can contribute at most $`\min(a,b)`$ edges plus its number of pinned triples, by $`d\le 1+\binom d2`$ at each vertex of the smaller side. For an off-diagonal packet product, this gives a bound of $`(1/2+\varepsilon)m+o(m)`$ plus pins. For the two aligned products in one pair combined, the same argument gives at most $`m+o(m)`$ plus pins, since the products are vertex-disjoint and the sum of their smaller-side sizes is at most the size of one cloud.

Consequently:
* A low length seeing only off-diagonal edges in its medium matching, including the case of just one pair present, has at most $`(1+2\varepsilon)m+o(m)`$ edges plus pins.
* If a low length sees both off-diagonal and aligned edges, it must see them in opposite medium pairs. It has at most $`(3/2+\varepsilon)m+o(m)`$ total edges plus pins, of which at most $`(1/2+\varepsilon)m+o(m)`$ are off-diagonal, again plus pins.

Use the original rank $`j`$, adding back its removed edges $`L_j`$ to compare with the total-edge bounds. For any fixed $`\eta>0`$, the ranks with $`L_j+I_j>\eta m`$, where $`I_j`$ counts retained pins, are $`o(m)`$ among low ranks, and have only $`o(m^2)`$ total mass. On all other ranks the normalized bounds above have error at most $`\eta+o(1)`$. Thus below rank $`(1+2\varepsilon)m`$ the off-diagonal contribution is at most $`j`$; between that rank and $`(3/2+\varepsilon)m`$ it is at most $`(1/2+\varepsilon)m`$ except for the vanishing errors; and above $`(3/2+\varepsilon)m`$ it vanishes except for the errors. Formally widen each endpoint by $`O(\eta)m`$, discard the exceptional ranks, and send $`\eta`$ to zero. The normalized upper bound is
```math
\tfrac12(1+2\varepsilon)^2
 +\bigl((3/2+\varepsilon)-(1+2\varepsilon)\bigr)(1/2+\varepsilon)
=\tfrac34+2\varepsilon+\varepsilon^2.
```
But $`1-4\varepsilon^2>\tfrac34+2\varepsilon+\varepsilon^2`$ exactly when $`0\le\varepsilon<1/10`$. This contradicts the off-diagonal mass lower bound.

The result treats the previously compatible thin rectangle at equal binary weights, and is independent of the apex-return cycle. It does not exclude heavier binary weights, larger nonuniform transverse supports, or configurations outside the four-cloud template. The unrestricted [Erdős #217](https://www.erdosproblems.com/217) remains open.
