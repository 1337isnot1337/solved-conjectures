# Square side ranks force many exact two-apex diagonals

**Erdős #217, issue #1188. Partial obstruction.** In a balanced square-cloud model with degree-one caps on the diagonals and negligible same-target side pins, at least $`(14-8\sqrt3)m^2-o(m^2)`$ diagonal bases have two side-distance apices. With diffuse transverse projections at the apex clouds these are exact four-corner incidences, not just coincidences of the limiting square.

## Set-up and the rank bound

Use the separated square model of [diagonal transport](square-diagonal-transport.md): clouds $`0,1,2,3`$ of size $`m+o(m)`$ occur in cyclic order, their normalized centers tend to a square, and $`n=4m`$. Internal, side and diagonal bands are disjoint. Allow $`o(m)`$ outliers and $`o(m^2)`$ deleted edges. Only a **one-sided** degree-one cap on each diagonal pair is needed here, not the two-sided transport hypothesis. It implies that all but $`o(m^2)`$ diagonal edges are low ($`j\le2m`$) and that all but $`o(m^2)`$ side edges are high.

Assume the total number of side pins whose base is within one cloud is $`o(m^2)`$. For example, this follows if each cloud has an atomless axial projection along each of its two incident side axes at a tight own normalization. For two points in a cloud to be equidistant from a neighboring apex, their chord is perpendicular to the exact line from their midpoint to the apex. Its longitudinal projection must be $`o(1)`$ at a bounded internal normalization. The limiting axial collision mass bounds the fraction of such chords, and each chord has at most two apices. This is the same product-measure argument as in [collinear axial atoms](collinear-axial-atoms.md), applied separately to each side direction.

Write $`q_m m`$ for the number of high retained side ranks. Their total original rank mass is $`4m^2+o(m^2)`$. The least possible sum of $`q_m m`$ high ranks uses the smallest such ranks, so
```math
2q_m+q_m^2/2\le4+o(1),\qquad q_m\le2\sqrt3-2+o(1).
```
For a rank with retained degrees $`d(v)`$, the number of pins is at least $`\sum_v(d(v)-1)`$, since $`\binom d2\ge d-1`$. Summing over the high side ranks and using the global deletion budget gives
```math
 I_{\rm side}\ge (8-4q_m)m^2-o(m^2)
 \ge (16-8\sqrt3)m^2-o(m^2).
```
A side pin with endpoints in different clouds has its base on one of the two diagonal pairs. There are $`2m^2+o(m^2)`$ diagonal bases, each with at most two apices. Since same-cloud side pins are negligible, at least $`(14-8\sqrt3)m^2-o(m^2)`$ distinct diagonal bases have two side apices.

## Removing same-cloud apex pairs

For such a diagonal base, two apices in the same cloud form a chord parallel to its perpendicular bisector. At the limiting square that direction is the apex cloud's **own** center diagonal. If the internal projection perpendicular to that direction is atomless at a tight normalization of the apex cloud, the product-law collision argument therefore gives only $`o(m^2)`$ such same-cloud chords. An apex pair determines at most one base by general position, as proved in [the midpoint budget](transverse-midpoint-budget.md). Under this additional diffuse-transverse assumption at every cloud, the lower bound thus counts four-corner incidences: each diagonal base's two apices lie in the other two clouds, with their connecting line exactly perpendicular to and through the midpoint of the base.

In this case define $`F`$ on the diagonal bases with two four-corner apices by sending a base to its apex pair, which lies on the opposite diagonal. The map is injective. For any fixed $`\epsilon>0`$, if $`q_m\le5/4-\epsilon`$, the sharper bound $`I_{\rm side}\ge(8-4q_m)m^2-o(m^2)`$ gives at least $`(1+4\epsilon)m^2-o(m^2)`$ bases in its domain, across the two types. If the domain counts on the two diagonal types are $`A,B`$, then at least $`A+B-m^2-o(m^2)`$ of the type-$`02`$ inputs have image in the type-$`13`$ domain, because the entire latter pair has only $`m^2+o(m^2)`$ elements. Consequently many two-step returns exist, and the return base is exactly parallel to the input (both are perpendicular to the intermediate pair). This is not a claim that the return equals the original base. Without additional rank or geometric control the allowed two-apex map is not a contradiction.

Removing the side diffuseness hypotheses or excluding the resulting dense four-corner incidences remains unresolved. The unrestricted [Erdős #217](https://www.erdosproblems.com/217) stays open.
