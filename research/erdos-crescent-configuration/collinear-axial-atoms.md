# Collinear progression clouds require axial atoms in at least three clouds

**Erdős #217, issue #1188. Partial obstruction.** In the balanced collinear progression template, every tight axial profile of an endpoint cloud has an atom of mass greater than $`0.04`$. The two middle profiles cannot both be atomless, even with arbitrary endpoint shapes. This uses only the coarse distance bands and does not assume matching palettes.

## From repeated neighbors to close axial pairs

Use the geometry and size bounds of [collinear triple sharing](collinear-triple-sharing.md): four clouds each of size in $`[0.998m,1.002m]`$, $`n=4m`$, separated by center gaps of order $`D`$, with clouds of radii $`o(D)`$, and limiting center locations $`0,1,2,3`$ on the common axis $`e`$. There may be $`o(m)`$ outliers. For each cloud choose any own normalization scale at which its two-dimensional empirical positions about a center are tight, and pass to weak limits. The scales need not agree across clouds. Project each limit along the common axis.

If a vertex in a different cloud sees two distinct target vertices $`q,q'`$ at the same distance, then $`q-q'`$ is perpendicular to the segment from their midpoint to the vertex. This segment's line tends uniformly to the common axis across the retained clouds. After truncating the target at any fixed bounded radius in its own normalization, the axial difference of the normalized targets is therefore $`o(1)`$. By tightness, the limiting upper density of ordered pairs of possible same-cloud bases for these external apices is at most the axial collision mass $`\sum_x\mu(\{x\})^2`$, where $`\mu`$ is that cloud's limiting axial law. Indeed for every fixed $`M`$ the pair counts inside the radius-$`M`$ cutoff are bounded by the product law's mass in a shrinking neighborhood of equality; send $`M`$ to infinity. An unordered base supports at most two apices. Thus the total number of pinned triples with base in that target and apex in any other cloud is at most its axial collision mass times the square of the cloud size, plus $`o(m^2)`$.

## Endpoint clouds have large atoms

The diameter-scale band $`03`$ is exclusive to the endpoint pair. The pair contains at least $`0.998^2m^2-o(m^2)`$ edges. At most $`0.72m^2+O(m)`$ edges in the entire crescent have ranks at most $`1.2m`$. Thus at least $`(0.998^2-0.72)m^2-o(m^2)`$ of the endpoint edges occur at larger ranks.

For each such rank, at either endpoint cloud as apex, its pinned count is at least $`j-L_j-1.002m`$, by $`d\le1+\binom d2`$. Here $`j`$ is the original rank and $`L_j`$ is its total deletion count. Since $`1.002/1.2=0.835`$, summing gives at least
```math
0.165(0.998^2-0.72)m^2-o(m^2)
```
pins into the opposite endpoint cloud. The axial collision estimate above, and the upper cloud size $`1.002m`$, force each endpoint collision mass above $`0.04`$. The largest atom of any probability law is at least its collision mass.

## At least one middle cloud has an axial atom

If both middle collision masses were at most $`10^{-10}`$, the preceding bound would give at most $`2\cdot1.002^2\cdot10^{-10}m^2+o(m^2)`$ pinned triples with a middle target base and an external apex. For every external vertex, length and middle target cloud, keep at most one edge. A star of degree $`d\ge1`$ costs $`d-1\le\binom d2`$ deletions, so performing all these cuts by their union costs at most the stated triple bound. It does not affect the allowed categories. Together with outlier edges the loss before dropping heavily affected ranks is at most $`2\cdot10^{-9}m^2`$ eventually. Discard ranks losing more than $`m/10000`$ edges; fewer than $`2\cdot 10^{-5}m`$ ranks are dropped, and including those ranks' full edges the loss is less than $`m^2/1000`$.

In the retained unit band $`01,12,23`$, double band $`02,13`$, and triple-distance band $`03`$, impose degree at most one into clouds $`1,2`$ for each source vertex and each distance. The internal-only band is unchanged; the cap is only for an external target. The [rank and apex relaxation](four-cloud-path-certificate.md) with bin width $`1/12`$ is infeasible with these caps. The new [verifier](verify-collinear-axial-atoms.py) constructs that relaxation and checks the 172 supplied nonnegative row weights. The exact positive margin is $`27527784551491/30000000`$. This also proves the stated stronger conclusion that at least one middle cloud has an axial atom of mass greater than $`10^{-10}`$.

This does not rule out atomic profiles, synchronize their axial atoms between all four clouds, or establish the four-cloud model for general crescents. The unrestricted [Erdős #217](https://www.erdosproblems.com/217) remains open.
