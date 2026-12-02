# Transverse midpoint gaps consume an opposite-side apex-pair budget

**Erdős #217, issue #1188. Partial obstruction.** After [common long-axis collapse](common-long-axis-collapse.md), a transverse profile with many pairs lacking their midpoint cannot occur. This rules out uniformly weighted finite transverse supports of size at least three. The equal binary profile forces almost every within-packet chord to be longitudinal.

## Midpoint-gap bound

Use the balanced four-cloud matching template and its common tight short scale $`r`$. The limiting long direction is $`e`$, all cross center distances are much larger than $`r`$, and both medium limiting directions are nonparallel to $`e`$. By long-axis collapse the four limiting cloud measures lie on lines perpendicular to $`e`$. In the positive-high-medium case, their transverse supports are finite by the high cross spectrum lemma; the following argument applies whenever these supports are finite.

For cloud $`i`$, identify its transverse support with $`K_i\subset\mathbb R`$; write $`w_i(x)>0`$ for the mass at $`x\in K_i`$. Define, in units of $`m^2`$ edges per cloud,
```math
U_i=\sum_{\substack{x\lt y,\ x,y\in K_i\\(x+y)/2\notin K_i}}w_i(x)w_i(y),
\qquad
V_i=\tfrac12\sum_{x\in K_i}w_i(x)^2.
```
The two coarse sides $`L,R`$ necessarily satisfy
```math
\sum_{i\in L}U_i \le \sum_{i\in R}V_i,
\qquad
\sum_{i\in R}U_i \le \sum_{i\in L}V_i .
```

To prove this, an unordered base has at most two apices, since a third point on its perpendicular bisector would violate general position. The [saturation identity](diagonal-band-saturation.md) says the number of retained pinned triples is $`4m^2+o(m^2)`$, and every retained base is internal. There are $`2m^2+o(m^2)`$ internal bases, so all but $`o(m^2)`$ have exactly two retained apices.

Localize around the finitely many supported points, with shrinking normalized packet radii and only $`o(m)`$ omitted points. This costs $`o(m^2)`$ more pinned triples: each omitted apex is incident to at most three triples per rank, and each omitted base endpoint belongs to at most $`2n`$ triples overall. Take two endpoints in distinct atoms of a cloud whose midpoint is absent. No short apex is possible in a retained packet, because normalized distances from any supported apex are unequal. Nor is a medium apex possible: the base direction tends to $`e^\perp`$, so its bisector is nearly parallel to $`e`$, while the medium axis stays nonparallel to $`e`$ and the cloud radii are negligible compared with that separation. Thus, except on $`o(m^2)`$ bases, both apices are on the opposite coarse side.

Those apices must be in the same opposite cloud. A line joining the two opposite clouds tends to that side's medium direction, not to $`e`$. They must even lie in the same transverse atom of that cloud: apices in distinct atoms would determine a line tending to $`e^\perp`$, not to $`e`$. A pair of apices determines the entire bisector line, and at most one base in general position has that bisector. Indeed two disjoint bases with the same bisector are reflected pairs about one line. If the base segments lie on different parallel lines, the pairs lie on a common circle (choose its center on the bisector to make the two radii equal). If the base segments lie on the same line, there are at least three collinear points. If the bases share an endpoint, reflection makes the two bases identical. Therefore the apex pairs used by the midpoint-gap bases inject into the opposite side's within-atom pairs. This proves both inequalities.

## Consequences

* In an equally weighted $`k_i`$-point cloud, every adjacent pair has no midpoint, giving $`U_i\ge(k_i-1)/k_i^2`$, whereas $`V_i=1/(2k_i)`$. If all four uniform supports have $`k_i\ge2`$ and at least one has $`k_i\ge3`$, then $`\sum U_i>\sum V_i`$, a contradiction. The supports need not be arithmetic progressions or have the same cardinality.
* For four balanced binary clouds, each $`U_i=V_i=1/4`$. Both injections saturate their target classes up to $`o(m^2)`$. Almost every within-atom pair must therefore be the apex pair of an opposite-side inter-atom base. Its joining line tends to $`e`$. In particular, almost every internal base is either inter-atom and transverse, or within-atom and longitudinal. Within-atom bases can no longer support long apices, because their bisectors tend to $`e^\perp`$.
* If in that binary case both medium axes are also nonparallel to $`e^\perp`$, neither of these two kinds of base can support a medium apex, up to $`o(m^2)`$ exceptions. Every omitted or exceptional base contributes at most two triples. Any medium rank $`j>2m+\eta m`$ then contributes at least $`2j-4m-2L_j`$ triples by the saturation identity, where $`L_j`$ is its deleted edge count. Since $`\sum L_j=o(m^2)`$, there are $`o(m)`$ such medium ranks for each fixed $`\eta>0`$, and the total high medium mass is $`o(m^2)`$ by sending $`\eta`$ to zero. The medium band fills the low budget. When $`r=o(D\sin\theta)`$ for the two long axes at one cloud, [the separated-axis estimate](long-spectrum-collapse.md) then rules out the nontrivial binary profile altogether.

The limiting axes in the main fine-cloud model can be exactly perpendicular, and nonuniform transverse weights can satisfy the two injection bounds. This is a necessary condition, not a proof of [Erdős #217](https://www.erdosproblems.com/217).
