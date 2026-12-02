# Selecting a nontrivial short scale excludes the separated balanced matching template

**Erdős #217, issue #1188. Partial obstruction.** A separated balanced four-cloud matching sequence cannot exist when its two long matchings have a common limiting direction and its medium axes are nonparallel to that direction. In particular there is no remaining loophole from mass spread over many short scales. This does not establish that an arbitrary crescent has such a partition.

## Hypotheses

Each cloud has $`m+o(m)`$ points, $`n=4m`$; $`o(m)`$ outliers and $`o(m^2)`$ edges may be deleted. Every retained short length is internal, while each other length belongs to one of the three cross matchings of the four clouds. Assume the retained clouds have containment radii at most $`R_0=o(D_{\min})`$, where $`D_{\min}`$ is the smallest cross center separation. The long limiting axes are common up to sign and the medium limiting axes are nonparallel to them. Passing to subsequences makes the axes and the high masses converge.

Use the [saturation estimate](diagonal-band-saturation.md): summed over high ranks $`j>2m`$, the number of degree-zero or degree-three vertex incidences is $`o(m^2)`$. Thus for any collection of at least $`c m`$ high ranks belonging to a given matching, all but $`o(m)`$ vertices in each incident cloud have at least $`cm/2`$ distinct neighbors of those ranks in its matched partner. Indeed missing ranks at such a vertex cost zero incidences, and neighbors in distinct ranks are distinct. For high short ranks the same argument gives neighbors in the vertex's own cloud.

## If medium has positive high mass: two annuli about partner centers

At least one long matching has positive high mass as well, since all low ranks together carry only $`2m^2+O(m)`$ edges while the long matchings carry $`4m^2+o(m^2)`$. For each of the four pairs in these two active matchings, the retained high edges between the matched clouds number at least $`h m^2`$ for a single fixed $`h>0`$ eventually. Positivity transfers to the opposite pair of the same matching by the high-rank degree bounds, as in [uncapped high cross spectra](uncapped-high-cross-spectra.md).

Fix $`0<\varepsilon<h/100`$. In each cloud let $`R_i`$ be the smallest radius of a closed ball containing at least a $`1-\varepsilon`$ fraction of its vertices. Recenter each cloud at such a ball center and put $`r=\max_i R_i`$. Each new center is within $`O(R_0)`$ of the old one, and $`r\le R_0`$. The limiting axes do not change; all points in the cloud still lie within $`O(R_0)`$ of its center.

For any active pair $`A,B`$ with new center distance $`D`$, cross edges joining the two radius-$`r`$ balls have lengths in $`[D-2r,D+2r]`$. At least $`(h-2\varepsilon-o(1))m^2`$ of these edges have high ranks. As one rank has at most $`4m`$ edges, this interval contains at least $`hm/8`$ high ranks of the pair's matching. By saturation, all but $`o(m)`$ vertices in $`A`$ see at least $`hm/16`$ distinct vertices of $`B`$ at these ranks. Since at most $`(\varepsilon+o(1))m`$ vertices of $`B`$ are outside its radius-$`r`$ ball, each such vertex $`a`$ of $`A`$ has a neighbor inside that ball at one of these lengths. In particular
```math
\bigl||a-b_0|-|a_0-b_0|\bigr|\le 3r,
```
where $`a_0,b_0`$ are the new centers. Repeat with the other active matching through $`A`$. Both inequalities hold for all but $`o(m)`$ vertices.

Put $`z=a-a_0`$ and let $`e_1,e_2`$ be the unit axes from $`A`$ to the two partner centers. The first-order distance remainder is $`O(|z|^2/D_{\min})`$, uniformly since $`|z|=O(R_0)=o(D_{\min})`$. Hence $`|e_k\cdot z|\le 3r+O(|z|^2/D_{\min})`$ for $`k=1,2`$. These axes stay uniformly nonparallel, so
```math
|z|\le O(r)+O(|z|^2/D_{\min}).
```
The quadratic term is $`o(|z|)`$ uniformly and can be absorbed. Thus all but $`o(m)`$ vertices lie within a fixed constant times $`r`$ of their new centers. This proves simultaneous tightness at scale $`r`$ without a hypothesis on higher quantiles.

The limit cannot consist entirely of points. Along a subsequence one fixed cloud realizes $`R_i=r`$. If that cloud's normalized limit were a point, a radius-$`r/2`$ ball centered at the corresponding moving point would eventually contain more than a $`1-\varepsilon`$ fraction, contradicting the defining minimum. The [extreme-offset theorem](extreme-offset-collapse.md) rules out this tight nontrivial profile.

## If medium has zero high mass: short ranks give a finite net

The medium edges fill the low budget, so the short edges, of total mass $`2m^2+o(m^2)`$, are high except for $`o(m^2)`$ edges. There are consequently $`\Omega(m)`$ retained high short ranks. Order their exact lengths by numerical value and choose a median $`s`$. The ranks of length at most $`s`$ give, by high-rank saturation, at least $`c m`$ neighbors within radius $`s`$ of every good vertex in each cloud, for a common $`c>0`$, with $`o(m)`$ bad vertices per cloud. The upper half of the ranks likewise have $`\Omega(m^2)`$ retained short edges of length at least $`s`$: their original multiplicities exceed $`2m`$, and the total deletion budget is $`o(m^2)`$.

In each cloud take a maximal $`2s`$-separated set of good vertices (use distances strictly greater than $`2s`$). The radius-$`s`$ balls around its centers are disjoint, and each contains $`cm`$ cloud points, so the set has bounded cardinality. Radius-$`2s`$ balls around these centers cover the good vertices. Put $`r`$ equal to the maximum of $`s`$ and the four diameters of the resulting finite center sets. Recenter each cloud at a net center. All but $`o(m)`$ points then lie within $`3r`$ of that center. We have $`r=O(R_0)=o(D_{\min})`$, and the axes are unchanged in the limit.

If $`r/s`$ stays bounded along a subsequence, the $`\Omega(m^2)`$ short edges of length at least $`s`$ imply nontrivial dispersion at scale $`r`$ in at least one cloud. If $`r/s\to\infty`$, a pair of net centers achieving diameter $`r`$ have disjoint radius-$`s`$ balls each of mass at least $`c m`$. The cross distances between their balls are $`r+O(s)`$, so again a cloud limit is nontrivial. Both cases contradict [extreme-offset collapse](extreme-offset-collapse.md).

The obstruction depends on balancing, the exact matching-palette property up to subquadratic error, and the separated cloud geometry. None is known for arbitrary crescents. The unrestricted [Erdős #217](https://www.erdosproblems.com/217) remains open.
