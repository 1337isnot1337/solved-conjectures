# Quantitative rank leakage from atomic diagonal profiles

**Erdős #217, issue #1188. Partial.** The positive side-rank floor of the [diffuse-spectrum exclusion](square-diffuse-spectrum-exclusion.md) assumed a one-sided cap on both diagonals. Here no such caps are assumed. In a separated balanced square with a common tight scale, the low-rank mass available to side spectra is bounded explicitly by diagonal projection collisions. A nonzero diffuse side law must consume some of that budget.

## Diagonal collision bound and the rank budget

Let the four cloud sizes be $`m+o(m)`$, with $`o(m)`$ other points, and keep the internal, side and diagonal bands disjoint at the coarse square scale. At a tight normalization let $`c_i`$ be the smaller of the two limiting axial collision probabilities on diagonal pair $`i`$, where the collision probability of a projected law $`\sigma`$ is $`\sum_x\sigma(\{x\})^2`$. Set $`c=c_1+c_2`$.

On each diagonal pair choose the cloud attaining that smaller collision probability as target. A same-color pair of neighbors in that target has nearly equal axial projection on bounded normalized coordinates: its chord is perpendicular to the line from its midpoint to its apex in the opposite cloud. The number of eligible unordered bases is at most $`(c_i/2+o(1))m^2`$, by tightness, product weak convergence, and shrinking the closed projection strip. Each base has at most two apices. Thus removing at most $`(c_i+o(1))m^2`$ edges leaves at most one neighbor per exact color at every apex on the other side. Use the removed edges only as an accounting device; they are **not** removed from the original ranks.

After these two one-sided reductions the retained diagonal mass at each color is at most $`2m+o(m)`$. Before the reductions an original rank $`j`$ that occurs on a retained coarse diagonal edge has no internal or side edges, though it can have edges incident to the $`o(m)`$ other points. At each color those edges number $`o(m)`$, uniformly, by the degree-three cap. Their total mass is $`o(m^2)`$. Consequently for some integer $`B_m=2m+o(m)`$, each original diagonal color of rank $`j>B_m`$ costs at least $`j-B_m`$ in the combined accounting of reductions and outside edges. This also covers a color whose entire diagonal contribution was deleted, by applying the bound of zero on its retained degree.

For $`q_m`$ such high diagonal colors, distinct original ranks imply
```math
 \frac{q_m(q_m+1)}2\le \sum(j-B_m)\le (c+o(1))m^2.
```
Their original edge mass is at most $`B_m q_m+(c+o(1))m^2`$. Thus, with $`L=\min(2,\,2\sqrt{2c}+c)`$, the mass of original side edges at ranks $`j\le B_m`$ is at most $`(L+o(1))m^2`$. Indeed the full prefix has $`2m^2+o(m^2)`$ edges, the full diagonal band has $`2m^2+o(m^2)`$, and the low-prefix non-diagonal mass is at most the high diagonal mass plus $`o(m^2)`$.

## Spending the budget at diffuse offsets

For each first-order side-length group $`H`$, let $`S_H`$ be its countable set of atom-to-atom offsets, with $`b_e,\sigma_e,\tau_e`$ defined as in [side-band extremes](square-side-extreme-atoms.md). These laws need not be compact when the original side band does not have a positive rank floor. Let $`\sigma_e^c,\tau_e^c`$ be their diffuse subprobability parts. Define $`K_H(d)`$ as three times the sum over the group of the total mass of the largest common submeasure of $`\sigma_e^c`$ and the translate of $`\tau_e^c`$ by $`b_e-d`$. This is upper semicontinuous: for shifts tending to a fixed shift, a maximizing sequence of common submeasures is tight by domination; any limit is dominated by both limiting measures. Here the translation aligns source and target under $`b_e+y-x=d`$.

Let $`\lambda_H`$ be the combined product offset law from edges with at least one diffuse endpoint, defined by the three product terms in [diffuse-spectrum exclusion](square-diffuse-spectrum-exclusion.md). Then
```math
 \sum_H \lambda_H\{d:K_H(d)<2\}\ \le\ \min(2,\,2\sqrt{2c}+c).
```
To see this, split each side-pair empirical offset measure, divided by $`m^2`$, at original rank $`B_m`$. Use a joint subsequence so its two parts converge; tightness holds by the full pair product law, even without compactness. If a point $`d`$ outside $`S_H`$ lies in the support of a high-part limit, there is a sequence of colors of original ranks $`>B_m`$ tending to this offset. At those colors other first-order groups contribute $`o(m)`$ edges by tightness and the degree cap; outside-cloud vertices do the same. Any limits of the projected color measures from this group have total mass at least two after division by $`m`$, are supported on their respective offset lines, and have marginals dominated by three times the diffuse projections (as no atom can be paired to an atom at $`d`$). Thus $`K_H(d)\ge2`$. Consequently the high-part limit assigns no mass to $`\{K_H<2\}\setminus S_H`$. On this set the full offset law equals its diffuse product part, and that part gives zero mass to $`S_H`$. The claimed inequality follows by summing the low-part mass bounds across the groups.

If $`c=0`$, this recovers the fully capped diffuse-spectrum conclusion. In fact it does not need four diffuse diagonal projections: one diffuse endpoint **on each diagonal pair** already gives $`c=0`$, so the two perpendicular purely atomic side projections force a contradiction at either such cloud. For nonzero $`c`$, the bound is only necessary, not sufficient. In particular, with purely atomic side profiles the left side is zero; this estimate does not rule out entirely atomic square profiles or resolve the full problem.
