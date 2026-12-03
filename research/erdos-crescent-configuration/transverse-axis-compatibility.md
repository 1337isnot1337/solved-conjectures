# Transverse binary profiles impose finite-angle compatibility

**Erdős #217, issue #1188. Partial obstruction.** In the equal transverse binary case, each within-atom base has at most one medium apex outside a subquadratic exceptional set. Moreover, a within-atom pair supplied by the long apex-pair injection can have a medium apex only if the two corresponding *actual* center axes are close to perpendicular. This still applies when the limiting axes are perpendicular.

## At most one medium apex

Work under the hypotheses of the [transverse midpoint budget](transverse-midpoint-budget.md), with two atoms of equal mass in each cloud. Write $`L_0,L_1`$ for the two long matchings, and $`M`$ for the medium matching. All but $`o(m^2)`$ internal bases have two retained apices. Every inter-atom base, outside $`o(m^2)`$ exceptions, has both apices in the same atom of a single opposite cloud. Their connecting line tends to the common long axis $`e`$. The injection into within-atom pairs saturates its target class: it covers $`m^2+o(m^2)`$ within-atom pairs. In particular only $`o(m^2)`$ within-atom pairs have direction bounded away from $`e`$.

Almost every within-atom base therefore has bisector nearly perpendicular to $`e`$. It cannot support a long apex. It cannot have two apices in the same atom of any cloud, except on $`o(m^2)`$ bases: those apices would have a joining line nearly perpendicular to $`e`$, and there are $`o(m^2)`$ such within-atom pairs in the entire configuration. As in the midpoint note, an apex pair determines at most one base exactly.

Suppose the medium matching has positive limiting high mass, since otherwise the medium low-budget argument already applies. The medium high cross spectrum on each pair aligns its two transverse atoms in order. For an apex in the medium partner, a pin is high only on its aligned target packet except on $`o(m^2)`$ pins: the off-aligned high edges are $`o(m^2)`$ by [the high-edge support lemma](uncapped-high-cross-spectra.md), and an edge is in at most four pinned triples of its length (at most two at each endpoint). The total number of low-rank pins is $`o(m^2)`$. Thus two medium apices of a within-atom base would both need to lie in the same aligned atom of the same medium partner, which is the forbidden same-atom apex-pair case. It follows that almost every within-atom base has at most one medium apex and at least one short apex. If it has two short apices, they must lie in different atoms of its own cloud. In particular, with $`I_M`$ the number of medium pins, $`I_M\le m^2+o(m^2)`$.

## At the actual axes

Let $`i`$ be a cloud, $`k`$ its medium partner, and $`j`$ its long partner in one of the matchings. Write $`D_{ij}`$ and $`D_{ik}`$ for the center distances and $`e_{ij},e_{ik}`$ for the unit center axes. If a within-atom pair in cloud $`i`$ is supplied by an inter-atom base in cloud $`j`$, its joining line contains both the midpoint of the pair in $`i`$ and the midpoint of the inter-atom base in $`j`$. If this supplied pair is also the base of a medium pin, its perpendicular bisector goes from the midpoint in $`i`$ to an apex in $`k`$. With cloud radii at most $`R=o(\min(D_{ij},D_{ik}))`$, perpendicularity thus requires
```math
|e_{ij}\cdot e_{ik}|\le 8R\bigl(D_{ij}^{-1}+D_{ik}^{-1}\bigr).
```
Indeed both directed vectors differ from their respective center displacements by at most $`2R`$. The distance between the unit directions of a vector $`z`$ and $`z+w`$ is at most $`2|w|/|z|`$ when both are nonzero; use this estimate and the triangle inequality for the dot product. The displayed constant leaves slack. If tightness holds at $`r`$ and
```math
\frac{|e_{ij}\cdot e_{ik}|}{r(D_{ij}^{-1}+D_{ik}^{-1})}\longrightarrow\infty,
```
take $`R/r\to\infty`$ slowly enough that this necessity fails, and discard $`o(m)`$ tail points. Then all but $`o(m^2)`$ of the supplied pairs of this type cannot have a medium apex.

In particular, suppose this divergence holds at every cloud for the long partner in $`L_1`$. The supplied pairs that can have medium apices must then come from $`L_0`$, up to $`o(m^2)`$. The number of those pairs is at most $`I_{L_0}/2+o(m^2)`$, where $`I_{L_0}`$ counts pins on that matching: each supplied pair consumed two $`L_0`$ apices of one inter-atom base, and these are counted in $`I_{L_0}`$. Combining the two restrictions yields
```math
I_M\le \tfrac12 I_{L_0}+o(m^2).
```
If both long partners at every cloud satisfy the divergence condition, then $`I_M=o(m^2)`$. The high rank baseline forces $`o(m^2)`$ high medium edge mass and the low budget is exhausted by medium, even though the limiting axes may be perpendicular. Under the additional separated-long-axis condition $`r=o(D\sin\theta)`$ at a cloud, the previous [strip obstruction](long-spectrum-collapse.md) rules out this binary profile.

For example, with centers at the corners of a rectangle of sides $`D`$ and $`H`$, where $`H=o(D)`$, the slanted long matching meets the divergence condition when $`r=o(H^2/D)`$. The horizontal long matching is exactly compatible, so only the half-budget inequality follows in the rectangular case. This distinction prevents using the oblique-axis argument to claim a contradiction for the rectangle. Unequal binary weights and the unrestricted [Erdős #217](https://www.erdosproblems.com/217) remain open.
