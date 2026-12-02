# Circle limits have a one-apex base budget

**Erdős #217, issue #1188. Partial obstruction.** For a planar general-position sequence with an atomless circle-supported weak limit, only $`o(n^2)`$ bases have two isosceles apices after discarding an $`o(n)`$ outlier set. This improves the general two-apex budget to one in the circle limit. It couples the distribution of distance ranks to the available bases at the doubled angular displacement. The result applies regardless of absolute continuity.

## An injectivity fact and its annular consequence

An unordered pair of distinct apices can serve as the two apices of at most one unordered base. Indeed the line through the apices must be the perpendicular bisector of that base. Two bases with the same bisector are two reflection pairs across a line. If the base pairs are distinct they are disjoint, because the reflection partner is unique. If their midpoints coincide, their four endpoints are collinear. Otherwise there is a point on the bisector equidistant from all four endpoints: writing the center as a coordinate along the bisector, equality of squared distances to one point of each base is a linear equation with nonzero coefficient because the midpoint coordinates differ. The four are concyclic. Both alternatives violate general position.

Normalize the circle to radius one and remove $`o(n)`$ outliers, leaving all points at radial discrepancy at most $`\epsilon_n\to0`$. Consider a base $`a,b`$ of actual separation at least $`\eta`$, and an apex $`z`$. With unit normal $`v=(b-a)/|b-a|`$, the equidistance identity is
```math
               v\cdot z=\frac{|b|^2-|a|^2}{2|b-a|}.
```
Thus the angular projection of $`z`$ is within $`O(\epsilon_n/\eta)`$ of one of the two points where $`v\cdot z=0`$ on the unit circle, for $`\epsilon_n/\eta`$ sufficiently small. If the base has two apices their angular projections are either close or nearly antipodal. The number of unordered apex pairs in these two angular strips is $`o(n^2)`$ for fixed $`\eta`$, by atomless product convergence. The injectivity fact bounds the number of such bases by that pair count. Bases of separation below $`\eta`$ comprise at most a fraction tending to zero as $`\eta\downarrow0`$, again by atomless product convergence. Hence the claimed $`o(n^2)`$ bound.

More quantitatively, write $`M_n(h)`$ for the maximum fraction of projected points in an arc of angular width $`h`$, using circumference one. There are absolute constants such that, for $`\epsilon_n\ll\eta\ll1`$, the number of double-apex bases divided by $`n^2`$ is at most
```math
               O\big(M_n(O(\eta+\epsilon_n))
                      +M_n(O(\epsilon_n/\eta))\big).
```
The first term counts the short bases; for the second term each first apex has its possible partners in a near and an antipodal arc. One may use $`\eta=\sqrt{\epsilon_n}`$. The bound concerns retained apices and bases; removing outliers can kill pins but never create them.

## A base-coupled rank inequality

Let $`\mu`$ be the limit in angular coordinates and let $`U=\mathop{\mathrm{dist}}(X,Y)\in[0,1/2]`$ be the folded angular displacement of two independent samples. Use circumference one, and for $`t\in[0,1/2]`$ put $`b(t)=\min(2t,1-2t)`$. For each finite configuration take the measure of unordered edges, giving weight $`1/n^2`$ to each edge, with coordinates its projected folded angular displacement $`t`$ and its original normalized multiplicity $`r=j/n`$. Discarding outlier vertices does not change the limiting measure. Let $`\Gamma`$ be any subsequential weak limit of these measures. It has total mass $`1/2`$ and angular marginal $`\tfrac12\mathop{\mathrm{law}}(U)`$. Then for all Borel $`B\subset[0,1/2]`$,
```math
 \int \mathbf 1_{\{b(t)\in B\}}
             \frac{(2r-1)_+}{r}\,d\Gamma(t,r)
      \ \le\ \frac12\Pr(U\in B),                         \tag{1}
```
where the ratio is zero at $`r=0`$.

To justify the length-to-base correspondence, place mass $`1/n^2`$ on each retained pin with its angular base endpoints, apex, and original color length (in circle radius units) and rank. Up to $`o(1)`$ total mass there is at most one such pin per unordered base; thus the base displacement marginal in the limit is dominated by $`\tfrac12\mathop{\mathrm{law}}(U)`$. In particular the limiting pin measure assigns zero to coincident angular base endpoints. In every noncoincident limiting pin the equal chord requires the two endpoints to lie at opposite angular displacements $`t`$ and $`-t`$ from the apex (where $`2\sin(\pi t)`$ is the chord length). Its base displacement is consequently $`b(t)`$. This also explains why the exceptional cases $`t=0,1/2`$ do not contribute pin mass.

For the rank lower bound, before deletions a color of multiplicity $`j`$ has at least $`(2j-n)_+`$ pins, by summing $`\binom d2\ge d-1`$ over vertices. No three collinear and no four concyclic imply that each color has maximum degree three: at a fixed vertex as center there can be at most three points at that radius. Deleting a vertex therefore destroys only $`O(1)`$ pins for any one color, including the pins for which it was an endpoint rather than apex. Uniformly, the pin lower bound after removing the outliers is $`(2j-n)_+-o(n)`$.

For precision, clamp each exact color length to $`[0,2]`$ and apply the inverse circle chord map to get its angular label $`t_j`$. This label differs by $`o(1)`$ uniformly from the projected folded displacement of every retained edge of that color, by uniform continuity of the inverse. The same holds for each pin leg. Test the last pin lower bound with a continuous nonnegative function of $`(t_j,j/n)`$ and divide by $`n^2`$: the sum of the uniform $`o(n)`$ losses is $`o(n^2)`$. The bound is exactly the edge measure weighted by $`(2r-1)_+/r`$ in the limit, because $`r`$ converts each color count to its edge count, and outlier edges total $`o(n^2)`$. Together with the doubled-angle base correspondence and the base marginal domination this proves (1) first against continuous tests and then for Borel sets by measure domination.

## Scope

Equation (1) does not by itself exclude the uniform circle limit. For example, an abstract rank/angle law with independent coordinates, uniform folded angle, and rank density $`2r`$ after normalizing its mass to one, satisfies (1). The map $`b`$ preserves uniform measure on $`[0,1/2]`$, and the mean of $`(2r-1)_+/r`$ under that rank density is $`1/2`$. This is not a construction of finite planar general-position point sets. For other angular laws, (1) adds a base-localized constraint to the scalar overlap cap; an obstruction for arbitrary crescent configurations remains missing.
