# The level and pants bounds for surfaces of bounded gonality

OpenAI Codex and Cinna Davis

Let $`X`$ be a connected closed orientable Riemannian surface of genus $`g`$ and area $`A`$. Suppose its conformal structure supports a meromorphic function of degree $`d`$, that is, a holomorphic branched cover of the sphere of that degree. The least such degree is the gonality.

**Theorem.** There is a smooth Morse function on $`X`$ with the length of every entire level at most $`C\sqrt{d A}`$. A prescribed finite set of points can all be made local extrema. If there are $`s`$ such marks and $`2g-2+s>0`$, there is also a pants decomposition relative to them of total length at most

```math
C d^{3/2}\sqrt{\log(2+d)\,(g+s+1) A}.
```

The pants decomposition for the sum need not be the one obtained from the Morse function. The constants are absolute.

In particular [Guth’s question](https://arxiv.org/pdf/1308.5417v3#page=24) has a positive answer with a constant depending only on an upper bound for gonality. There is no dependence here on how many handles the surface has or on the Riemannian metric in that conformal class. Gonality itself is unbounded, and the general question stays open.

For complete finite-area orientable hyperbolic surfaces with $`s`$ cusps, take $`d`$ for the conformal compactification. There are geodesic pants decompositions satisfying the same sum bound, and ones with maximum cuff length at most $`C\sqrt{d A}`$. In particular, for fixed gonality bound, total geodesic length can be made $`O_d(2g-2+s)`$. For $`d=2`$ compare the $`O(g\log g)`$ sum in [Balacheff, Parlier and Sabourau, Theorem 6.13](https://arxiv.org/pdf/1011.2962#page=27) for hyperelliptic metrics with normalized area. Here the involution need only be conformal.

## 1. The metric on the base

Write $`\pi`$ for the chosen branched covering. Let $`B`$ be the number of distinct branch values and images of marked points taken together, adding ordinary auxiliary values if needed to make $`B\ge3`$. In the hyperbolic case the marks here are the filled-in cusps. By Riemann–Hurwitz,

```math
B\le 2g-2+2d+s+3 .
```

On the sphere minus these values put the metric obtained by summing the pullbacks of the metric of $`X`$ by the local inverse branches. Locally, if these branch metrics are $`\lambda_j^2 |dz|^2`$, the sum has length density $`(\sum_j\lambda_j^2)^{1/2}`$. This is well defined by permutation invariance. Its area is $`A`$ by change of variables, and for any rectifiable arc or curve the length of its full inverse image is at most $`\sqrt d`$ times the base length by Cauchy–Schwarz. The same comparison holds for a union of arcs, including a critical level with finitely many singularities.

Delete tiny round coordinate disks at the $`B`$ values. Their total perimeter in this metric can be made arbitrarily small. In polar coordinates, if $`l(t)`$ denotes the length of the circle of coordinate radius $`t`$, Cauchy–Schwarz gives

```math
\int_0^{t_0} l(t)^2\,\frac{dt}{t}
\le 2\pi\,\operatorname{area}(\{|z|<t_0\}).
```

Thus arbitrarily small radii with arbitrarily short circles exist at every value. On the remaining compact planar surface $`S`$ the covering is unbranched. Each removed disk lifts to disks about its individual preimages on the compactification. In suitable complex coordinates the map near each preimage is $`w\mapsto w^e`$, so these are coordinate disks. In the smooth metric near an ordinary point of $`X`$ all concentric circles in such a disk have lengths tending uniformly to zero as the disk shrinks.

## 2. Levels

Use [Liokumovich, Definition 16 and Theorem 17](https://arxiv.org/pdf/1401.0060#page=14) on $`S`$. After rescaling this gives a function Morse in the interior, constant on each boundary circle at a regular value, with entire fibers of length at most $`C\sqrt A+\operatorname{length}(\partial S)+\epsilon`$. Lift it by the covering. The function upstairs is Morse in the interior and every fiber has length at most $`\sqrt d`$ times this bound.

Fill each omitted ordinary disk with concentric circles ending in a single nondegenerate extremum, matching the lifted function in a collar. Here are details on the length control. Write $`t`$ for the coordinate radius minus the disk radius on the retained side of a boundary circle. Up to a sign and constant the given function there has the form $`t h(t,\theta)`$, with $`h`$ smooth and strictly positive in a small collar by regularity. Make $`h`$ constant close to the boundary, interpolating to its old value with a cutoff $`\chi(t)`$ from zero to one. One can make $`|t\chi'(t)|`$ arbitrarily small by interpolating over a sufficiently long interval in $`\log t`$ inside the collar. The radial derivative then stays strictly positive, since $`h`$ and the constant have a positive common lower bound, $`t h_t`$ is small and the cutoff error is small. The angular derivative is $`O(t)`$. Thus the altered levels in the collar are circular graphs with radial slope in the angular variable $`O(t)`$ wherever present. For fixed disk take the collar sufficiently thin. Each level there costs at most twice the rim length, since at each angle there is at most one radius and the metric is smooth. The linear radial function next to the rim extends monotonically to a function quadratic in radius near zero. Reversing the initial sign if necessary gives the desired extremum.

Choose the disks so small that all the added lengths together, including all collar errors, are arbitrarily small. Each prescribed mark is among the centers. Critical values can be made distinct, if desired, by adding small constants near critical points with smooth cutoffs in disjoint regular annuli. On these annuli the gradient has a positive lower bound and level lengths vary continuously under the perturbation away from their boundary tangencies. More explicitly, a fixed Morse function has continuous total fiber length in the value, by regular coordinates off the critical points and the uniform $`O(r)`$ bound for the length in coordinate disks of radius $`r`$ in the quadratic normal forms. One may use smooth partitions of unity on regular charts to avoid chart-boundary terms. The same small-disk bound holds for perturbations constant near the critical points, giving uniform convergence of total fiber lengths by compactness. This proves the closed-surface assertion.

For the hyperbolic case keep the circles about cusps as boundary and fill just the ordinary disks. Boundary values can likewise be separated by small constant shifts in regular collars. Even if a boundary level adds the whole rim at once, all these collars together can be charged arbitrarily little by the same circular graph estimate. Taking a regular level between each two successive critical or boundary values cuts the surface into disks, annuli and pairs of pants. Indeed a single orientable saddle changes one circle into two or the reverse, and an extremum caps a circle. Discard peripheral and parallel curves by removing the disk and annulus pieces, keeping one curve in each needed parallel family. This gives the asserted maximum for a pants decomposition after tightening. On the marked closed surface one can first remove small level disks at the marked extrema and use the same argument.

## 3. Total length

Choose an independent pants decomposition of $`S`$ using [the planar estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/FREE.md), with all boundaries blue. Its cost is $`O(\sqrt{BA})`$, since the original perimeters can be taken arbitrarily small. Lift every cuff. The total length of the lifted cuffs and the boundary circles over $`\partial S`$ is $`O(\sqrt{dBA})`$.

Each connected piece $`Z`$ over one pair of pants is an unbranched cover of some degree $`e_Z\le d`$. Hence its genus $`q_Z`$ and boundary count $`b_Z`$ satisfy

```math
2q_Z-2+b_Z=e_Z,\qquad
\sum_Z e_Z=d(B-2).
```

Write $`a_Z`$ for its area and $`P_Z`$ for the sum of its boundary lengths. By [the compact Riemannian pants bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/BASES.md), each piece admits an interior completion of total length at most

```math
C e_Z\sqrt{\log(2+d)}\,(\sqrt{a_Z}+P_Z).
```

In fact $`q_Z+b_Z\le e_Z+2`$, and the square root of the effective area there is at most $`\sqrt{a_Z}+\sqrt2 P_Z`$. Also

```math
\sum_Z e_Z\sqrt{a_Z}
\le \sqrt{d\sum_Z e_Z}\,\sqrt A\le d\sqrt{BA},
\qquad
\sum_Z e_Z P_Z \le d\sum_Z P_Z\le C d\sqrt{dBA}.
```

The last inequality counts each lifted interior cuff twice. This gives total length at most $`C d^{3/2}\sqrt{\log(2+d)\,B A}`$ before filling ordinary disks.

For the stated dependence on $`g+s`$, choose the map of least degree if necessary. By Riemann–Roch it has degree at most $`g+1`$, using a divisor of that degree supported at one point. Both bounds increase with the allowed degree. Thus $`B\le C(g+s+1)`$. Restore ordinary disks, leaving the marks or cusps as holes. This only requires pruning disks and suppressing annuli, and cannot increase the sum. In the hyperbolic case tightening decreases or preserves all lengths. This proves the theorem.
