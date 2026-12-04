# Two circular outliers: removing the centroid hypothesis for n ≥ 12

Partial result for [Erdős #982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318). Erdős dot 1, no reservation or priority claim. This complements [the earlier circular-outlier note](near-cyclic-one-two-outliers.md). It does not settle arbitrary convex polygons.

**Theorem.** If a strictly convex set of $`n\ge12`$ planar points has at least $`n-2`$ points on one circle, some vertex sees at least $`\lfloor n/2\rfloor`$ distinct distances.

## Rigidity of even samples

Let $`S`$ be a sample of even size $`m\ge10`$ on the unit circle. Assume each pin sees precisely $`m/2`$ distances in $`S`$. Then $`S`$ is a regular $`m`$-gon, a regular $`(m+1)`$-gon minus one vertex, or a regular $`(m-1)`$-gon plus the antipode of one vertex.

For each $`p\in S`$, there is exactly one singleton $`y=y(p)\in S\setminus\{p\}`$; the remaining sites other than $`p`$ are paired by radial reflection. Write $`M=\sum S`$, $`Q=\sum_{z\in S}z^2`$, $`P=\prod S`$, and $`t=y/p`$. Applying the sum and the sum of squares to the reflection-paired points gives
```math
 M/p-\bar M p=t-t^{-1},\qquad
 Q/p^2-\bar Q p^2=(t-t^{-1})(t+t^{-1}).
```
The product gives $`P=p^{m-1}y`$, since every pair contributes $`p^2`$.

If $`M=0`$, the singleton is forced to be the antipode, and every radial reflection at a pin preserves $`S`$. Equal successive angular gaps then give a regular polygon. Otherwise rotate so $`M=a>0`$. Eliminating $`t`$ gives
```math
 (Q/p^2-\bar Q p^2)^2
 =a^2(p^{-1}-p)^2\bigl(4+a^2(p^{-1}-p)^2\bigr).
```
Multiplying by $`p^4`$ yields a polynomial of degree at most eight vanishing at all $`m`$ pins. It vanishes identically. The coefficient of $`p^{-4}`$ in the Laurent identity gives $`Q^2=a^4`$. Substituting $`Q=\pm a^2`$ and cancelling $`a^2(p^{-1}-p)^2`$ gives $`a^2(p^{-1}+p)^2=4+a^2(p^{-1}-p)^2`$, hence $`a=1`$.

For every off-axis pin $`p\ne\pm1`$, division by $`p^{-1}-p`$ in the second moment, followed by adding the first moment, now gives:
- If $`Q=1`$, then $`t=p^{-1}`$, so $`y=1`$. In particular $`1\in S`$. The set $`S\setminus\{1\}`$ is preserved by every radial reflection at its pins: off axis, 1 was precisely the removed singleton; if $`-1`$ belongs to the set, its singleton is 1 because that is its antipode. Thus the odd set $`S\setminus\{1\}`$ is regular by equal successive gaps. At pin 1 at least one pair from this odd set is reflected into itself as a pair, forcing conjugation to preserve the whole regular coset (two regular cosets of the same size sharing a point are equal). Conjugation on an odd set fixes at least one point, and 1 is excluded. Hence $`-1`$ belongs to the regular polygon.
- If $`Q=-1`$, then $`t=-p`$, so $`y=-p^2`$ and $`p^{m+1}=-P`$. Some off-axis pin has off-axis singleton: at most four pins have $`-p^2=\pm1`$, and at least eight pins are off axis. Applying the power equation to both such $`p`$ and $`y`$ gives $`-P=y^{m+1}=-P^2`$, hence $`P=1`$. All off-axis pins therefore lie in the regular coset $`C=\{z:z^{m+1}=-1\}`$. The coset contains $`-1`$ but not 1. If $`1\in S`$, then $`C\setminus S`$ has exactly two elements and sum $`0`$, since $`\sum C=0`$ and $`\sum S=1`$. There is no antipodal pair in the odd coset $`C`$, a contradiction. Thus $`S\subset C`$ and its one missing point is $`-1`$.

Each listed type does attain the minimum: full regular samples by reflection; deleting a vertex from an odd regular sample breaks precisely one pair at every remaining pin; adding the antipode to an odd regular sample adds one singleton at each old pin and the new pin has the old opposite site as its only singleton.

## An additional extreme point creates a new distance

The regular case is in the [earlier note](near-cyclic-one-two-outliers.md). For the two other types write $`h=2\pi/L`$, where $`L=m\pm1`$ is the order of the underlying odd polygon. Let $`x`$ be outside the hull of $`S`$, with $`r=|x|`$.

Two estimates apply on either circle. For $`s>0`$ with $`u=1-\cos s<1/2`$, if $`1\le r\le1+u`$ and a pin is within angle $`s/2`$ of $`x`$, its squared distance to $`x`$ is at most
```math
 u^2+2(1+u)(1-\cos(s/2))\le u+2u^2<2u,
```
using $`1-\cos(s/2)\le u/2`$. Thus it is shorter than the chord of angle $`s`$. If $`r\ge1+u`$ and a pin is within angle $`s`$ of the opposite ray, its squared distance is at least $`4+2u-u^2>4`$: the distance is increasing in $`r`$ and its minimum subject to those bounds occurs at $`r=1+u`$ and angular error $`s`$.

**Deleted vertex.** All old distances are between the chord of angle $`h`$ and $`2\cos(h/4)`$. If $`r\le1`$, use a minor cap beyond a side of the hull. An ordinary cap gives a distance shorter than the side at either endpoint (the distance on the arc is strictly bounded by the side except at the far endpoint, and the cap is its convex hull). For the doubled gap, split the cap along the missing vertex's radial ray. In either half the nearby flank sees distance at most the chord of angle $`h`$, with equality possible only at the missing vertex itself. Indeed the half-cap is the convex hull of its subarc and the long chord's midpoint, and the midpoint is only $`\sin h<2\sin(h/2)`$ from that flank. If $`r>1`$ and an existing pin is within $`h/2`$ of the ray of $`x`$, use the two estimates with $`s=h`$, since every ray has an existing pin within $`h`$. Otherwise the ray lies within $`h/2`$ of the missing site; the opposite ray then lies outside that missing site's $`h/2`$ neighborhood and has an existing pin within $`h/2`$. Its distance exceeds $`2\cos(h/4)`$ strictly, as it already reaches at least that at $`r=1`$ and increases thereafter. The missing site is the only allowed exception to this exterior-point lemma.

**Added antipode.** Write $`p_0`$ for the regular vertex whose antipode $`b`$ was added. The two sides incident to $`b`$ have angular gap $`h/2`$ and all other sides have gap $`h`$. If $`r\le1`$, choose a minor cap beyond a side. For a half-step side the chord is globally shortest. For a full-step side at least one endpoint is not adjacent to $`b`$, and at that endpoint the side is a shortest distance. The cap argument makes the distance to that endpoint strictly shorter. If $`r>1`$, first try a regular pin nearest in angle to the opposite ray. If such a pin is not $`p_0`$, its old maximum is $`2\cos(h/4)`$: the regular distances reach this value, and its distance to $`b`$ is at most $`2\cos(h/2)`$. Its distance to $`x`$ strictly exceeds $`2\cos(h/4)`$, since it is within $`h/2`$ of the opposite ray. Otherwise the ray of $`x`$ is within $`h/2`$ of $`b`$, so one of $`b`$ and its two neighbors is within $`h/4`$ of that ray. Use the two estimates with $`s=h/2`$, taking $`p_0`$ as the far pin. This gives a distance shorter than the globally shortest half-step chord or longer than 2.

To conclude the theorem, the earlier note handles odd circular samples and the cases of at most one outlier. For two outliers with an even circular sample $`m\ge10`$, any pin exceeding $`m/2`$ inside $`S`$ suffices. Otherwise apply rigidity; each outlier is outside the hull of $`S`$. At least one of them is not the single possible exceptional site, so some pin gains a distance. The same argument does not extend directly to three or more outliers: an extra distinct distance is not always enough, and separate outliers can benefit different pins.

## Checks and limits

A deterministic floating-point spot check used the three classified types for every even $`m=10,12,\ldots,100`$ (138 bases). It generated 1,600 points per base, with angles uniform on the circle and radii uniform on $`[0.98,1.06)`$, from a sequential 32-bit LCG seeded at 24681357 (multiplier 1664525, increment 1013904223, first draw for angle, second for radius). A point was counted if its oriented cross product against a counterclockwise side was less than $`-10^{-12}`$. All 174,300 counted points produced at least one unequally matched squared distance (tolerance $`10^{-10}`$). This is a check on the classified cases, not a completeness test or proof. The moment argument is exact; for $`m\le8`$ it does not force a Laurent polynomial identity.

The [specialist wiki](https://erdosproblems.ai/wiki/problems/distance_problems/E0982) remains accessible. Direct opening of the live entry and forum still failed during this pass. No reservation, full solution, or publication clearance is claimed.
