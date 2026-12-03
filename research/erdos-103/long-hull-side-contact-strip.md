# The middle of a long nonunit hull side borders a shallow contact strip

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This combines the [distinct boundary-face result](boundary-contact-face-separation.md) with saturation and unit separation, without a lattice assumption.

For a sufficiently large finite-multiplicity optimizer, write a nonunit hull side as $`[0,\ell]\times\{0\}`$, with $`K`$ in the upper half-plane. Let $`Q`$ be its incident convex contact face. For $`0<x<\ell`$ put $`f(x)=\max\{y:(x,y)\in Q\}`$ and $`m=\min(x,\ell-x)`$. There is an absolute constant $`C`$ such that for $`m\ge16`$,
```math
                            f(x)\le \frac{\sqrt3}{2}+\frac C m.
```
Thus over a long side's middle part, the entire contact face is inside a strip strictly shallower than one unit once $`m`$ is larger than an absolute constant. For large diameter this is within the depth of the [crossing-free rim](diameter-crossing-free-rim.md).

## Nearest-site localization to the face

Every point of $`K`$ is within distance one of a packing site at finite multiplicity: otherwise an open set of replacement positions after deleting any one site would yield infinitely many exact optimizers. This is the [saturation argument](delaunay-mesh-away-from-bad-stars.md). For a point of $`Q`$, a nearest site can always be chosen among the vertices of $`Q`$. In fact, take a site $`q`$ outside $`Q`$ and follow the segment from the point $`p\in Q`$ to $`q`$. If it exits $`Q`$ through a vertex, that vertex is no farther from $`p`$. Otherwise it exits through an edge that is not a hull side, because both sites of the segment lie in $`K`$ (the possible path along a hull side can be treated by continuity from interior $`p`$). The edge is a unit contact $`ab`$. Write the exit point as $`z=(1-\lambda)a+\lambda b`$. Since $`|q-a|,|q-b|\ge1`$,
```math
 |q-z|^2\ge1-\lambda(1-\lambda)\ge3/4.
```
At least one of $`a,b`$ is at distance at most $`1/2`$ from $`z`$, so that vertex is strictly closer to $`p`$ than $`q`$, using $`|p-q|=|p-z|+|z-q|`$. No site lies strictly inside $`Q`$, because the contact graph and hull sides form its face decomposition with all sites as vertices. This proves the localization, including along the base by continuity.

## Covering plus unit roof edges bounds height

The function $`f`$ is nonnegative and concave on the base interval. Convexity of $`Q`$ gives $`f>0`$ at interior abscissae. For the base point of abscissa $`x`$, its nearest vertex has coordinates $`(x',f(x'))`$ with $`|x-x'|\le1`$, if $`m>1`$: this puts $`x'`$ strictly between the base endpoints and the only nonbase boundary is the upper graph there. That vertex has height at most one. The segment from $`(x,f(x))`$ toward the appropriate base endpoint gives $`f(x')\ge (1-1/m) f(x)`$. In particular $`0\le f\le2`$ at distance at least two from the ends.

On $`[x-m/4,x+m/4]`$, concavity and this height bound at $`x\pm m/2`$ bound the absolute slopes of $`f`$ by $`8/m`$. Covering the two base points at $`x\pm2`$ gives upper-graph vertices on both sides of $`x`$, within distance three in abscissa. If $`x`$ is a vertex choose an adjacent edge within that interval; otherwise choose the consecutive graph vertices spanning $`x`$. This edge is unit: every nonunit edge of $`Q`$ would have to be a hull side, and the distinct boundary-face theorem allows only the base. Its horizontal length $`g`$ satisfies
```math
             (1+(8/m)^2)^{-1/2}\le g\le1.
```
Cover the base point at the midpoint of that horizontal gap. The covering vertex $`q`$ projects into the base interval and onto the upper graph. Its horizontal distance from the midpoint is at least $`g/2`$, since there is no graph vertex of intermediate abscissa. Thus its height is at most $`\sqrt{1-g^2/4}=\sqrt3/2+O(m^{-2})`$. Its abscissa differs from $`x`$ by at most two, so the local slope bound gives the claimed estimate for $`f(x)`$.

The result shows that long nonunit sides have a nearly horizontal unit-edge roof through a thin strip. It does not force that roof to bend by a total amount incompatible with optimality, and says nothing comparable about short sides or the two ends of a long side. No full resolution of #103 is claimed.
