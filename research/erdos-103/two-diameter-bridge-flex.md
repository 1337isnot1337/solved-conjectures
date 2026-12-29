# A nonpendant unit bridge needs at least three cross diameters

**Related work.** [Mingyu Jeong, Remark 4.8](https://hexagonmath.org/pdf/2612.00324v1#page=27) requires at least two diametral pairs across any contact bridge for $`n\ge3`$ at finite multiplicity. The result below requires at least three when both sides have size at least two.

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1.

**Proposition.** Let $`X=S\sqcup T`$ be an exact minimum-diameter unit-separated planar packing, with $`|S|,|T|\ge2`$, and suppose exactly one unit edge $`xy`$ crosses the cut, where $`x\in S,y\in T`$. If at most two diametral pairs cross the cut, then this order has infinitely many incongruent exact minimizers.

Keep $`S`$ fixed and move $`T`$ rigidly. All lower constraints across the cut except $`xy`$ are initially strict, as are all cross upper constraints other than the listed diameters. Constraints inside the parts are unchanged. A nonconstant continuous choice of the rigid motion of $`T`$ in the construction gives infinitely many congruence classes: there are only finitely many label assignments per class, and for each one there are at most two isometries fixing the two distinct labeled points of $`S`$. Thus that class can occur in only finitely many labeled placements of $`T`$.

## Easy angular cases and the linear obstruction

If there is at most one cross diameter, rotate $`T`$ about $`x`$ by a small angle in a shortening direction. Any diameter chord collinear with $`x`$ has $`x`$ on the chord, since a site outside a diametral segment on its supporting line would be farther from an endpoint than the diameter. Such an upper constraint is either constant or shortened to second order on rotation about $`x`$. The bridge length stays fixed. The same argument handles two cross diameters if one supporting line contains $`x`$ or $`y`$: rotate about that endpoint and choose the sign using the other diameter.

Now suppose there are two cross diameters $`a_i b_i`$, $`a_i\in S,b_i\in T`$, $`i=1,2`$, and neither supporting line contains a bridge endpoint. For a relative infinitesimal rigid motion $`v(z)=w+\omega Jz`$ of $`T`$, with $`J`$ the counterclockwise quarter-turn, define
```math
 L_0=(y-x)\cdot v(y),\qquad L_i=(b_i-a_i)\cdot v(b_i)\quad(i=1,2).
```
These are half the corresponding squared-length derivatives. The tangent plane $`L_0=0`$ is realized by genuine bridge-preserving curves: its velocity at $`y`$ is a multiple of $`J(y-x)`$, so move $`y`$ along its unit circle about $`x`$ and rotate $`T`$ about its moving $`y`$ with rate $`\omega`$. Neither $`L_i`$ restricts to zero on this plane, since rotation about $`x`$ has nonzero derivative for each. If the two restricted functionals are not negative multiples, some tangent velocity satisfies $`L_1,L_2<0`$. Its bridge-preserving curve works.

Otherwise the restrictions are negative multiples. The two diameter lines meet at a unique point $`c`$ on both chords: distinct diameters share an endpoint or cross properly, by the quadrilateral argument, and distinct collinear diameters with all endpoints in $`X`$ are impossible. Thus $`L_1,L_2`$ are independent on the full three-dimensional rigid-motion space, since their translation coefficient vectors are nonparallel. Dependence of their restrictions implies that $`L_0`$ lies in their linear span. The infinitesimal rotation about $`c`$ lies in the kernel of both $`L_i`$, hence in the kernel of $`L_0`$. This means $`c`$ also lies on the bridge supporting line.

## Resolving concurrency by second order

If $`c`$ is not in the open segment $`xy`$, simply rotate $`T`$ about $`c`$. Each cross diameter has endpoints on opposite rays from $`c`$, or one endpoint equal to $`c`$, so its length cannot increase. The bridge has its endpoints on the same ray or one at the center, so its length cannot decrease. This gives a valid motion.

If $`c\in(x,y)`$, translate coordinates to $`c=0`$, set $`e=y-x`$ (a unit vector), and write $`x=-s e,\ y=t e`$ with $`s,t>0,\ s+t=1`$. A bare rotation would shorten the bridge. Instead move $`T`$ by
```math
 z\longmapsto R_\theta z+\rho(\theta)e,\qquad
 \rho(\theta)=\sqrt{1-t^2\sin^2\theta}-s-t\cos\theta
             =\tfrac12 st\,\theta^2+O(\theta^4).
```
The positive square root ensures the new bridge has length exactly one. For a cross diameter, write $`a=-r f,\ b=(D-r) f`$ for its oriented unit vector $`f`$, with $`D=\mathop{\mathrm{diam}}X>1`$. Its new squared distance is
```math
 D^2+\bigl[-r(D-r)+D st(e\cdot f)\bigr]\theta^2+O(|\theta|^3).
```
Neither endpoint equals $`x`$ or $`y`$ by the earlier angular case. Each is at distance at least one from the nearer bridge endpoint to $`c`$, which is within $`1/2`$ of $`c`$. Hence both $`r,D-r\ge1/2`$. Therefore $`r(D-r)\ge D/2-1/4>D/4\ge Dst`$, proving that both cross diameters strictly shorten. Initially slack constraints persist along the motion. By optimality the diameter stays at $`D`$ (in the strict-shortening cases there must be an unchanged internal diametral pair). This completes the proof.

The argument does not rule out pendant bridges or nonpendant bridges with three or more cross diameters. In the latter case a genuine first-order lock of both relative degrees of freedom is possible at the level of the sign constraints; establishing or excluding it geometrically remains open.
