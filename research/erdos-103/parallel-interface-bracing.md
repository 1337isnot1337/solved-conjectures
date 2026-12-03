# Which diameter cables can brace a parallel unit-contact interface?

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. The [pinned strip example](two-side-pinned-defect-strip.md) showed that local near-lattice order and fixed-boundary rigidity do not exclude a thin defect strip. This result tests what exterior or diameter support is needed on a partition across such a strip.

## Interior support: at least five outgoing contacts

Suppose two disjoint groups $`A,B`$ of at least two distinct sites each are strictly interior to the hull of a finite-multiplicity optimizer. Suppose every unit contact across $`A,B`$ is parallel and points from $`A`$ to $`B`$ in the same direction $`n`$. Then at least **five** unit contacts leave $`A\cup B`$, regardless of how many unit contacts cross the interface.

Restrict to independent infinitesimal rigid motions of the two groups, with all exterior velocities zero. This is a six-dimensional velocity subspace. An intergroup contact $`a,b=a+n`$ has favorable derivative
```math
 n\cdot(u_B-u_A)+\bigl(n\cdot J a\bigr)(\omega_B-\omega_A),
```
where $`J`$ is the $`90^\circ`$ rotation and velocities are $`u+\omega Jp`$. The contact rows are affine in $`n\cdot Ja`$, so just the two extreme values suffice to impose all of them. If there were at most four outgoing contacts, there would be at most six homogeneous inequalities on the six-dimensional space. They cannot have zero as their feasible cone: if rank is deficient, a kernel vector works, and if all six rows are independent, solve with every row positive. A nonzero feasible velocity gives actual planar companions by straight displacement: all its active constraints are unit lower bounds, with favorable nonnegative quadratic terms, and all diameters involving a moving site are slack. The fixed hull ensures infinitely many incongruent companions. This contradiction proves the count.

## A global partition: a two-coordinate chord test

Now partition the **entire** optimizer into $`A,B`$, each of size at least two. Again suppose every active unit contact across the partition points in one direction $`n`$ from $`A`$ to $`B`$. Assume also that the projection on $`n`$ of every active diameter vector oriented from $`A`$ to $`B`$ is strictly positive. There is at least one crossing edge of each kind in the criterion below.

Use Cartesian axes with tangent horizontal, $`n`$ upward, and choose any horizontal reference line $`y=0`$. A cross unit contact has the same horizontal coordinate $`x`$ at its two ends; let $`[x_{\min},x_{\max}]`$ be their span. For each crossing diameter, orient its direction vector $`d`$ from $`A`$ to $`B`$, set $`\lambda=d_x/d_y`$, and let $`\xi`$ be the horizontal intercept of its line at $`y=0`$. Let $`C`$ be the convex hull of the cable points $`(\lambda,\xi)`$, and $`I`$ the segment of strut points $`(0,x)`$, $`x_{\min}\le x\le x_{\max}`$.

**Criterion.** Relative infinitesimal rigid-body motions of the two groups are all blocked if and only if
```math
 \mathop{\mathrm{ri}}(C)\cap\mathop{\mathrm{ri}}(I)\ne\varnothing,\qquad
 \mathop{\mathrm{affdim}}(C\cup I)=2.
```
Here $`\mathop{\mathrm{ri}}`$ means interior in the affine hull, so the relative interior of a singleton is that point. In particular finite multiplicity requires both conditions, by the [first-order lifting theorem](general-first-order-lift.md).

To prove this, subtract the global rigid motion so $`A`$ is fixed. Write the velocities of $`B`$ as $`v(x,y)=(w,z)+\omega(-y,x)`$. Every crossing strut gives $`z+x\omega\ge0`$. A crossing cable ending at $`(x_b,y_b)\in B`$ gives
```math
 z+\lambda w+(x_b-\lambda y_b)\omega
   =z+\lambda w+\xi\omega\le0
```
after dividing by $`d_y>0`$. Internal rows vanish under these relative motions. The full row matrix in variables $`(z,w,\omega)`$ has rank three exactly when the combined planar point set has affine dimension two. The feasible cone is zero exactly when the matrix has that rank and its rows admit a strictly positive linear dependence. One direction follows from the strict alternative, since the image then has no nonzero vector in the nonnegative orthant; conversely a positive dependence forces all feasible rows to vanish. Each unsigned row has first coordinate one, so after normalizing the weights the dependence means equality of two positive-weight convex averages, one from struts and one from cables. The set of positive-weight averages of all points of a finite list is its relative interior. This proves the criterion, including redundant or repeated rows. When it fails, a nonzero first-order relative motion is not Euclidean on the whole packing because $`A`$ contains two fixed distinct sites.

**Exactly two crossing diameter cables.** If $`x_{\min}<x_{\max}`$, the test then has a direct geometric form: the cables must have strictly opposite tangent slopes, and the horizontal coordinate of the intersection of their lines must lie strictly between $`x_{\min}`$ and $`x_{\max}`$. Indeed their segment in $`(\lambda,\xi)`$ crosses $`\lambda=0`$ internally only with opposite slopes. At the geometric intersection $`(X,Y)`$, both intercepts satisfy $`\xi_i=X-\lambda_iY`$; the convex average with slope zero is exactly $`X`$. With only two crossing cables and one strut coordinate $`x_{\min}=x_{\max}`$, the two conditions cannot hold simultaneously. As a sign check, for a strut span $`[0,2]`$, opposite-slope cables intersecting at $`X=1`$ pass, and intersecting at $`X=3`$ fail.

For more cables, the endpoints of $`C\cap\{\lambda=0\}`$ come from zero-slope cable points or from chords joining opposite-slope cable points. In geometric terms the latter candidates are the horizontal projections of pairwise cable-line intersections. Hence the obstruction can be checked without solving any unknown interior stress.

The whole-optimizer partition with one-signed parallel crossing struts is a hypothesis, not something the near-lattice patches currently guarantee. The bracing test does not resolve #103.
