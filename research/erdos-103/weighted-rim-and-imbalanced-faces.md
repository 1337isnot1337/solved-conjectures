# The weighted face-count budget permits nonunit hull sides and some imbalance

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This extends the [triangle and central-face obstruction](triangles-and-central-face-budget.md) beyond all-unit hulls and beyond exact separate balance at all exceptional faces.

Let $`X`$ be a large exact diameter optimizer of finite multiplicity and diameter $`D`$, with connected unit-contact graph. Add the nonunit hull sides to the embedded graph. A bounded face is *good* if it is a simple unit equilateral triangle or a simple convex centrally symmetric polygon whose edges are all unit. Everything else is exceptional. Sort all edge vectors into orientation classes modulo $`\pi/3`$, retaining actual lengths, including for the added sides. Call a class *imbalanced* if for some bounded face the sum of its oriented vectors on the face walk is nonzero. Only exceptional faces can witness imbalance. Put $`P_{\rm bad}`$ equal to the total length of hull sides in imbalanced classes, and $`E_2=\sum_f \mathop{\mathrm{per}}(f)^2`$ over the exceptional bounded face walks, counting length with repetitions.

**Theorem.** There is an absolute $`c>0`$ such that for sufficiently large $`D`$,
```math
                     D\,P_{\rm bad}+E_2\ \ge\ cD^2.
```
For example, the infinite-multiplicity criterion allows nonunit hull sides when all classes are balanced and there are finitely many exceptional boundary faces of perimeter $`o(D)`$. More generally a sublinear hull length in imbalanced classes and subquadratic exceptional squared-perimeter budget are incompatible with finite multiplicity. This does not assert these bounds for general optimal contact graphs.

## Hull sums now have real lengths

Use the finite-multiplicity fact that only true hull vertices can lie on its boundary. Rotate every balanced class separately, and merge all imbalanced classes into one additional rotation block $`U`$. The vectors of each block sum to zero on every bounded face: for the merged one this follows by subtraction of all balanced sums from the total closed walk. Thus each block can rotate independently and the increments integrate along graph paths. This uses the same [cycle-space argument](contact-face-rotation-modes.md) with the added sides treated as auxiliary length constraints. A missing hull block, if it occurs, has no effect on the estimates (indeed it would also give a motion with fixed hull). Summing face closures gives separate closure of all block lists on the hull. They are cyclically ordered convex lists, so the hull is the Minkowski sum of their polygons $`K_c`$ and $`K_U`$, up to translation, allowing segments and an empty block.

For a balanced class write its six nonnegative lengths in the six consecutive directions as $`\ell_0,\ldots,\ell_5`$, taking zero for absent sides. Subtract the minimum length in each antipodal pair to split off up to three segments. The residual closure equation is $`\sum_{i=0}^2(\ell_i-\ell_{i+3})u_i=0`$ for the three directions $`u_i`$ at increments of sixty degrees. Its real kernel is spanned by $`(1,-1,1)`$. Thus any remaining sides form one of the two alternating equilateral triangles with a common real side length. This is the weighted version of the previous hull decomposition. If $`P_c`$ is the total length of the class on the hull, then $`|K_c|=O(P_c^2)`$ and
```math
             \sum_{c\ {\rm balanced}} |K_c|
                   =O\left(\sum_{e\ {\rm hull}} |e|^2\right)=o(D^2).
```
Indeed there are at most six hull sides per orientation class, since the true hull is strictly convex. The near-disk control puts every tangent within $`o(1)`$ of its radial quarter-turn along the entire hull; on an individual side the tangent is constant, so the side spans $`o(1)`$ radial angle and has length $`o(D)`$, uniformly. Total hull length is $`O(D)`$. We also have $`|K_U|=O(P_{\rm bad}^2)`$. The area bound remains valid for segments with their two-edge perimeter convention.

Signed areas add along the rotated graph for all sufficiently small angles by cancellation of interior edges. As before, mixed angle derivatives separate the sine/cosine terms of any two distinct blocks, and subtracting these identities leaves an identity for the constant parts (both edges in the same block). An exceptional face contributes $`O(\mathop{\mathrm{per}}(f)^2)`$ to the sum of absolute values of its coefficients, by the signed shoelace expansion with the actual edge lengths. This bound works both at the original angles and when each block-pair's sinusoid is evaluated at a separately chosen angle. A good triangular face contributes its entire area $`q/2`$ to the constant term, where $`q=\sqrt3/2`$.

## Costs of faces meeting imbalanced directions

At finite multiplicity, a convex good face has no collinear successive edges. Any such intermediate site on its straight side would be unable to lie on the hull (all its hull sites are true vertices). All its unit neighbors would lie in the closed half-plane outside the face, because a contact edge toward the face interior would be part of the embedded graph and could not pass through the open face. The site could move a little into the face using the [single-site motion criterion](hull-endpoint-density.md); it has no active diameter as an interior site. This would give infinite multiplicity. Thus a convex good central face is a zonogon with $`k_f`$ distinct projective directions, one unit segment per direction.

For such a face, its area is the sum of $`|\sin(\theta_i-\theta_j)|`$ over its distinct axis pairs. The constant area identity bounds the total number of good triangles, the total sine sum for two directions inside the same balanced class, and the total sine sum for pairs both from $`U`$, by
```math
                    O\left(\sum_c |K_c|+P_{\rm bad}^2+E_2\right).
```
All good-face contributions are nonnegative, and all same-balanced-class sines between distinct axes equal $`q`$. For pairs with one axis from $`U`$ and one balanced, use the mixed-area identities at the original orientations, summing over balanced $`c`$. The mixed area of convex block polygons $`K_U,K_c`$ is $`O(P_{\rm bad}P_c)`$, by the polygon support formula or the elementary bound of the support by the diameter after translating one piece to contain the origin. Therefore the total sine sum over good-face pairs containing at least one imbalanced direction is
```math
                         O(DP_{\rm bad}+E_2)+o(D^2).
```

In a simple convex central face with unit sides, every axis has some other axis at projective angle at least $`\pi/6`$. Otherwise all axes would be in the projective open arc of radius $`\pi/6`$ centered at that particular axis, leaving a gap $`>2\pi/3`$. Such a gap between successive explicit oriented unit sides is impossible: the chord over the two steps would be $`2\cos(\text{gap}/2)<1`$. Thus each imbalanced axis in the face can be charged to an incident pair of sine at least $`1/2`$; any pair is charged at most twice. The number of imbalanced-axis occurrences over all central good faces is consequently $`O(DP_{\rm bad}+E_2)+o(D^2)`$.

Use the former pair weight $`w=1`$ at projective separation at least $`60^\circ`$ and $`w=1/2`$ otherwise. If a central good face has no imbalanced axis, its Euler contribution $`k_f-1`$ is at most the weighted total of balanced pairs, by the [previous face bound](direction-balanced-face-count-obstruction.md). If it does have an imbalanced axis, with $`g`$ balanced axes and $`b\ge1`$ imbalanced ones, then its balanced-pair weight is at least $`\frac12\binom{g}{2}`$, and
```math
                     (g+b-1)-\tfrac12\binom{g}{2}\le b+\tfrac12\le \tfrac32 b
```
for every integer $`g\ge0`$. Thus the added charge incurred by discarding *all* imbalanced pairs is covered by the occurrence estimate, not by the number or perimeter of all central faces. This use of distinct axes avoids a large cost from a straight chain of repeated equal vectors.

## Balanced cross-class weights and the final population bound

For two balanced classes $`c,d`$ evaluate their mixed-area budget at their canonical relative offset of $`30^\circ`$ within the sixty-degree interval, as in the previous note. The area coefficient of each cross-class unit axis pair then equals $`w`$. On the hull the canonical mixed area equals
```math
             \frac14\sum_{e\in c,\ e'\in d} |e|\,|e'|\,w(e,e').
```
The earlier equality for unit segments and unit triangles extends by bilinearity of mixed area to scaled triangles and segments. The weighted side expression is likewise bilinear in the lengths and additive when collinear parts of a side are split or recombined. It therefore follows for the weighted $`K_c,K_d`$ decomposed above. Summing exceptional coefficient errors costs $`O(E_2)`$, and the same-class balanced terms are bounded by the constant area budget.

If $`m`$ is the number of true hull sides, Euler and edge incidences give
$`n=1+m/2+\sum_f(\ell_f/2-1)`$, where $`\ell_f`$ here is the *number* of steps in the augmented walk, not its perimeter length. Every step has length at least one, so the exceptional Euler terms are $`O(E_2)`$. Using $`m=O(D)`$, the triangle bound, and the central-face estimates now gives
```math
 n\le \frac14\sum_{\{e,e'\}\ {\rm hull\ pair}} |e|\,|e'|\,w(e,e')
                                            +o(D^2)+O(DP_{\rm bad}+E_2).
```
The sum may include all pairs because the additional terms are nonnegative.

With arclength weights $`|e|`$, the empirical hull tangent measure is asymptotically uniform, without an all-unit assumption: in the near-disk support origin, each side has tangent within $`o(1)`$ of the radial quarter-turn, and arclength per unit radial angle is $`(D/2)(1+o(1))`$ uniformly. Thus in the weighted pair sum, the valid projective separations have fraction $`1/3+o(1)`$, as before, and the mean weight is $`2/3+o(1)`$. The diagonal terms are harmless since $`\sum |e|^2=o(D^2)`$. With $`P\sim\pi D`$, the bound is
```math
                  n\le \pi^2D^2/12+o(D^2)+O(DP_{\rm bad}+E_2).
```
The [disk-lattice lower bound on the size of an exact optimizer](hull-endpoint-density.md) is $`n\ge \pi D^2/(4q)`$. The quadratic coefficient there is strictly larger since $`\pi q<3`$. This proves the asserted budget.

The remaining regime includes a linear hull perimeter in imbalanced classes or a quadratic squared-perimeter budget of exceptional faces. Neither possibility is excluded by the present approach, so the unrestricted multiplicity conjecture remains open.
