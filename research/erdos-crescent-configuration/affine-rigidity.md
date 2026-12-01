# Affine rigidity of planar crescents

Partial work on [Erdős #217](https://www.erdosproblems.com/217), tracked in [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). This excludes every non-similarity affine deformation preserving the labeled length equalities in a crescent of size at least five. It does not exclude nonlinear deformations or isolated realizations. The [classification of four- and five-point crescents](https://arxiv.org/abs/1610.07836) treats rigidity and flexible realizations; the assertion here only concerns affine maps, but applies at every size.

## An absolute displacement bound with an equality classification

Let $P$ be a planar $n$-point set with no three collinear and no four concyclic, where $n\ge5$. In any orthonormal coordinate frame there are **at least $n$ distinct absolute displacement pairs** between distinct points, where the pair for $p,q$ is
~~~math
 (|p_x-q_x|,|p_y-q_y|).
~~~

To prove the bound, write $X$ for the occupied first coordinates and $Z\subset X$ for the columns with two points. There are no columns with more than two points. Put $k=|X|$ and $q=|Z|$, so $n=k+q$. For a finite subset $U\subset\mathbb R$ let $U^+$ denote its positive difference set. Its size is at least $|U|-1$, by the differences to the minimum. For $|U|\ge2$, equality forces $U$ to be an arithmetic progression: after shifting its minimum to zero, the positive differences are exactly its nonzero elements. Subtracting the least positive element from each larger one lands back in $U$, forcing all elements to be consecutive multiples of this least element.

If $q=0$, we have at least $k-1=n-1$ absolute displacement pairs from the positive first-coordinate gaps. If there are only $n-1$, the first coordinates are an arithmetic progression and the absolute second-coordinate gap between consecutive points is a fixed value $h$. If $h=0$, all the points are collinear. Otherwise successive increments of the second coordinate must alternate signs: two consecutive equal signs make three consecutive points collinear. This leaves only two second coordinates, and no three collinear implies $n\le4$.

Suppose $q\ge1$. Every positive first-coordinate gap in $X^+$ gives at least one pair. For any gap in $Z^+$ there are at least two: between two double columns, all four absolute second-coordinate gaps cannot coincide, since each point of the second column would have to lie at the midpoint height of the first. Finally at least one pair has first coordinate zero. Hence the total is at least
~~~math
 |X^+|+|Z^+|+1\ge (k-1)+(q-1)+1=n-1.
~~~
If equality holds, all double columns have the same vertical length $h>0$; every gap in $Z^+$ admits exactly two absolute second-coordinate gaps, and every other positive first-coordinate gap admits exactly one. Two double columns with equal lower heights would make a rectangle, prohibited by no four concyclic. If their lower heights differ in absolute value by $\delta>0$, their absolute second-coordinate gaps are $\delta$, $|\delta-h|$, and $\delta+h$. Exactly two values occur only when $\delta=h/2$. Thus the lower heights of double columns must be pairwise separated by $h/2$, which implies $q\le2$.

If $q=1$, every singleton is at the double column's midpoint height because its first-coordinate gap from that column admits only one second-coordinate gap. At most two singleton points can lie on this horizontal line, so $n\le4$.

If $q=2$, let $d>0$ be the first-coordinate gap between the double columns. A singleton cannot be at gap $d$ from both double columns, as their first coordinates differ by $d$. If its gaps from both differ from $d$, it must be at both midpoint heights, which are distinct. In the remaining case its gap from one double column is $d$ and its gap from the other is not. Its height must be the midpoint height of the latter, which is an endpoint height in the former, since the lower heights differ by $h/2$. Its two absolute second-coordinate gaps from the former column are then $0$ and $h$, incompatible with the already fixed possibilities $h/2$ and $3h/2$ at gap $d$. Thus there is no singleton and $n=4$. All equality cases have now been excluded for $n\ge5$.

## Application to affine maps and affine velocities

Suppose an affine map with linear part $T$ respects the original equal-distance classes of a planar crescent. If the symmetric matrix $T^{\mathsf T}T$ is not scalar, choose an orthonormal eigenbasis. Every original squared-distance class then fixes both $x^2+y^2$ and $\lambda_1 x^2+\lambda_2 y^2$ for its displacement vectors. Distinct eigenvalues force fixed $x^2$ and $y^2$, so each original class gives only one absolute displacement pair. There would be at most $n-1$ pairs, contrary to the bound. Thus $T^{\mathsf T}T$ is scalar; the map is a similarity or is constant.

For an affine infinitesimal velocity field with linear part $A$, replace $T^{\mathsf T}T$ by the symmetric part of $A$. The first derivative of a squared length is twice the associated quadratic form on its displacement. Preserving equalities to first order forces that symmetric part to be scalar, so the velocity is an infinitesimal similarity (translation, rotation and uniform scaling).

The size threshold is sharp. The four points $(0,0),(0,2),(1,1),(1,3)$ form a nonrectangular parallelogram and a crescent. The three absolute displacement pairs $(0,2),(1,1),(1,3)$ occur two, three and one times respectively. Horizontal stretching preserves the equality pattern for stretches sufficiently close to one.

## Arbitrary velocities: an exact check and the gap

For the Palásti eight-point example, the companion script differentiates every within-class squared-length equality against one representative per class. It uses rational coordinates and the metric $3x^2+y^2$, equivalent to the Euclidean example up to scaling. The resulting $21$ by $16$ Jacobian has exact rank $12$, so at that example the full space of infinitesimal velocities is exactly the four-dimensional space of similarities. This calculation is not used in the affine theorem.

An unresolved route is to force affine behavior for every infinitesimal flex of a sufficiently large hypothetical crescent. The affine theorem alone only rules out a particular type of motion; even a theorem of full infinitesimal rigidity would still leave isolated configurations.
