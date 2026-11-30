# Bichromatic quadrilaterals and reflection energy

Partial result for the [Erdős–Davies conjecture (#657)](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This direction does not use angular grids or a near-floor hypothesis.

**Theorem.** In any isosceles-free planar set A of n points the number of ordered quadruples of distinct points (a,b,c,d) with |ab|=|cd| and |bc|=|da| is o(n³), uniformly as n tends to infinity. Equivalently, the number of four-point subsets spanning at most four lengths is o(n³). The hypothesis does not bound the total number of distances.

## 1. Reflection energy with no line/circle cap

For a line L, let B_L(A) count ordered pairs of distinct points of A reflected to one another about L. We prove that the sum of B_L(A)² over L is o(n³). The previous [plane estimate](motion-planes.md) obtained this when every line or circle already had o(n) points, by citing [Lund–Petridis, Theorem 2](https://arxiv.org/abs/1810.00765). We use the same theorem on a remainder and treat the heavy curves separately.

Work along an arbitrary sequence of n-point sets with n tending to infinity. Greedily remove the points on a most populated line or circle, each time using the current remainder. Write S_i for each disjoint removed set, C_i for its curve, and R_k for the remainder after k removals. Empty sets at the end are allowed. Passing to a diagonal subsequence, suppose the ratios |S_i|/n converge to α_i for every fixed i. The α_i decrease and sum to at most one. Hence k α_(k+1) tends to zero: for instance half of the first k terms at indices at least k/2 dominate α_(k+1), and that tail sum tends to zero. Fix k for the moment. Every line or circle meets R_k in at most M_k=|S_(k+1)| points. Distinct nonempty removed pieces of size greater than two have distinct curves; for all terms involving small pieces one can simply use that any axis matches at most two points from such a piece. Equivalently the nonempty curves can be chosen distinct, since a previously used curve has no points in the remainder.

Partition B_L into four disjoint match counts:

1. **Remainder to remainder.** Lund–Petridis gives energy O(M_k n² + n^(5/2) sqrt(log n)). Their bisector count is exactly the sum of squares of the present ordered nonfixed match counts.
2. **Between the remainder and a removed piece, in either order.** For fixed L and i, the reflection of C_i is a line or circle, so it contains at most M_k points of R_k. The per-axis count for this whole category is bounded by 2k M_k. Its sum over axes is at most n², since an ordered pair of distinct points determines its bisector. Energy is at most 2k M_k n².
3. **Between two removed pieces on curves not mapped to one another by the reflection.** Distinct lines or circles intersect at at most two points. Thus each ordered pair of curve indices supplies at most two matches per axis in this category. Its energy is at most 2k²n², using again the sum bound n².
4. **Between removed pieces on curves mapped to one another.** For two distinct lines at most two axes map one to the other (angle bisectors for intersecting lines, midpoint line for parallel lines). For two distinct circles there is at most one (the center bisector, and only for equal radii). A line cannot map to a circle. Each distinct ordered pair of curve indices therefore contributes energy at most 2n². For the same curve, a line reflection preserving a line either fixes its points or acts there as x↦s−x. A reflection preserving a circle acts on its angular group as x↦s−x. The same-curve squared sum is therefore at most the sum-energy of S_i on its line or angular circle, which equals its difference-energy. That energy is o(n³) by the [progression-free estimates](README.md), uniformly even for small S_i: if the piece size tends to infinity use the estimate in that size, otherwise use the trivial bounded estimate. Sum the squared counts across the at most k² curve pairs by Cauchy–Schwarz, with k fixed. This whole category has energy o(n³).

The squared sum of the entire count is at most four times the sum of the category energies. Along the chosen subsequence its ratio to n³ has limsup at most a universal constant times (1+k)α_(k+1). Send k to infinity. This proves uniform o(n³): any contrary sequence with energy at least εn³ would survive the diagonal subsequence and violate the bound.

## 2. Opposite equal sides force a common involution

Take a,b,c,d as in the theorem and put r=|ab|, s=|bc|. The possible locations of d are intersections of the circles with centers a,c and radii s,r, respectively. Reflection of b through the perpendicular bisector of ac and central inversion of b about (a+c)/2 both satisfy these equations. They are precisely the possible positions: the two images differ by reflection about the line ac; if they coincide the circles are tangent and there is only one intersection. Each of those two isometries also swaps a and c.

For an axis L or an inversion center z, the number of quadruples choosing two ordered nonfixed matches of that involution is bounded by the square of its ordered match count. Summation for reflections is o(n³) by Section 1. For central inversions the match count at z is at most the number of ordered pairs (a,c) with a+c=2z. Its squared sum is bounded by the ordinary planar additive energy of A, again [o(n³)](README.md) since isosceles-freeness forbids three-term progressions. This proves the first statement. For the second, each repeated length on four vertices occurs exactly twice and is supported on a disjoint-edge matching. If there are at most four lengths, at least two such lengths repeat, and the union of their matchings is an alternating four-cycle. Conversely, opposite-side equalities on a four-cycle leave at most four distances on its vertices.

## 3. Why scarcity alone does not give the conjecture

The estimate is much stronger than saying a random four vertices do not exhibit the pattern: its natural maximal scale is n³ because the coloring is proper. But even zero such four-cycles does not independently force superlinear colors. For an odd prime p, label the vertices by Z/pZ and color an unordered edge xy by x+y. This is a proper p-coloring in which no alternating bichromatic four-cycle exists. In fact the equations a+b=c+d and b+c=d+a imply 2(a−c)=0, so a=c. A proof of #657 from four-cycle scarcity alone would therefore need another specifically Euclidean constraint. One candidate is to exclude broad classes of approximate group models for the edge colors, rather than only difference labels.

The [exact checker](verify_bichromatic_quadrilaterals.py) tests the two-involution geometry on scalene finite inventories and checks the cyclic coloring obstruction. It is not used for the asymptotic estimate.

## 4. The motion-plane bound no longer needs a linear palette

The reflection-energy proof also applies to P=A∪s⁻¹A for an arbitrary isometry s, uniformly in s. The only special property used for a heavy curve C was that the line or angular additive energy of P∩C is o(n³), where n=|A|. Split P∩C into two disjoint subsets inherited from A and s⁻¹A. Each has that energy by the progression-free argument. Any mixed difference representation can be controlled by Cauchy–Schwarz: in an abelian group, the squared sum of representations of differences from U to V equals the inner product of the separate difference-count functions of U and V, hence is at most the geometric mean of their energies. Adding the four difference-count functions and squaring proves the same o(n³) bound for the union on C. This is uniform, so the greedy argument applies to sequences with unrelated isometries s.

Now take any nonhorizontal motion plane, using the reflection coset representation in the [motion-plane proof](motion-planes.md). Besides its nonfixed match count bounded by B_L(P), an associated reflection has at most F_L fixed-point matches, where F_L=|P∩L|. The fixed-point suffix contributes at most the sum of F_L(F_L−1), which is at most |P|(|P|−1) over the axes because an ordered pair of distinct points defines its line. For the cross term, write F_L≤1+max(F_L−1,0). Then
~~~text
sum_L B_L F_L
≤ |P|² + (sum_L B_L²)^(1/2) (sum_L F_L(F_L−1))^(1/2)
= o(n³).
~~~
Indeed the second summand is at most o(n^(5/2)). Thus the total segment-pair energy on any one nonhorizontal motion plane is o(n³), without any bound on Δ. The previously proved fixed-angle estimate covers horizontal planes, also without a bound on Δ. This does not sum over a number of planes that grows with n.
