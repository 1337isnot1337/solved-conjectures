# Congruent-triangle dispersion at every popular base length

Partial result for the [Erdős–Davies conjecture (#657)](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). No angular-grid, linear-palette, or near-first-moment assumption is used.

For an isosceles-free planar set A of size n, fix a represented positive distance r. Let k_r count ordered segments of length r. For two positive lengths u,v, let M_r(u,v) count ordered triples of distinct points (a,b,x) with |a−b|=r, |a−x|=u, |b−x|=v. Set Q=sum over d of k_d²; this is the exact ordered distance energy.

**Proposition.** Uniformly whenever k_r tends to infinity,
~~~text
sum_(u,v) M_r(u,v)^2 = o(k_r^(3/2) sqrt(Q)).
~~~
In particular it is o(n³) for every sequence of bases with k_r=Ω(n). For those bases, no family of O(n) ordered pairs of other side lengths accounts for a positive fraction of the ordered triangles. This is an exact side-length assertion, not a statement about approximate congruence.

## Orientation and the mixed group energy

For either orientation, let R_r(g) be the number of ordered r-segments mapped by the isometry g to ordered r-segments in A. For the direct motions the [single-distance argument](very-rich-motions.md#a-single-distance) proves that the squared sum of R_r is o(k_r³), uniformly. To cover reversing motions too, let B be the set of direct motions taking a fixed ordered segment to each ordered r-segment; choose j to be reflection in the line of the reference segment, fixing both endpoints. Every reversing motion taking the segment associated to v to the segment associated to u is uniquely u j v⁻¹, with u,v∈B. Thus R_r for reversing motions is the difference representation of the two sets B and Bj in the full isometry group.

For any finite sets X,Y in a group, the squared sum of representation counts for xy⁻¹ equals
~~~text
sum_h r_(X⁻¹X)(h) r_(Y⁻¹Y)(h),
~~~
because x_1 y_1⁻¹=x_2 y_2⁻¹ if and only if x_2⁻¹x_1=y_2⁻¹y_1. Cauchy–Schwarz bounds this by the geometric mean of the self-difference energies; the left and right self-difference energies agree by the same quadruple identity. Right multiplication by j conjugates the left differences, so the two energies here are equal to the direct-motion single-distance energy. The squared sum for reversing motions is therefore also o(k_r³).

## Energy of the shared side-length pairs

Write m(g)=|A∩g⁻¹(A)|. Every ordered pair of equal directed segments is matched by exactly one direct and exactly one reversing motion. Equivalently, summing m(g)(m(g)−1) over motions with at least two matches gives 2Q. Each summand in the left side of the proposition counts a pair of ordered triangles with the same triple of lengths. Such triangles are congruent by the side-side-side criterion, including collinear triples: there is at least one plane isometry matching their labeled vertices. Hence this count is bounded above by
~~~text
sum_g R_r(g) (m(g)−2).
~~~
The inequality, rather than equality, is needed for collinear triples, which can be matched by both orientations. Restrict to g with positive R_r; on that set (m(g)−2)²≤m(g)(m(g)−1). Apply Cauchy–Schwarz with the preceding mixed-energy bound. This proves the proposition.

Summing over r gives o(n⁴) congruent ordered triangle pairs, without assuming a linear palette. Indeed for any fixed large threshold K, the large classes contribute at most ε(K) sqrt(Q) sum_r k_r^(3/2) with ε(K)→0, and sum_r k_r^(3/2)≤sqrt(n)n(n−1). Below K the same Cauchy–Schwarz argument with the trivial energy bound gives a contribution O(sqrt(Q) sqrt(K)n²)=O_K(n^(7/2)). First send n and then K to infinity, using Q≤n³. The number of distinct ordered triangle side-length triples is consequently ω(n²). This alone does not make the one-distance palette superlinear.

## Consequences for overlapping pinned palettes

Every base r yields exactly k_r(n−2) ordered triangles. Since the directed edge count in each distance class is at most n, Q≤n³ by the matching property. Thus the number of distinct side-length pairs (u,v) above is ω(sqrt(k_r n)) uniformly for k_r tending to infinity, by Cauchy–Schwarz. More generally for any subfamily F of candidate pairs, its covered triangle count is at most sqrt(|F| times the squared sum of M_r), so any O(n) choices cover o(n²) triangles when the base is popular.

In a hypothetical Δ≤Cn counterexample, call a length r popular when k_r≥δn, for fixed δ>0. For each popular r, choose any fixed number B of candidate second-anchor labels v for each first-anchor label u. There are at most BΔ=O(n) such choices over all u, so at each popular base these choices succeed on only a vanishing fraction of triangles. In particular, write
~~~text
L_r(u) = number of positive palette labels v with |u−v|≤r≤u+v and v≠u.
~~~
For any fixed B, at most o(1) of the triangles based at that popular r have L_r(u)≤B. This follows by listing all those candidates: triangle inequalities are necessary and u=v would be isosceles. Thus a rich short length must coexist with many other labels clustered at its own length scale, for most adjacent edge occurrences.

Two distinct pins can still share many individual distance labels. The result says that their synchronized assignments cannot be compressed into a bounded list of possible second distance labels per first label along a popular base. It does not yet force such compression from a general linear palette. Without control of microscopic length gaps, the triangle inequalities can allow many different v, even if the normalized point sets have a simple weak limit.

The [supporting checker](verify_popular_base_triangles.py) tests the orientation split, the mixed energy identity, and the count for collinear triples using exact small inventories.

**Related work checked.** The November 2026 preprint [Erdős Distance Results for k-Degenerate Graphs with m Edges](https://arxiv.org/abs/2611.32669) bounds the number of edge-length vectors on general graphs by pinned-star entropy. Its anchored stars hold fixed the same list of centers for both configurations. Here the base edge is fixed only in length and the two anchor pairs may have disjoint endpoints; the mixed isometry correlation is the point of the estimate. The current [#657 entry](https://www.erdosproblems.com/657) and the [specialist status page](https://erdosproblems.ai/wiki/problems/distance_problems/E0657) treat the full one-distance question, not just configurations with several edge labels.
