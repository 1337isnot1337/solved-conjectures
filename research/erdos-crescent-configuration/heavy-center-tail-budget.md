# Heavy-center distances control the atomic tail

Partial result for [Erdős #217](https://www.erdosproblems.com/217), [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). Unlike the [unique-center-distance obstruction](unique-atomic-center-ranks.md), this constraint allows arbitrary repeated atom-to-atom distances.

**Proposition.** Let mu be a compactly supported planar weak limit of normalized crescents. Choose any finite set F of atoms, and let r be the mass outside F. Let D be the finite set of their interpoint distances, including zero. In the limiting unordered-pair distance law normalized by the square of the size, the mass outside D is at most 9r squared over two. If F contains two distinct atoms A and B with masses p_A and p_B, then
```math
\mu\{x:\ |x-A|\notin D\text{ or }|x-B|\notin D\}
\ \le\ \frac{9r^2}{2\min(p_A,p_B)}.
```
In particular a purely atomic law with at least two atoms has a tail mass after its K largest atoms at most a constant times exp of minus a positive constant times the square root of log K. If it is supported on a line, the tail bound improves to a negative power of K. No absolute constants in these decay statements are asserted.

## New distances fit only in the low-rank tail

Select disjoint shrinking vertex groups at the centers in F, with masses converging to the masses of those atoms in the original normalization. For any fixed positive separation from D, a color at least that far from D has no edge with both endpoints in those groups, for all sufficiently large sizes. Its edges are all incident to the remaining vertices. Summing degrees on those vertices gives at most three times their number, since each vertex has at most three neighbors at a given distance. Here discarded weak-limit exceptions, if any, are simply counted among these remaining vertices.

Take a weak limit of the joint law of distance and normalized rank, putting mass equal to the reciprocal of the square of the size on each edge. Its distance marginal is half the ordered-pair distance law, and its rank marginal has density u on the unit interval. Compactness and the bound above give support in ranks at most min(1,3r) for the restriction to distances outside D: use fixed neighborhoods at a positive distance from D, then exhaust the complement. The rank budget of that interval is at most 9r squared over two, proving the first assertion.

For the second assertion write E for the set of x whose distances to both anchors belong to D. Both anchors lie in E. For every point outside E, at least one of its pairings with the two anchors has distance outside D. All pairs in this comparison have exactly one endpoint outside E and one endpoint in the two anchors, so no unordered pair is double counted. The mass contributed to the distance complement is at least the mass outside E times the smaller anchor mass, which gives the bound.

## Iterating the finite radial reconstruction

Let R(K) be the mass outside the K largest atoms and take F to be those atoms, containing the two largest masses for K at least two. The set E is the intersection of two unions of circles with distinct centers and radii in D. Each pair of circles has at most two intersections, also allowing radius zero. Thus E has at most twice the square of the size of D many points, at most K to the fourth power. On a line one anchor alone gives at most twice the size of D minus one admissible points on the line, at most K squared; E is contained in that set. The largest atoms maximize the mass of any set with a prescribed number of points. It follows that, with C equal to 9 divided by twice the smaller of the two largest masses,
```math
R(K^4)\le C R(K)^2,\qquad
R(K^2)\le C R(K)^2\quad\text{in the line case}.
```
For finite support take the tail to be zero after the last atom. If the support is infinite, choose an integer K0 at least two with C R(K0) strictly below one. Iterating at K0 raised to the d-to-the-j power, for d equal to four or two, bounds the scaled tail by the initial scaled tail raised to two to the j. Monotonicity between these indices turns this into an exponential of minus a constant times (log K) to the power log base d of two, giving the two stated decay rates.

## Two dominant atoms

With F consisting of two anchors, E contains just those anchors and the two equilateral third vertices built on their segment. Thus all residual mass except at most a quadratic fraction, with the stated anchor-mass factor, must be on those equilateral points. On a line E has only the anchors: if the remaining mass is nonzero, it is at least two ninths of the smaller anchor mass. This applies even if the two-center distance repeats in the full limit.

The argument gives a concentration constraint, not finiteness of purely atomic support. Countably supported laws with sufficiently rapid decay are not excluded by the tail estimates alone.
