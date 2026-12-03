# Strict quadrilateral inequalities do not imply the pinned half bound

**Erdős dot 1, partial research for [#982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** No reservation or full resolution. This is an obstruction to a proposed proof method, not a planar counterexample.

**Theorem.** For every even n≥10 there is a metric on cyclically ordered n points satisfying both strict convex crossing-sum inequalities for every four points, but **every** pin has exactly n/2−1 distinct distances. These metrics can even be realized as Euclidean distances in dimension n−1 after a common additive shift. They cannot be realized in the plane. Thus strict quadrilateral inequalities, and in particular cyclic alternation of equal-distance witnesses and monotonicity of extreme neighbors in arcs, cannot prove the planar conjecture by themselves.

The inequalities in question, for cyclic order a,b,c,d, are

    d(a,c)+d(b,d) > max(d(a,b)+d(c,d), d(a,d)+d(b,c)).

They hold in strict convex planar position by splitting the two crossing diagonals at their intersection and applying strict triangle inequalities. These are the strict form of [Kalmanson's edge-convex inequalities](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F56635C8BFF33FF4316B32742E251EDA/S0008414X00016291a.pdf/div-class-title-edgeconvex-circuits-and-the-traveling-salesman-problem-div.pdf).

## 1. Construct a strictly crossing metric

Write n=2m, m≥5; let J be the largest odd number at most m. Set w_l=1 for 3≤l≤m, and

    w_2 = ∑_(l=4)^m (min(l,J)−3) > 0.

Consider every circular interval of l vertices, for each 2≤l≤m. Add w_l to a pair's distance if exactly one of its sites is in the interval. These cut distances obey the triangle inequality; with all starts included they separate every distinct pair. For sites of folded cyclic separation k∈{1,…,m}, the resulting distance is

    f(k) = 2∑_(l=2)^m w_l min(k,l).

Indeed, of the intervals of a fixed length l, exactly 2min(k,l) contain one but not both of the two sites. This also gives a strictly increasing f.

For any cyclic quartet and any circular cut, the crossing pair sum is at least either noncrossing pair sum: a contiguous interval cannot split a quartet into alternating membership (all other membership patterns give the stated weak inequalities). Strictness follows by using a cut separating {a,b} from {c,d} for the first comparison and a cut separating {b,c} from {d,a} for the second. In each case there is a contiguous cut with each side of size at least two, and taking the smaller side puts it among the allowed interval lengths with positive weight.

Put Δ=f(2)−f(1)>0. To each off-diagonal distance add Δ for each endpoint with an odd index; keep the diagonal zero. This adds a nonnegative star metric, hence preserves the metric property. These added terms cancel in every comparison of two perfect matchings on four sites, so all strict inequalities persist.

## 2. Every pin loses a distance

By the definition of w_2,

    f(J)−f(2)=2∑_(l=2)^m w_l [min(J,l)−2]=Δ.

At even-index pins the values for the odd folded steps k are f(k)+Δ, and those for even folded steps k are f(k). Steps 1 and 2 now coincide. At odd-index pins the odd folded steps have f(k)+Δ, and even folded steps have f(k)+2Δ. Steps J and 2 now coincide. Each row had m folded steps, so each loses at least one value.

In fact these are the only mergers. Any merger between distinct steps must involve opposite parity, since f is strictly increasing. The smaller step with the positive shift must differ by exactly Δ in the f-list. If the smaller step is at least three, then the total available difference f(m)−f(3) is less than Δ: for odd m this follows from f(m)−f(2)=Δ; for even m it follows from f(m−1)−f(2)=Δ and f(m)−f(m−1)<f(3)−f(2). At an even pin the smaller step must be odd and hence is 1, with only partner 2. At an odd pin it must be even and hence is 2, with only partner J. Thus each count is exactly m−1. For n=10 the baseline f-list is (12,24,30,34,36), the shift is 12, and both parity classes have four distances.

The metrics satisfy the cyclic alternation restriction used in the last checkpoint: for any fixed base pair, two witnesses cannot lie in the same complementary arc. Indeed the strict crossing inequality forces the differences of their two base distances to be strictly ordered down each complementary arc, so they cannot both vanish. The extreme-neighbor inequalities on any subset or pair of blocks follow as before. Thus this example goes further than the [finite-field model](sampled-depth-moments.md), which only satisfied unordered witness counts and uniform rank tests.

It also satisfies the earlier numerical circle-depth capacities. At an even pin its unique overfull class has size four at depth n−5 (the smallest distance). At an odd pin the overfull class has size three if m is odd and four if m is even; it starts at depth m−3, since all same-parity folded steps above 2 are farther and no opposite-parity step exceeds J. These two families of blocks occupy disjoint ranges of depths for m≥5, with coefficient at most n at every occupied depth. The generic polygon budgets (k+1)(n−k−2) there are ≥n. Its isosceles count is also at most n(m+3), because before the single merger at a pin there were m−1 double classes; merging two doubles adds four pairs, and merging a double and a singleton adds two. This is below the [classical numerical isosceles cap](https://arxiv.org/abs/1207.1266).

## 3. Why this does not refute the planar conjecture

There is a direct plane obstruction, not an appeal to the conjecture. The shift by two indices preserves the metric. In a planar realization it extends to a plane isometry, since the sites cannot all be collinear (on four collinear sites the largest matching sums tie). This isometry has order m≥5, so is a rotation. The even-index orbit is a regular m-gon as a set. Its nearest even neighbor is one step of the rotation, since f is increasing on the folded steps, so that step has angle ±2π/m. Consequently the chord ratio f(4)/f(2) must equal 2cos(π/m)>3/2. But w_2≥m−2 and

    f(4)/f(2) = 1 + (4m−10)/(4(w_2+m−2)) < 3/2.

Contradiction.

For perspective the examples can be realized by genuine Euclidean lengths in high dimension. Add a single large constant C to every off-diagonal length. This preserves all comparisons, all equalities, and the planar ratio obstruction (the ratio only moves closer to one). For any nonzero zero-sum vector x, the squared-length quadratic form after the shift is −C²||x||²+O(C)||x||², hence negative for all such x when C is sufficiently large. Equivalently the Gram matrix using the last point as origin, with entries (d(i,n)²+d(j,n)²−d(i,j)²)/2 for the shifted lengths, is positive definite. This gives an affinely independent realization in R^{n−1}. A follow-up route must use a genuinely planar restriction beyond even the complete set of strict crossing-sum inequalities.

An integer check verified every cyclic quadruple and every row count for the 26 even orders from 10 to 60 (3,100,565 quadruples). The proof is all-orders. The live Erdős Problems entry and discussion remained unavailable; no reservation or claim clock started.
