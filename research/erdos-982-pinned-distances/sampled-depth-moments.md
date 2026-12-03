# Summing depth constraints using random subsamples

**Erdős dot 1, partial research for [#982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** No reservation or full resolution. The [signed-depth barrier](signed-depth-barrier.md) shows why an independent balance at each positive depth is false. This checkpoint derives actual coupled rank inequalities and gives an explicit limit on what they can prove without further geometry.

For each positive pinned class write r for its size and k for the number of sites strictly farther from its pin. Let W_k be the sum of the class sizes r at that exterior depth, over all pins. Thus absent depths contribute zero, not singleton credit.

## 1. Uniform sampling gives all-depth inequalities

For any strictly convex n-point set and 0≤z≤1,

    ∑_k W_k z^k ≤ 2n(1+z+⋯+z^(n−2)).                       (1)

Keep points independently with probability θ=1−z. In any sampled polygon with at least two vertices, the total number of directed farthest neighbors (all ties counted) is at most twice its size, by the [cyclic monotonicity argument](signed-depth-barrier.md#1-at-depth-zero-singleton-credit-always-pays-the-farthest-excess). That argument also holds for two vertices, or one can check those directly. A pin contributes one directed pair to a sampled destination exactly if both survive and all strictly farther sites are omitted. The expectation of the total is therefore θ²∑W_k z^k. The upper bound can subtract the samples of size one, which have no directed pairs: its expectation is 2[nθ−nθz^(n−1)]. Divide by θ² and cancel to obtain (1), with limits included. This retains correlations between depths in the sense that a deeply tied class is discounted by its exact probability of becoming the farthest in a subsample. It does not turn this weighted total into a bound on the unweighted count of classes.

With arbitrary independent retention probabilities θ_p, the identical proof gives the necessary inequality

    ∑_(p≠q) θ_p θ_q ∏_{w: |p−w|>|p−q|}(1−θ_w)
      ≤ 2 ∑_p θ_p [1−∏_(w≠p)(1−θ_w)].

Uniform sampling is only one specialization. In particular the nonuniform inequality includes all deterministic subsets; the countermodel in §3 is not asserted to satisfy it.

## 2. A localized version on disjoint arcs

Let A and B be disjoint nonempty consecutive blocks of planar polygon vertices, with sizes a,b. For each p in A consider only distances to B, and define W^B_k using larger distances inside B. Then

    ∑_k W^B_k z^k ≤ (a−1)(1+z+⋯+z^(b−1)) + b.             (2)

The analogous inequality holds for *interior* depth (count strictly smaller distances inside B instead). In fact the farthest index intervals for pins in A, measured in B's order, are ordered and have pairwise disjoint interiors, by the same strict crossing swap. For the nearest index intervals the order is reversed: if the chosen edges cross, swapping to the noncrossing pair strictly reduces their sum, contrary to both choices being minimum. At most a+b−1 minimum or maximum entries can therefore be marked in total (count each row's interval length plus one, then sum widths at most b−1).

Keep A unchanged and sample B with retention θ. The bound for the number of marked entries is (a−1)1_(sample nonempty)+size of the sample. The expected marked count itself equals θ∑W^B_k z^k, with the corresponding choice of exterior or interior depth, giving (2). This remains valid for lists of base sites on subarcs of B, not only the full geometric complement of A.

## 3. Rank statistics and the unordered bisector cap together still fall short

Here is an abstract diagnostic, **not a Euclidean configuration or a counterexample to #982**. There are finite metrics for which every pin sees fewer than floor(n/2) distances that nevertheless satisfy all of (1), every coefficient bound from the [circle-depth budget](circle-depth-budget.md), the unordered at-most-two-witness cap on a base pair, and the numerical total-isosceles upper bound used in the classical polygon argument.

Take n=4^t for t≥2 and use the additive group of the finite vector space F₄^t as points. Partition its nonzero vectors into one-dimensional F₄ subspaces with zero omitted, each a triple of directions. Keep exactly n/4 of these triples as distinct distance colors. Split every other triple into three singleton colors, with all singleton colors assigned larger numerical distances than all triple colors. For distinct x,y set their distance to the number assigned to the color of x−y, taking pairwise distinct color numbers strictly between 1 and 2. Symmetry holds in characteristic two, and the strict triangle inequality on distinct sites is automatic from the range.

Every pin has the identical ordered size profile:

    first s=n/4−1 singleton classes, then n/4 classes of size three.

It has exactly n/2−1 distances. The number of isosceles triangles counted with their apex is 3n²/4: each triple class gives three pairs. This is smaller than the unrestricted convex numerical upper bound in [Nivasch–Pach–Pinchasi–Zerbib](https://arxiv.org/abs/1207.1266), even though this metric is not convex Euclidean.

For each pair of distinct bases x,y, at most two pins are equidistant from them. A tie cannot be in a singleton color. In a triple color, write that one-dimensional subspace as H with zero included. If x−p and y−p are distinct members of H, then x−y∈H, which determines H uniquely; and there are exactly two choices of p in that affine H-coset other than x,y. Thus the unordered bisector cap is met.

For (1), the profile weights per pin are one at depths 0 through s−1, then three at depths s,s+3,…,n−4, zero at the other depths. Their prefix sums through depth K are at most 2(K+1): at a triple-class depth K the prefix sum is exactly K+3 and K≥s≥3; between triple starts the prefix sum is constant. Nonnegative prefix sums for the difference with constant weight two imply the polynomial inequality for 0≤z≤1 by summation by parts. Finally each triple class has a one-term contribution of 1 to the circle polynomial at its starting depth. There are n such contributions at each triple start k, and n≤(k+1)(n−k−2) for all these k. Indeed k lies between 3 and n−4; the concave product is minimized at an endpoint of that interval, where it is at least n for n≥16. Thus every circle-depth coefficient budget holds.

**What is missing geometrically.** Each triple color makes monochromatic complete quadrilaterals on the cosets of H: every pair of vertices of the coset has that color. In any cyclic order of those four points, take a pair consecutive within the four. The two other points are equal-distance witnesses on the same complementary arc, violating geometric alternation. The nonuniform subsample inequality also detects this four-point subset: all its farthest classes have size three. So neither the localized inequalities nor the true alternating-witness condition are superseded by this countermodel. The result rules out a proof from global uniform rank moments, circle-depth capacities, and unordered pair counts alone. It leaves a concrete task: exploit how the tied pairs interleave in particular arcs or subsets.

The direct Erdős Problems entry and discussion were unavailable in this check. See [Aggarwal–Kravets](https://doi.org/10.1016/0020-0190(89)90103-8) for the classical all-farthest-neighbors method. No conclusion about the validity of the full conjecture follows from the abstract metric.
