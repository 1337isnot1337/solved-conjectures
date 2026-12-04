# Two fixed offsets force circular pieces

**Erdős dot 1. Partial research for [Erdős #982](https://www.erdosproblems.com/latex/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** No reservation or full solution.

Let p_0,…,p_(n−1) be listed counterclockwise in strict convex position. Choose any integer s with 1≤s<n/2, and interpret indices modulo n. Call i defective if either of the following two equalities fails:

    |p_i−p_(i−s)|  = |p_i−p_(i+s)|
    |p_i−p_(i−2s)| = |p_i−p_(i+2s)|.

Let D be the number of defective indices and g=gcd(n,s). The sites are covered by at most **2g+2D+ceil(D/3)** circles. The statement permits a step-s walk to wind around the hull more than once. If D=0 and g=1 the cover uses at most two concentric circles. For s=1 with n odd and D=0, the polygon is regular.

Combined with the [growing circle-cover result](https://github.com/1337isnot1337/solved-conjectures/commit/19af2b6cbdfa03570872159377ec1d904fefbc26), this says that any sufficiently large counterexample to #982 must have g+D>c n^(1/8) for **every** choice of stride, for some absolute c>0. For prime n this is a simultaneous restriction at all (n−1)/2 strides. This is a necessary condition on a putative counterexample; there is no argument here that general pins have these ties.

## Proof

The step-s permutation splits the indices into g cycles. Say the vertices along part of one such cycle are q_a,…,q_b, with all those vertices nondefective. A whole good cycle can be cut anywhere to form such a run. The edges inside this run have a common length by the first tie. For t in [a+1,b−1], let τ_t denote the oriented turn from q_t−q_(t−1) to q_(t+1)−q_t. Because 2s<n, each triple in the walk is in cyclic order, so strict convexity gives τ_t in (0,π). This is true even across index wraparound, since it is a local triple statement.

For a+2≤k≤b−2, the second tie at q_k equates the diagonals q_(k−2)q_k and q_kq_(k+2). A diagonal of two equal-length edges with turn τ has length 2ℓ cos(τ/2), strictly decreasing on (0,π). Therefore τ_(k−1)=τ_(k+1). All the available turns in this run alternate between two values. Write the run in complex coordinates and put E_t=q_(t+1)−q_t. Then E_(t+2)=λE_t wherever both edges exist, with λ=exp(i(α+β))≠1 for alternating turns α,β. If there are at most three vertices take any circle through the run, so we may assume both α and β occur. The two-step chord vectors satisfy

    q_(t+4)−q_(t+2) = λ(q_(t+2)−q_t)

whenever these vertices exist. Thus each parity subsequence in the run is on a circle: for its first vertex z and first displacement v, its center is z+v/(1−λ), since its j-th displacement is λ^j v. If there is just one point in a subsequence, a circle through that point suffices. Both centers coincide for a run of at least four vertices: set its first three edges to e, f, λe. The parity centers are z+(e+f)/(1−λ) and z+e+(f+λe)/(1−λ), which are equal. 

There are at most g whole good cycles. In the cycles with defects, there are at most D maximal nonempty good runs altogether, one after each defect at most. Cover these runs by at most two circles each. Group the D omitted points in triples, plus a last singleton or pair if needed, using one circle per group (strict convex position makes each triple noncollinear). This proves the cover bound. In the odd n, step-one, no-defect case, the same comparison at every cyclic position forces τ_(t+2)=τ_t and hence constant turn. Together with equal sides this makes the original convex polygon regular.

## What this rules out, and what it does not

The [strict crossing comparison models](strict-kalmanson-barrier.md) and [turn-budget models](angular-ear-barrier.md) have D=0 at every stride: folded separation and endpoint parity are the same in either direction. This theorem identifies a rigidity consequence of their tie data which is not available for abstract metrics. Using the result on an arbitrary counterexample would require finding a low-defect stride, or enough similar local equalities with variable offsets to obtain circular pieces by another mechanism. A small pinned distance count specifies neither the offsets nor how ties at different pins align, so it does not imply that premise by itself.

No new claim was posted. The indexed problem statement was available, but the live discussion URL still failed direct access.
