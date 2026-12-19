# Average link density in global zero-slack BEC repair

**Scope:** Exact-product host theorem for arbitrary balanced-cap source. Every pair of full exceptional pieces may have a sparse bipartite interface with polynomially high degree spikes. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Statement

In the [global repair setup](bec-global-switches-bounded-link-degree.md), let every pair of full pieces have bipartite maximum degree at most k on either side and at most Lm edges, for L≥1 and m=b+1. Use a=b, log n≪t≪b, T=ceil(sqrt(tm)), W=max(1,ceil(b/T)), 1≤k≤m/4, t≥2k and r=o(b/T). Define
~~~math
 \eta=e^{-4L}\left(\frac{t}{2m}\right)^L .
~~~
If
~~~math
 \frac{\eta^2 b}{kL\log n}\longrightarrow\infty,\qquad
 kLr^2W=o(\eta b),
~~~
then the r pieces admit a legal prepack. The new exponential factor uses average pair degree L rather than maximum degree k. The post-prepacking transfer gives exact-product packing on hosts satisfying its cut, core and interface hypotheses.

## Expectation by convexity, variance by marked or unmarked exposure

Choose light mutually nonextreme source classes as before and place them by independent uniform bijections. For a red edge between selected classes, the probability its images form a target edge is at most L/m, since the target interface has at most Lm edges. Therefore the expected conflict count is at most Lr²W/2; with probability at least 3/4 the count is at most 2Lr²W.

Fix an original row x and its own piece V. In each other class j let pⱼ be the fraction of source neighbors of x, and at each target column v let dⱼ(v) be the degree to that other piece. Any nondominant j has pⱼ≤1/2 and gives a legality factor at least exp(−4pⱼdⱼ(v)) by the [hypergeometric product estimate](bec-reverse-multiplicity-zero-slack.md). At most one class j* has pⱼ>1/2. It is not extreme, so has at least t nonneighbors of x. Querying its d_j*(v)≤k positions gives legality probability at least (t/(2m)) raised to d_j*(v), by t≥2k. If there is no dominant class, omit this last factor.

Independence over other classes multiplies these bounds. The mean over all columns of each dⱼ(v) is at most L, and sum pⱼ≤1. Jensen's inequality for the exponential gives expected legal count at least ηm: apply convexity to the full logarithmic lower bound, including the dominant factor if present. Hence large values of dⱼ(v) at a few columns need not directly reduce the reserve exponentially.

For the tail, expose the marked slots of each nondominant class. In the dominant class, if present, expose the *unmarked* slots instead; this still determines its legal contributions. Each exposure samples at most half a class's slots. The total number of samples is at most b: without a dominant class it is the total marked count, and with dominant red-degree d>m/2 it is at most (m−d)+(b−d)≤b. In each other class the slot weights t_v, its number of target neighbors in V, sum to at most Lm and have squared sum at most kLm. Coupling completions by interchanging two possible next slots gives variation at most t_v+t_w in the conditional expected legal count. Thus absolute martingale increments are at most 2k. Their conditional variance is at most twice the mean square weight over remaining slots, which is at most 4kL since at least m/2 slots remain. The total predictable variance is at most 4kLb.

[Freedman's bound](https://gwern.net/doc/statistics/probability/1975-freedman.pdf#page=5) gives at most exp(−η²b/(64kL)) probability of fewer than ηm/2 legal columns for x. Union bound over original rows fixes a single tentative placement with that reserve and at most 2Lr²W conflicts.

## Global repair and exact witness

At most 2Lr²W repairs, each modifying at most two positions, can remove at most 4kLr²W legal columns from an original row. This is o(η b), so the row reserve stays at least ηm/4. As in the previous proof, the candidates with at most one live neighbor in the set of legal-destination labels and none in its complement number at least b times half the reserve. Used labels and the source labels that conflict at the current bad position together cost at most rm+bk(r−1)=o(bηm). The same zero/one-neighbor helper and two-slot switch hence removes each conflict without creating a new one. This proves legal prepacking, also after maximal source augmentation in the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md).

For a witness let even a=b, n=b²+2b, L=2, k=floor(b^(1/4)), t=floor(b^(9/10)) and r=floor(b^(1/32)). Here T is of order b^(19/20), W of order b^(1/20), and η of order b^(-1/5). The two inequalities follow from η²b/k of order b^(7/20) and k r²W=o(b^(4/5)). In every full piece designate k−1 spike vertices. Between each pair put a perfect matching avoiding edges between their respective spike sets, then add all edges between those spike sets. Such a matching exists because the spike sets each have fewer than m/2 vertices; match each to different nonspike endpoints and complete the remaining matching. The bipartite interface has maximum degree k and at most m+(k−1)²≤2m edges. Every vertex is touched by every other piece, and each spike reaches cross-degree k to every other piece. The older maximum-based η bound is superpolynomially small here, so it does not certify this witness.

Give each piece the graph K_(b+1) minus a 2kr-regular circulant. Attach every exceptional vertex to h=k(r+1) core positions using shifted injections. Every spike then attains total degree b−2kr+k(r−1)+h=b; all other caps hold. The regular core circulant has degree the largest even integer at most b−h, with high degree, sparse neighborhoods and centered norm O(sqrt(b log n)). The interface h=o(b) and exceptional size O(rb)=o(n/log⁶ n) meet the transfer's centered upper-cut requirements as in the previous complete-quotient examples. A regular source attains degree product n+1; the packing claim holds for all capped sources.

## Audit

Exposure of unmarked slots is required in a dominant class to preserve the half-remaining variance bound. The same average edge bound enters the Jensen estimate, the initial conflict count and the squared-weight estimate; the maximum is still needed for repair loss and the martingale increment. The proof retains the exceptional decomposition and full core-transfer assumptions. No unrestricted or priority claim is made.
