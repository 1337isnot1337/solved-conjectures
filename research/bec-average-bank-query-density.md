# Average bank query density replaces pointwise reverse multiplicity

**Scope:** An exact-product host theorem for arbitrary capped source, conditional on the attached-island core, cut and interface assumptions. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Query-density hypothesis

Use the [full-piece random-bank model](bec-reverse-multiplicity-zero-slack.md). Bank-to-piece forward maximum degree is at most k. There are no edges between banks. In each later piece V of order m=b+1, each bank misses at least s columns, with 1≤s≤b. For each V consider the query U=V and the queries U consisting of the columns missed by one particular bank. For every query U, assume each bank has at most L|U| edges into U, where L≥1; for a missed-footprint query the bank defining it automatically sends no edges into it. Require
~~~math
 \frac{e^{-8L}s}{kL\log n}\longrightarrow\infty.
~~~
As before the whole incoming edge bound at stage i is λᵢb, the total earlier degree of any fixed column is at most b/64, and q+p+sum ceil(32λᵢ)≤a/4 with max λᵢ=o(b). Assume Hᵢ=ceil(8λᵢ)≤e^(-4L)s/4 and at most e^(-4L)s/4 columns of piece i meet earlier later pieces. There is no separate per-bank reverse cap other than what follows from the total degree bound. Then the whole exceptional target has a legal prepack at full piece sizes.

## Legal columns from average incidence

Fix a source label x outside the full bank classes and a later piece V. Draw the independent padded uniform bank permutations. Put pⱼ=|N_H(x)∩Cⱼ|/m with sum pⱼ≤1. If a bank has pⱼ>1/2, let U be its missed footprint; otherwise use U=V. All banks still affecting U have pⱼ≤1/2. Write dⱼ(v) for the degree of column v in bank j. Since dⱼ(v)≤b/64, the probability that each of those dⱼ(v) slots is unmarked is at least exp(−4pⱼ dⱼ(v)), by the same hypergeometric conditional product as before. Independence over banks gives the legality lower bound
~~~math
 \mathbb P(v\text{ legal from banks})
 \ \ge\ \exp\left(-4\sum_j p_j d_j(v)\right).
~~~
The average over v in U of the sum in the exponent is at most L, by the query edge bounds and sum pⱼ≤1. Convexity of the exponential gives at least e^(-4L)|U| expected legal columns in the query. Thus high degree at a few columns does not force an exponential loss in their *maximum* degree.

For the marked-position exposure, a slot's weight t_v is its number of neighbors in U. In a bank the weights sum to at most L|U| and their squares to at most kL|U|. At every draw in the remaining banks at least m/2 slots remain, and the transposition coupling bounds the increment by 2k and its conditional variance by 4kL|U|/m. Over at most b draws the predictable variance is at most 4kL|U|. Apply the same [Freedman bound](https://gwern.net/doc/statistics/probability/1975-freedman.pdf#page=5): the probability that fewer than e^(-4L)|U|/2 columns are legal is at most exp(−e^(-8L)|U|/(64kL)). A union bound fixes a common bank history for all rows and pieces since |U|≥s. After the deterministic touched-set loss from prior later pieces, each hard row still has at least e^(-4L)s/4 choices. The previous online class selection, hard-row placement and one-neighbor column helpers now complete every full piece. Apply this after maximal source augmentation in the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md).

## Equality with polynomially large local reverse degree

Let even a=b, n=b²+2b, r=k=floor(b^(1/10)), q=p=r, s=ceil(k log² b), and d=z=floor(b^(1/3)). Take banks which are cliques of order b+1−rk. Each later piece has order b+1 and internal graph K_(b+1) minus a 2r(d+2)-regular circulant. For odd and even banks use two footprints missing disjoint sets of s vertices as in the earlier star construction. Partition each bank footprint into k-stars with distinct bank centers, except for one potentially shorter star. In the intersection of both footprints choose z spike columns. At each spike add d additional distinct neighbors from that bank, using a new bank vertex for each added edge within this bank-piece interface. Keep the same bank-center sets and extra-neighbor sets across later pieces. The bank has enough labels since its total used vertices are at most ceil((b+1−s)/k)+zd=o(b). The maximum forward degree remains k, and a full-star center attains degree (b−rk)+rk=b.

Each footprint now has some columns of reverse degree d+1 from that bank. On either missed-footprint query no added spike edges occur, so each other bank sends at most |U| edges there. On the full query a bank sends at most b+1+zd<2(b+1) edges, so L=2 works uniformly. Every column lies in at least one footprint, so there are no clean columns. Directly connect one designated spike from each later piece to all other designated spikes. Direct touches are confined to one position per piece. The total earlier degree of any column is O(r(d+1))=o(b) and the total incoming edge count is at most (r+2)b for large b, because rzd=o(b). Use λᵢ=r+2, so the contamination budget is O(r²)=o(b), and Hᵢ=O(r)=o(s). The quantitative query condition holds with L=2. The previous maximum-based reverse bound with ℓ≥d+1 fails its exponential condition by a polynomially growing exponent in the exponential term, regardless of order for this decomposition.

Attach every later vertex to h=rd+2r+1 core vertices by shifted injections; attach no bank vertices. Designated spikes attain degree b−2r(d+2)+r(d+1)+(r−1)+h=b. All other vertices respect cap b. The usual core circulant has degree the largest even integer at most b−h, centered norm O(sqrt(b log n)), and sparse neighborhoods. Here h=o(b) and the exceptional order O(rb) is o(n/log⁶ n), so the same upper-cut calculation yields normalized discrepancy o(log⁻² n). An a-regular source attains exact product n+1, and the result packs any capped source.

## Audit

The hypothesis must cover both the full query and every bank-missed query. Full-piece average density alone need not control a missed footprint. High-multiplicity columns are not deleted from the target; their contribution is included in the aggregate board count and the fixed-column total-degree cap for helpers. The result still needs large bank-missed queries and bounds on direct touched columns and total reverse degree. No priority claim is made.
