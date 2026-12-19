# Random hub booking with no hub-free BEC columns

**Scope:** Exact-product host theorem for arbitrary balanced-cap sources. Full pieces may have complete hub–hub interactions, and every column may be touched by an outside hub. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Statement

Use the [prebooked-hub setup](bec-prebooked-hub-interactions.md) with a=b, m=b+1, r full pieces, h hubs per piece at most, K=ceil(4rW), h=o(t), Krh=o(b), and whole pair edge bound Lm. Retain the lower bound |U|≥c m for each query of light vertices, and the total cross-degree bound D on light positions. Change the query interface assumption:
- Between U and the light vertices of any other piece, require maximum degree at most k on both sides and total at most L'|U|.
- Hubs in each other piece may also meet U with at most |U|/64 edges in total, and at most B edges per hub. Require b/(B log n) tending to infinity.

Put eta=e^(-8L') (t/(4m))^(2L'). Retain t≥4k, k≤m/8 and require eta² b/(k L' log n) tending to infinity, k L r² K=o(eta b), and D+r=o(eta b), as in the preceding prebooking theorem with this value of eta. Then the same exact-product host conclusion holds. There can be no globally hub-free column at all.

## Randomize within the greedy hub booking

Choose mutually nonextreme light source classes. A source label is suitable if it has at most K neighbors into any other chosen class, and at most one quarter of each class is unsuitable. Book the hub positions in fixed order, uniformly among the currently eligible labels. As before, legality against already booked hubs excludes at most Krh, and current-class usage at most h; hence every eligible set has size at least m/2, for all sufficiently large b and every history. All hub–hub placements are therefore legal.

Fix any original source row x and a query U in its own piece. For a hub slot u outside that piece give it weight equal to its target degree into U, at most B. Its contribution is that weight if the chosen label is adjacent to x, and zero otherwise. At a slot in piece j the conditional chance of adjacency is at most 2pⱼ, where pⱼ is the original fraction of x's neighbors in that full class. This uses only uniform choice from an eligible set of size at least m/2, not independence. The sum of weights in each outside piece is at most |U|/64, so the sum of the conditional expectation bounds for the whole weighted incidence count X is at most |U|/32, using sum pⱼ≤1.

For an increment Y in [0,B], apply exp(Y/B)≤1+(e−1)Y/B and iterate conditional expectations. It follows that
~~~math
 \mathbb P(X\ge |U|/4)
 \le \exp\left(-\bigl(1/4-(e-1)/32\bigr)|U|/B\right).
~~~
The right side is exp(−Ω(b/B)). Union bound fixes a common hub booking such that each original row x in every piece has at least 3|U|/4 columns in its query legal against all hubs. Call this row-dependent subset U_x. It is chosen before any light-position permutations. No claim of uniformity of the hub labels themselves is needed.

## Light placements and repair

Given the hub booking, independently assign the remaining source labels by uniform bijections to the light positions. Inside U_x the average light-to-column degree from any other piece is at most (4/3)L'≤2L'. The hypergeometric and convexity estimate of the [preceding theorem](bec-prebooked-hub-interactions.md) therefore guarantees at least eta |U_x| expected columns legal from the light placements, all of them already legal against the hubs. The exposure argument is unchanged: the slot weights into U_x sum to at most 2L'|U_x| per pool, their squares to at most 2kL'|U_x|, and increments are at most 2k. Freedman's bound and the union bound give at least eta |U_x|/2 legal positions simultaneously except with probability o(1).

All booked hub labels are suitable, so the same conditional initial conflict estimate holds for the light permutations: expected conflicts are at most 3Lr²K, and a count at most 12Lr²K can be imposed along with all row-reserve bounds. Every conflict has a light endpoint. Repairs move only light slots and can therefore spoil at most k query positions per changed outside slot; the hub-legal part never changes. The conditions leave a surviving reserve Ω(eta b) and enough legal helpers, exactly as in the light-endpoint two-slot proof. Complete the prepack after maximal augmentation and apply the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md).

## Balanced equality with every vertex meeting outside hubs

Take even a=b, n=b²+2b, r=floor(b^(1/12)), t=floor(b^(4/5)), h=floor(b^(2/5)), d=floor(b/4), and B=ceil(b^(3/4)). In each full piece take h hubs and a landing set of d light vertices, and let U be the remaining light positions. Between each pair put all hub–hub edges and a perfect matching on the two light sets. In each direction choose a distinct hub for that other piece and link it to the entire landing set there. Thus the full interface has a linear-degree star in each direction.

Partition each U into 128 sets of sizes differing by at most one. Assign these sets to the 128 preceding pieces in cyclic order, which is possible for large b. Cover each set entirely with disjoint stars of size at most B from distinct hubs of its corresponding outside piece. In any given source piece, use mutually distinct centers for all 128 such assignments and do not reuse its original landing-star hubs. The number of additional centers required is O(b/B)+128, less than h−(r−1) for large b. Every query column now has exactly one additional outside hub neighbor. The bound per outside piece is ceil(|U|/128)≤|U|/64, and a hub sends at most B edges into any query. Landing vertices already have outside hub neighbors, and hub vertices meet the other hub sets. Hence no target column is globally hub-free.

The light-to-query interfaces contain only matching edges, so k=L'=1, whereas the complete interfaces each have at most 3m edges, so L=3. Total light outside degree is at most 2(r−1)+1. We have W of order b^(1/10), K of order b^(1/12+1/10), and eta of order b^(-2/5). All asymptotic hypotheses hold, including Krh=o(b), the repair budget and b/(B log n) tending to infinity.

Start inside each piece with K_(b+1) minus a 4r-regular circulant. For each hub also delete its outside degree many edges to own light vertices, avoiding already deleted edges, possible since even the largest outside degree is at most d+O(rh+B) and is below b/2 for large b. Each hub's resulting exceptional degree is b−4r. Light vertices lose at most h such edges and have outside degree at most 2r−1, so their degree deficit is between zero and 4r+h. Attach each exceptional vertex to exactly its deficit many core vertices using shifted injections. Every exceptional vertex then attains degree b, while the cut maximum is 4r+h=o(b). The regular core circulant of degree the largest even integer at most b−4r−h gives the usual high degrees, sparse neighborhoods and centered norm. Exceptional order O(rb) is o(n/log⁶ n), so the same degree-centered discrepancy estimate applies. An a-regular source attains degree product n+1, and all capped sources pack against the target.

## Audit

The hub tail is a conditional exponential-moment argument over eligible-set histories. It does not treat the greedy choices as independent. Legality against hubs is fixed before analyzing random light positions. Row-dependent query subsets are safe because the light-to-query maximum degree controls changes into all their subsets. The proof retains sampling and host hypotheses; it is not an unrestricted result or a priority claim.
