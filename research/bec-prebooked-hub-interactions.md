# Prebooking dense hub interactions before global BEC repair

**Scope:** Exact-product host result for arbitrary balanced-cap sources. The exceptional pieces are full. Their high-degree hubs may have a complete bipartite graph to the hubs in every other piece. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Statement

Keep a=b, m=b+1, r full exceptional pieces, and log n≪t≪b, T=ceil(sqrt(tm)), W=max(1,ceil(b/T)), r=o(b/T) from the [global source-class selection](bec-global-switches-complete-matching-quotients.md). Set K=ceil(4rW). In each piece designate at most h hubs, and call the remaining positions light. Unlike the [light-endpoint theorem](bec-light-endpoint-global-repairs.md), allow arbitrary hub–hub cross-edges. Assume h=o(t), Krh=o(b), and:
- Every light vertex has at most D cross-piece neighbors.
- Each complete piece-to-piece interface has at most Lm edges.
- Each piece has a query U of at least c m light positions, for fixed c>0, with no edges to any outside hub. Between U and each other piece the maximum degree is at most k on both sides and the edge count is at most L'|U|.

Here L,L'≥1, 1≤k≤m/8 and t≥4k. Put eta=e^(-4L') (t/(4m))^(L'). Assume
~~~math
 \frac{\eta^2 b}{kL'\log n}\longrightarrow\infty,\qquad
 kLr^2K=o(\eta b),\qquad D+r=o(\eta b).
~~~
Then the exceptional pieces admit a legal prepack with no size slack. The attached-island transfer gives full exact-product packing under its usual cut, core and interface hypotheses.

## Assign the hubs before sampling the light positions

Choose the r source classes with no extreme relations and all cross-edge counts at most Wm. A label of one class is suitable for a hub if it has at most K source neighbors in each other selected class. For a fixed class, summing its source edges into the other chosen classes shows that at most rWm/K≤m/4 labels fail at least one of these conditions.

Assign each hub a suitable unused label from its class, greedily over all pieces. The earlier neighboring hubs veto at most Krh labels: each of at most rh fixed hub labels is suitable, hence has at most K neighbors in the current class. Previously used labels within the current class cost at most h. These losses are o(b), so a suitable choice always remains. All cross-edges whose endpoints are both hubs are now legal, even if the cross-hub subgraph is complete.

Independently in each piece, uniformly permute its remaining class labels onto its light positions. The remaining pool sizes are at least m−h. For each target edge joining a hub to a light position the conflict probability is at most K/(m−h)≤2K/m. There are at most Lm r²/2 such edges. For a pair of pieces the expected number of conflicts between their light positions is at most Wm times Lm/(m−h)²≤4LW, by counting red edges between the remaining classes. Thus total expected conflicts are at most 3Lr²K. Markov gives at most 12Lr²K with probability at least 3/4. No hub–hub conflicts contribute.

## Retain the legal reserve and repair light positions

Fix an original row x and its own piece V. For v in its query U, all incoming neighbors belong to light positions of other pieces. In each other original class j let dⱼ be the number of source neighbors of x and pⱼ=dⱼ/m. For classes with pⱼ≤1/2, the hypergeometric formula in the remaining pool gives a legality factor at least exp(−4 pⱼ times the queried degree to class j): pool size is at least m−h, and querying up to k positions leaves each denominator at least 3m/4 for large b. Thus the argument of each forbidden fraction is at most (4/3)pⱼ≤2/3. At most one class has pⱼ>1/2. It originally had at least t nonneighbors of x by the nonextreme condition, and still has at least t−h≥t/2 of them remaining. Its legality factor is at least (t/(4m)) raised to the queried degree, using t≥4k. Multiplying over independent light assignments and applying Jensen with the average query degree L' gives at least eta |U| expected legal positions.

Expose in each remaining pool whichever is smaller, the marked or unmarked positions for row x. The number of exposures is at most b and at least half the remaining pool is unexposed at each draw. The slot weight is its number of neighbors in U. The squared weights in each piece sum to at most kL'|U|. The same transposition coupling gives increments bounded by 2k and conditional variance at most 6kL'|U|/m per draw for large b, since remaining pool size is (1−o(1))m. [Freedman's bound](https://gwern.net/doc/statistics/probability/1975-freedman.pdf#page=5) makes fewer than eta |U|/2 legal positions have probability at most exp(−eta²|U|/(64kL')). Union bound gives this reserve for all original rows, simultaneously with the Markov conflict bound for some light placement.

All remaining conflicts have a light endpoint. Repair at that endpoint using the established [light two-slot switch](bec-light-endpoint-global-repairs.md), taking its other slot inside its own query. The query reserve loses at most 24kLr²K=o(eta b) positions over all repairs, and exclusion of used labels and labels incompatible at the chosen light endpoint costs at most rm+bD=o(b eta b). This is smaller than the helper candidate supply, which is at least b times half the surviving reserve. No repair modifies any hub position or creates any new conflict. Therefore the hub assignments remain legal and the process finishes. Apply to the maximally augmented source in the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md).

## Balanced equality with complete hub interactions

Take even a=b, n=b²+2b, r=floor(b^(1/10)), t=floor(b^(3/5)), h=floor(b^(2/5)), and d=floor(b/4). In each full piece designate h hubs and a disjoint landing set of d light vertices. The query is all its light vertices outside the landing set, with size at least m/2. Between each pair of pieces:
1. Join the two hub sets completely.
2. Put a perfect matching between the two light sets.
3. For each direction pick a hub designated for that particular other piece and join it to the entire other landing set.

Designated hubs in one piece are distinct, possible since h≥r−1. No outside hub meets the query. Every light vertex has at most 2(r−1) outside neighbors. The full pair has at most h²+m+2d≤2m edges for large b, and the query sees only matching edges, so L=2, k=L'=1. Here W has order b^(1/5), K order b^(3/10), Krh=O(b^(4/5)), and the conflict budget kLr²K is O(b^(1/2))=o(eta b), since eta has order b^(-2/5). All proof hypotheses hold. The older light-endpoint theorem cannot keep these designated hubs frozen because they have high–high edges. Also the simple unconditional first-moment upper bound W times the number of hub–hub edges divided by m grows like b^(1/5); unlike the deliberate hub assignment, that bound does not tend to zero.

Inside each piece start with K_(b+1) minus a 4r-regular circulant. From each hub additionally delete as many remaining internal edges to its own light vertices as its external degree, namely h(r−1)+d for a designated hub or h(r−1) otherwise. There are enough light neighbors; these deletions are distinct across hubs. The hubs now have total exceptional degree b−4r. Each light vertex loses at most h additional edges, has outside degree at most 2(r−1), and is below cap with deficit at most 4r+h. Use shifted injections with variable demand to attach each exceptional vertex to exactly its deficit many core vertices. Every exceptional vertex attains b; every core vertex meets at most 4r+h=o(b) attachments.

Use a regular core circulant of degree the largest even integer at most b−4r−h. The customary centered norm bound, sparse neighborhoods and normalized upper-cut discrepancy follow since the exceptional size O(rb) is o(n/log⁶ n). An a-regular source realizes degree product n+1, and the theorem packs every source within its cap.

## Audit

Greedy hub placement forbids only previously relevant hub labels; it does not need a random history that avoids all hub conflicts. Light-position concentration is on the remaining pool and explicitly excludes hub-touched query positions. The tentative conflict budget uses K for hub-to-light edges and W for light-to-light edges. Repairs do not change any high label. The result remains a host theorem with a large hub-free query, not unrestricted BEC or a priority claim.
