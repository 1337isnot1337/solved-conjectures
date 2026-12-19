# Light-endpoint BEC switches allow linear interface hubs

**Scope:** Exact-product packing for arbitrary balanced-cap source in a structured host class. Full pieces can have pairwise interfaces with maximum degree proportional to b. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Separate the vertices that move from the ones that do not

Use a=b, m=b+1, r full exceptional pieces, and the [global source-class selection](bec-global-switches-complete-matching-quotients.md) with log n≪t≪b, T=ceil(sqrt(tm)), W=max(1,ceil(b/T)), and r=o(b/T). In each piece V label some vertices light and choose a query U_V of light vertices with |U_V|≥c m for a fixed c>0. Assume:
- Every cross-piece edge has a light endpoint. A light vertex has at most D neighbors outside its own piece.
- Each whole interface has at most Lm edges. Between any other piece and U_V the maximum degrees on both sides are at most k, and the edge count is at most L'|U_V|, where L,L'≥1, 1≤k≤m/4, and t≥2k.

Put eta=e^(-4L') (t/(2m))^(L'). If
~~~math
 \frac{\eta^2 b}{k L'\log n}\longrightarrow\infty,\qquad
 k Lr^2W=o(\eta b),\qquad
 D+r=o(\eta b),
~~~
then all full pieces admit a legal prepack. There is no uniform maximum-degree restriction on the whole pairwise interfaces beyond the original target cap b.

## Initial legal reserve and light repairs

Choose light mutually nonextreme source classes and independent uniform tentative bijections as in the preceding global proofs. Initial conflict count depends on the whole pair edge bound Lm, giving expectation at most Lr²W/2. Fixing any original row in its own piece, count legal positions only in U_V. The [average-density legality proof](bec-global-switches-average-link-density.md) applies there: the mean of each incoming reverse degree is at most L', and the subsets of positions queried from a bank are of size at most k. Jensen on the conditional hypergeometric products therefore gives at least eta |U_V| expected legal positions.

Expose marked slots in nondominant classes and unmarked slots in the at-most-one dominant class, exactly as before. Each slot weight into U_V is at most k and the sum of squared weights per other piece is at most k L' |U_V|. Thus with increments at most 2k and at most b steps, the predictable variance is at most 4 k L' |U_V|. [Freedman's bound](https://gwern.net/doc/statistics/probability/1975-freedman.pdf#page=5) gives failure probability at most exp(−eta²|U_V|/(64 k L')) for obtaining eta |U_V|/2 legal positions in that query. Since |U_V|≥c m, union bound and the initial Markov estimate give a single tentative placement with this reserve for all original rows and at most 2Lr²W conflicts.

For every remaining conflict choose a light target endpoint u. The current source label x at u is original, because no repair ever introduces a conflict. Let A consist of the live source labels at the query positions of its piece that are legal for x against the current assignments elsewhere. Each change at another slot spoils at most k positions in the query by the forward query degree hypothesis. At most 2Lr²W repairs of at most two slots apiece are needed, so the query reserve loses at most 4kLr²W positions, leaving size Ω(eta b). The original conflict position u is not legal for x and therefore x does not belong to A.

Exactly as in the [two-slot repair](bec-global-switches-complete-matching-quotients.md), at least b|A|/2 source labels have no neighbor among the live labels outside A and at most one neighbor in A. Among these, excluding all used labels costs at most rm, and enforcing legality at the light u costs at most bD because there are only D earlier or later outside neighbors at that fixed target. The assumptions leave a candidate. Let it replace x at u; if it has one live neighbor z in A, move x to z's query position and release z. Both modified positions are light. The two assignments create no conflict, remain independent inside the piece, and remove the selected conflict. Thus the no-new-conflict invariant and the repair budget hold. Apply the legal prepack to the augmented source in the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md).

## Exact balanced example with degree proportional to b in each pair

Take even a=b, n=b²+2b, r=floor(b^(1/6)), t=floor(b^(3/5)), and d=floor(b/4). Each full piece has r−1 designated hubs, one for each other piece. In every piece choose a common landing set of d+1 nonhub vertices. The query consists of all vertices outside its hubs and landing set, of size at least m/2. Between each pair put a perfect matching avoiding hub–hub edges; this is possible because each hub set has fewer than m/2 vertices. In each direction give the hub designated for this pair d additional distinct neighbors in the other piece's landing set, avoiding its already matched neighbor. The two directed stars use disjoint edges because hubs are not in landing sets. There are no edges between hubs of different pieces, and every pair has cross-degree at least d at its hubs. A nonhub sends or receives at most two edges per other piece, so D≤2(r−1). Every interface sends only matching edges into the queries, so k=L'=1, while the full pair has at most m+2d≤2m edges, giving L=2. The hypotheses hold since eta is of order b^(-2/5), W of order b^(1/5), and r²W=O(b^(8/15))=o(eta b).

Start each piece with K_(b+1) minus a 4r-regular circulant. Additionally delete d internal edges from each hub to light vertices not already nonneighbors of that hub. There are enough light neighbors for each hub, and these additional deletions at different hubs are distinct. Each hub now has internal degree b−4r−d and cross-piece degree d+r−1, leaving deficit 3r+1. Each ordinary vertex loses at most r−1 extra internal edges and has cross-piece degree at most 2(r−1), so it is under cap with deficit at most 5r. Attach each exceptional vertex to a number of core positions equal to its degree deficit, by restricting the usual shifted injections to these variable demands. Then every exceptional vertex has degree exactly b, and each core vertex has at most 5r exceptional neighbors.

Use a core circulant of degree the largest even integer at most b−5r. It has high degree, sparse neighborhoods and centered norm O(sqrt(b log n)). The interface 5r=o(b) and exceptional size O(rb)=o(n/log⁶ n) give the same normalized upper-cut discrepancy bound as in the earlier witnesses. With an a-regular source the actual degree product is n+1. The theorem packs every capped source. The prior global proof with a whole-pair degree bound cannot use k of order b in this family, since it required t≥2k with t=o(b).

## Audit

All vertices can have inter-piece edges: it is only the extra star incidence that is absent from the query. A light endpoint is available for every conflict because there are no hub–hub cross-edges; the proof never needs to move a hub. Independence after repair is enforced using live source labels, not by declaring current target vertices red-independent. Variance uses the actual query incidence, while the initial conflict count uses the full interface. The result retains the core and exceptional decomposition conditions and makes no priority claim.
