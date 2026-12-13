# Global BEC repairs beyond pairwise matchings

**Scope:** Exact-product packing for arbitrary balanced-cap sources and the stated attached-island host class. The quotient can be complete, with growing maximum degree in every bipartite interface. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Statement

Use the [global repair setup](bec-global-switches-complete-matching-quotients.md) with a=b, m=b+1, r full exceptional pieces and log n≪t≪b. The edges between two different pieces may now have maximum degree k on either side rather than forming a matching. Put T=ceil(sqrt(tm)), W=max(1,ceil(b/T)), and set
~~~math
 \eta=e^{-4k}\left(\frac{t}{2m}\right)^k .
~~~
Assume 1≤k≤m/4, t≥2k, r=o(b/T), and
~~~math
 \frac{\eta^2 b}{k^2\log n}\longrightarrow\infty,\qquad
 k^2r^2W=o(\eta b).
~~~
Then all full exceptional pieces admit legal prepacking. Full packing at exact product follows under the cut, core and interface assumptions of the attached-island transfer. This includes any fixed k, as well as suitably growing k.

## Initial legality for higher-degree interfaces

Choose r full equitable source classes with no extreme relations and with all pairwise source edge counts at most Wm, exactly as in the earlier global proof. Make independent uniform tentative bijections onto the pieces. For each red source edge connecting two selected classes, the probability its images form a target edge is at most k/m. Thus the expected total number of conflicts is at most kr²W/2, and with probability at least 3/4 it is at most 2kr²W.

For a fixed original source row x and its own piece V, put pⱼ equal to the fraction of the other class j adjacent to x. Their sum is at most one. At a fixed target column v, a class j has dⱼ≤k queried positions. Its probability of not blocking v is the hypergeometric probability that all these positions are occupied by nonneighbors of x. For pⱼ≤1/2, each of the dⱼ conditional unmarked probabilities is at least 1−(4/3)pⱼ because k≤m/4. Thus that class does not block v with probability at least exp(−4dⱼpⱼ). Multiplying over all such classes gives at least exp(−4k), since their p-values sum to at most one.

There may be one dominant class with pⱼ>1/2. No extreme relation was allowed, so it contains at least t nonneighbors of x. Querying at most k slots without replacement gives probability at least (t/(2m))^k that they are all nonneighbors, using t≥2k. Independence across classes now gives legality probability at least η for each column, whether a dominant class exists or not. The expected number of legal columns is at least ηm.

Expose the slots of the at most b red neighbors of x over the selected other classes. Changing a proposed exposed slot by a transposition changes the legal-column count by at most 2k, because each of the two slots has at most k neighbors in V. The conditional difference bound then follows by coupling completions of the exposure. [Azuma's inequality](https://doi.org/10.2748/tmj/1178243286) bounds the probability of fewer than ηm/2 legal columns by exp(−η²b/(32k²)). Union bound over all original rows fixes a tentative placement with that row reserve and at most 2kr²W total conflicts. No random independence of individual conflict events is needed for the conflict-count bound.

## Retain the reserve during repair

Run the same two-slot repair without creating new conflicts. After at most 2kr²W repairs, a row's reserve can have lost at most 4k²r²W positions: each repair changes at most two entries outside its own piece, and each changed target slot can veto at most k columns. The hypothesis leaves at least ηm/4 legal columns for every original row throughout. An introduced helper is legal upon introduction and cannot become a new conflict endpoint.

For the current conflicting row x, use A equal to the live labels at its legal columns. As in the previous proof, there are at least b|A|/2 potential helpers with no neighbor outside A in the live piece and at most one neighbor in A. Disallow all rm currently used labels and all labels that would conflict at the current position u against another piece. The latter loss is at most bk(r−1), since u has at most k target neighbors in each other piece. These exclusions total o(bηm) by k²r²W=o(ηb), leaving a helper. If it has no neighbor in A, substitute it at u. If it has one neighbor z, place it at u and move x to z's old legal column, releasing z. This keeps the labels in the piece independent and creates no cross-piece conflict. Remove a conflict at every step and finish. Apply the prepack after maximal augmentation in the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md).

## Exact complete-interface witnesses

For every fixed k≥1 take even a=b, n=b²+2b, δ=1/(8k), t=floor(b^(1−δ)), and r=floor(b^(δ/4)). Then T is of order b^(1−δ/2), W of order b^(δ/2), η of order b^(-1/8) up to constants depending on k, and both asymptotic inequalities hold. Each L piece has full order b+1 and internal graph K_(b+1) minus a 2kr-regular circulant. Join every pair by an arbitrary k-regular simple bipartite graph, for example any choice of k distinct matching offsets. Every target is touched by every other piece.

One can also let k tend to infinity. For instance take k=floor(log b/(100 log log b)), t=floor(b/log⁸ b) and r=floor(log² b). Then T is of order b/log⁴ b, W of order log⁴ b, and η≥b^(-1/10) for all large b, from its defining exponential. The same conditions hold. Thus the extension is not limited to any fixed pair degree.

For both witnesses attach each exceptional vertex to h=k(r+1) core positions by shifted injections. Every exceptional vertex attains total degree b−2kr+k(r−1)+h=b. The regular core circulant has degree the largest even integer at most b−h and the usual centered norm O(sqrt(b log n)); h=o(b), its degrees are high and its neighborhoods sparse. The exceptional size O(rb) is o(n/log⁶ n), which gives the same centered-cut bound as before. With a regular source the actual degree product is n+1, and the proof packs every capped source against this host.

## Audit

The expected-legality calculation does not replace sampling without replacement by independent draws within a class. The only concentration independence is between the original class permutations, with a transposition exposure inside each. The error budget counts both the k factor in initial conflicts and the k factor in subsequent lost legal columns. The transfer and exceptional-piece assumptions remain; no unrestricted or priority claim is made.
