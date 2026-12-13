# BEC bank packing with growing reverse multiplicity and no piece slack

**Scope:** Exact-product packing under the stated exceptional decomposition and the earlier attached-island core, cut and interface conditions. Arbitrary capped source. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Statement

Keep the [zero-slack star-bank decomposition](bec-star-bank-zero-slack.md), but allow general bipartite interfaces between a bank and a later piece. A bank slot may have up to k neighbors in a later piece, and a later column may have up to ℓ neighbors in each particular bank. The footprint of each bank still misses at least s columns per piece. Let m=b+1 and assume 1≤s≤b, 1≤ℓ≤m/4, and
~~~math
 \frac{e^{-8\ell}s}{k\ell\log n}\longrightarrow\infty.
~~~
In addition to the earlier total incoming edge, reverse degree b/64 and class contamination budgets, assume that each piece has at most e^(-4ℓ)s/4 columns touched by direct earlier-later links and that its hard-row budget Hᵢ=ceil(8λᵢ) is at most e^(-4ℓ)s/4. Then the prepack works with every later piece of full order b+1, even with no clean columns. Both k and ℓ may grow.

## Uniform legality from a restricted target query

Use independent uniform permutations of the full bank classes on m padded slots, as before. Fix an eligible source row x and a later piece V. Put pⱼ equal to the fraction of full bank class Cⱼ adjacent to x; their sum is at most one. If a bank has pⱼ>1/2, let U be its missed footprint; otherwise let U=V. Put u=|U|≥s. The discarded bank, if any, cannot veto a column in U, and every remaining bank has pⱼ≤1/2.

For a column of U with d≤ℓ neighbors in bank j, the probability that all its incident slots are unmarked is the product, for h=0,…,d−1, of 1−mpⱼ/(m−h). Since ℓ≤m/4, each argument z=mpⱼ/(m−h) is at most (4/3)pⱼ≤2/3. The bound log(1−z)≥−3z gives probability at least exp(−4ℓ pⱼ) for each bank. Multiplying over independent banks and using the total of their p-values at most one gives at least exp(−4ℓ) legality probability at every column. The expected number of legal columns in U is therefore at least exp(−4ℓ)u.

Expose the marked slots of only these remaining banks as in the [weighted variance proof](bec-star-bank-zero-slack.md). Now give slot v weight t_v equal to the number of its neighbors in U. The sum of weights in a bank is at most ℓu, and their squared sum is at most kℓu. The transposition coupling gives a difference at most t_v+t_w in conditional expected legality between two possible next slots. Therefore the martingale increment is bounded by 2k and its conditional variance is at most twice the average of t_v² over the remaining slots. At least m/2 slots remain during these exposures, so the variance is at most 4kℓu/m per step. There are at most b steps. Consequently the predictable quadratic variation is at most 4kℓu. [Freedman's inequality](https://gwern.net/doc/statistics/probability/1975-freedman.pdf#page=5) for the lower tail with deviation exp(−4ℓ)u/2 now gives
~~~math
 \mathbb P\bigl(\text{fewer than }e^{-4\ell}u/2
                      \text{ bank-legal columns in }U\bigr)
 \le \exp\left(-\frac{e^{-8\ell}u}{64k\ell}\right).
~~~
This also includes the case with no marks, where the event is impossible. The exponent is uniform in the choice of u≥s. A union bound fixes one bank assignment giving at least exp(−4ℓ)s/2 bank-legal columns to every unused nonbank source row in each later piece. Allowing earlier later pieces to affect at most exp(−4ℓ)s/4 columns leaves enough choices for the Hᵢ hard rows. The online class selection and column-helper repair are unchanged, because their aggregate conflict bound counts target edges and their eligibility bound uses the total reverse degree of the fixed column, not the per-bank degree one condition. This proves the full-piece prepack. Apply it after source augmentation in the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md).

## Equality with logarithmically many neighbors per column per bank

Take even a=b, n=b²+2b, r=k=floor(b^(1/10)), q=p=r, ℓ=floor(log(b)/200) and s=ceil(b^(1/3)). Work for sufficiently large b so ℓ≥2. Each bank is a clique of order b+1−rk. Each later piece has order b+1, with a 2r(ℓ+1)-regular circulant removed from its complete graph. As in the star witness, odd and even banks have two footprints omitting disjoint sets of exactly s vertices, so no column is clean. For each bank-piece pair put ℓ layers of disjoint k-stars on that footprint, using disjoint bank-center sets for the layers and allowing one shorter star per layer. Use the same full-star centers across pieces. The number of centers per bank is at most ℓ ceil((b+1−s)/k)=o(b), so they fit. Each used column has exactly ℓ neighbors from that bank; every full-star center has degree (b−rk)+rk=b.

Link one designated column from the intersection of all bank footprints in each later piece to the designated columns of all other later pieces. Direct links affect at most one column per piece. The total earlier degree at any column is at most rℓ+r−1=o(b), and the incoming total is at most (rℓ+2)b. Thus λᵢ=rℓ+2 suffices, with contamination budget O(r²ℓ)=o(b). The ratio in the theorem tends to infinity since exp(−8ℓ)≥b^(-1/25); the hard-row and touched-set bounds hold since exp(−4ℓ)s is at least of order b^(1/3−1/50). This target exceeds the one-neighbor-per-bank reverse cap in all its footprints.

Attach all later vertices, and no bank vertices, to h=rℓ+r+1 core slots each by shifted injections. The designated vertices attain degree b−2r(ℓ+1)+rℓ+(r−1)+h=b. All other caps hold. A core circulant of degree the largest even integer at most b−h has the usual spectral bound and sparse neighborhoods. Here h=o(b), and the exceptional order O(rb) is o(n/log⁶ n), so the same normalized degree-centered cut discrepancy is o(log⁻² n). With an a-regular source the actual product is n+1, and every capped source packs against this target.

## Audit

The hypergeometric probability uses the conditional unmarked fraction after earlier queried neighbors are exposed, so no false independence within a bank is needed. Restricting to the dominant bank's missed set discards that bank and keeps at least half the slots unexposed in all remaining banks. Variance scales with the query size u, supplying an exponent linear in the footprint deficit s despite reverse multiplicity. The result does not remove the footprint or small direct-touched-set conditions, and makes no priority claim.
