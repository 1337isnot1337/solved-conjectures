# A joint reverse-reserve bound for two-slot switches

**Scope.** Balanced complete-interface assignments, in the protected terminal-host setup of the [cut-class width proof](SEPARATOR-SERIES-WIDTH.md). This is a finished local diagnostic, not a solution to Chvátal's toughness conjecture or to all terminal hosts. Self-audited, no independent review or priority claim.

Let R be any bridgeless spanning protection of the host, P its edges plus the exterior trees, D the resulting protected switch digraph, and K an exterior-reached terminal SCC. Fix an exterior reach group for K, let W be its predecessor set, and mark each edge of R whose physical slot has an eligible destination in W. At a minimum-component failure no mark touches K.

For a bridgeless graph, group edges into cut-pair classes: two distinct edges are equivalent when deleting both disconnects R. The relation including equality is an equivalence relation: equivalently the two edges have identical nonzero columns of cycle membership, and it suffices to check any binary cycle basis. Indeed when their cycle memberships differ, one is on a cycle avoiding the other, so removing both leaves R connected. If memberships agree, after removing one the other is a bridge. This class structure is classical; see [Pritchard–Thurimella](https://arxiv.org/abs/cs/0702113).

## The joint bound

Let f_i be the number of protected slots incident to K in cut-pair class i of R. Let A be all endpoints of marked edges and H=Pred_D(A). At a vertex v of H, consider the classes of marked edges incident with any endpoint reachable from v in D, allowing the empty path. Let H_i be the vertices at which this reachable class set is precisely {i}. The remaining vertices H_multi can reach at least two marked classes. Write d_P for the sum of protected degree incidences.

Then a failed support must satisfy
```text
2t + d_P(H) + sum_i max(0, 2 f_i - d_P(H_i)) ≤ 2 |P|.
```
A purely structural version uses A and the singleton classes at A instead of H and H_i; it is obtained by the same argument with endpoint degree in place of predecessor degree.

**Proof.** For a chosen class set I consider
```text
H(I) = H minus the union of H_i for i in I.
```
For I nonempty this is the intersection over i∈I of the predecessors of endpoints of marks from classes other than i. For I empty it is H. In either case it is predecessor-closed. It excludes K since marked endpoints are outside the terminal.

Every protected K-incident slot f of a class i in I is invisible to H(I). Otherwise release f from its K endpoint to an eligible vertex in H(I). In D that vertex reaches some endpoint of a marked slot e of a class different from i. Release e to reach W, follow a path to the exterior group, then return to K. The two slots are distinct, and deleting them leaves R connected since they lie in different cut-pair classes. Keeping the other protected slots therefore preserves all old quotient components; the resulting mixed SCC enables the protected switch. This contradicts minimality.

If H(I) is nonempty, reverse reserve requires at least t+ceil(d_P(H(I))/2) visible slots, and at least sum_i∈I f_i are invisible. If H(I) is empty the same numerical inequality follows from reverse reserve at W, where *all* K-incident protected slots are invisible. Consequently for every I,
```text
2t + d_P(H) + sum_{i in I}(2 f_i - d_P(H_i)) ≤ 2|P|.
```
The singleton buckets are pairwise disjoint; maximize the sum by including its positive terms. For the structural version, simultaneously take A(I)=A minus vertices incident exclusively with marks of one of the classes in I and apply reverse reserve to Pred_D(A(I)). In the empty case again use W. The same disjoint-bucket calculation applies. This proves both forms.

The joint bound includes the weaker all-marked-endpoints test which counts only K-slots in classes with no marked edge as invisible. It is the strongest inequality obtained by choosing these subsets I **with these predecessor buckets**; it does not test all possible switch routes.

## Linear propagation after cut-pair classes are given

Store up to two distinct class tags per brick. Seed both endpoints of each mark with its class and propagate these tags along the reverse arcs of D, storing at most two at any vertex. Each stored tag comes with a witness path; after the first two, new tags at that vertex need not be forwarded. To see completeness for the needed queries, if a tag on a reversed path is blocked by saturation, the two forwarded tags already certify multiplicity at the blocked vertex and eventually at every subsequent vertex on that reversed path. Thus at termination zero tags means no marked class is reachable, one means exactly that class is reachable, and two suffice to witness a class different from any prescribed class. Each vertex enqueues at most two tags, so time and space for this step are linear in D and the marked incidences. This is not a new algorithm for finding cut-pair classes themselves.

With the tags computed, scan eligible destinations of K-incident protected slots. If a destination can reach a different tagged class, the first release, stored path, and corresponding mark give the explicit two-release return described above. Conversely the scan finds every return of this specified form (one K release, then a path in D, then a marked release). It does not claim that all possible mixed switches have this form.

## Strictness and replay

The 17-vertex cactus in the checker has t=9, u=1 and |P|=22. Its chosen K has degree 18 and its nine marked edges avoid K. Twelve slots touch K, so the elementary reverse capacity t+1 is feasible. All classes touching K also carry marks, so the weaker endpoint count gives only 21≤22. The structural joint bound instead gives 31≤22 and rejects this incidence profile. This is a counting fixture, not a realization claimed to satisfy the full Hall reserve, and not a counterexample to any graph conjecture.

Run `node check_joint_series_reserve.js`. The checker compared capped propagation with full reachability on 2,000 digraphs and 15,115 vertices, validated 20,588 stored paths and 24,099 return queries, exhaustively evaluated 72,760 class subsets in those inputs, and replayed all 210 deletion pairs of the strictness fixture. Earlier graph-level context remains the original [Chvátal paper](https://doi.org/10.1016/0012-365X(73)90138-6); the recent work of [Draganić et al.](https://doi.org/10.1017/fmp.2026.10039) and [the asymptotic cycle result](https://arxiv.org/abs/2609.30165) does not settle the exact full target.
