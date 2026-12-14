# The terminal host has no cheap bridgeless spanning subgraph

Scope: balanced complete-interface assignments only. This result concerns the support of a minimum-component realization, not an arbitrary tough graph. Written self-audit; no independent review, novelty claim or resolution of Chvátal's toughness conjecture. It sharpens the [terminal-quotient edge budget](SEPARATOR-TERMINAL-QUOTIENT.md) by protecting only a suitable spanning subgraph of its host.

**Theorem.** Let t be a positive integer and let a disconnected minimum-component support have b at most 2t+1 bricks, k at least two old components, and proper-family reserve t. There is exactly one old component C with at least t+1 bricks, and its identity is independent of the protected-tree choices. If b_C denotes its brick count, every bridgeless connected spanning subgraph R of its actual quotient satisfies
```text
|E(R)| + (b - b_C) - (k - 1)  ≥  2t + 2.
```
Equivalently every such R has cycle rank at least 2t+2−(b−k), not just the entire quotient. In particular the terminal host quotient cannot contain a Hamilton cycle (even when many additional quotient edges are available). The requirement concerns physical quotient edges, not just an abstract graph of eligible links.

## Choose the host and a smaller protected set

Protect one spanning tree in each old quotient. The switch lemma and successor reserve imply that every terminal SCC is contained in an old component and has protected degree sum at least 2t. The entire protected budget is b−k≤2t−1 edges, so there is a unique terminal SCC. Its component must have at least t tree edges, hence at least t+1 bricks. Two such old components are impossible with b≤2t+1, proving the identity of C independently of any tree choices.

Now take an arbitrary bridgeless connected spanning subgraph R of C's actual quotient. In C start with a protected spanning tree inside R and then enlarge to protect all edges of R (not the other physical cross edges of C). Outside C keep the original protected trees. Let P denote this enlarged protected collection. The earlier switching lemma applies because P contains a spanning tree of each quotient. Any terminal SCC in the new directed graph still lies in C: a mixed SCC is impossible at minimum, and an outgoing arc from a different old component was not affected by enlarging protection only in C. An exterior-only terminal would already have been terminal for the initial trees, which had unique host C.

Choose an exterior brick z and a terminal K reachable from z. Let W be the predecessor set of z in the enlarged protected digraph. It is disjoint from K. Release any protected edge incident with K which is eligible towards W: it is in R, harmless singly because R is bridgeless, and gives a mixed SCC via z. At minimum there is no such edge. The reverse reserve bound therefore gives
```text
|P|−inc_P(K) ≥ t + d_P(W)/2.
```
Here d_P counts protected endpoint incidences and inc_P counts protected physical slots touching the set. If K were all of C, the left side is at most b−b_C−(k−1)≤t−1, impossible. Thus K is proper inside C and its cut in R has size at least two. **Every actual quotient edge crossing K lies in P** by closure of K, although unprotected edges wholly on either side may remain. Since d_P(K)≥2t, inc_P(K)=(d_P(K)+|δ_R(K)|)/2≥t+1. Hence |P|≥2t+1. No evenness of R has been assumed or used.

## Two releases exclude equality even for non-even R

Suppose |P|=2t+1. The inequalities force d_P(W)=0, d_P(K)=2t, |δ_R(K)|=2, and inc_P(K)=t+1, for every choice of exterior z with its associated reachable terminal. In particular every exterior brick has protected degree zero, so every exterior quotient is a singleton and P consists exactly of R. Its inside and outside sides K and O=C−K each induce a connected subgraph of R: each component of a side requires at least two cut edges in bridgeless R and only two are available. They span t−1 and t edges, respectively. All t R-edges wholly in O are eligible towards W by the reverse reserve count.

If R[K] has a cycle, choose an edge f on it. The predecessors of O contain O and exclude K. Their protected degree sum is at least d_P(O)=2t+2, hence reverse reserve makes **every** protected edge eligible there. Release f to reach O, then any incident R-edge e wholly inside O at the reached vertex, which is eligible towards W. Both sides are connected and O has positive edge count, so such e exists at every O vertex. The cycle in K containing f avoids e; deleting these two edges cannot disconnect R, since it is bridgeless and a two-edge cut would be crossed oddly by that cycle. The releases create a mixed directed closed walk via z and hence a mixed SCC.

If R[O] has a cycle, take its vertex set J. The predecessors of J contain J and exclude K and have positive protected degree (R spans and is bridgeless). Thus strictly more than t protected edges are visible to those predecessors, including some f incident with K. Release f to reach J, then an incident edge e on that chosen cycle, all of whose edges see W. Again the cycle contains e but not f, so the two releases are safe and give a mixed SCC. If neither side has a cycle, the two sides are trees, and the two cut edges make |E(R)| equal to b_C. But |E(R)|=2t+1, impossible with an exterior brick and b≤2t+1. This proves the claimed |P|≥2t+2.

Only retained protected edges are needed to keep old components connected. The released-cycle proof deliberately uses cycles of R, not the additional unprotected quotient edges, which can be reassigned by a directed switch. This distinction is essential when transferring the bound to sparser R.

## Exact departures through collapsible blocks

There is also a broader local quotient principle for the *single-departure test*, separate from the protected host theorem above. Call a graph H collapsible in [Catlin's sense](https://math.wvu.edu/~hlai2/Pdf/Catlin_Pdf/Catlin51.pdf#page=1) if each even subset of vertices occurs as the odd-degree set of some connected spanning subgraph of H. For any two vertices u,v in such a block there is a u–v path whose deletion leaves the block connected, even when H itself is not Eulerian. For distinct u,v, choose a connected spanning subgraph F with odd set odd(H) symmetric difference {u,v}. Its unused edges have exactly u,v odd and therefore contain a u–v path, whose deletion leaves F. The zero-length case is immediate.

Partition a connected even physical support into induced collapsible pieces. Quotient slot e is an actual cross edge if its endpoints lie in different pieces. A usable departure from u means a simple path to one endpoint of e avoiding e, with path-plus-e deletion leaving the support connected. Then:
- For a cross departure, exact feasibility is equivalent to feasibility of the projected non-disconnecting path and deletion in the quotient. Any simple quotient path can be lifted between its actual successive endpoints using the preceding local lemma in each visited piece, while the surviving quotient edges and retained connected parts preserve global connectivity. Conversely projection of any certificate gives a walk; erase closed subwalks to obtain a path deleting no additional edges.
- For a physical loop wholly in a piece, exact feasibility is equivalent to a quotient path to its piece whose deletion leaves the quotient connected. Internally route to the loop's owner; the loop has no effect on connectivity. The orientation extension from the original even support is the same as in the two-tree departure lemma.
- For a nonloop internal departure e, the same quotient rule is sufficient if the piece minus e is collapsible. Use the reserved deletion of e first inside the last piece, then apply the local lemma to route to either endpoint. The quotient-path condition remains necessary even without that additional hypothesis.

Plain collapsibility alone cannot certify every internal nonloop departure: a triangle is collapsible, but from the third vertex to a designated edge's endpoint one must delete at least two triangle edges (arrival plus departure), disconnecting the original triangle. Thus this wider quotient rule cannot be substituted wholesale for the earlier two-tree protected-switch proof. Catlin's theory supplies the graph class and parity property; the statement here is about the exact slot departure marks and their allowed lifts, not a new collapsibility characterization.

## Replay and attribution

The direct checker covers eight actual whole-reserve even quotient fixtures whose designated spanning protection has **two odd-degree vertices** (extra unprotected edges restore evenness of the full support). It checks 348,144 proper reserve cuts, the two protected releases, and the mixed cycle with exact physical doses and support connectivity. A second audit enumerates small collapsible pieces and their parity coverage and verifies the local path statement and deletion variant. The finite tests are not premises of the theorem or independent mathematical review.

The distinction between spanning Eulerian and merely bridgeless subgraphs is classical; see [Catlin's reduction work](https://math.wvu.edu/~hlai2/Pdf/Catlin_Pdf/Catlin51.pdf#page=1) and [the minimally two-edge-connected graph literature](https://doi.org/10.1002/jgt.3190030103). The new lower bound applies to a host selected by the slot-label minimization and specified Hall reserve; it is not a general bound on all bridgeless spanning subgraphs of a sparse graph.
