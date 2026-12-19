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

## Quantitative saving when extra quotient edges need not be protected

The [cut-class width proof](SEPARATOR-SERIES-WIDTH.md) can be transferred to the smaller protection R, including when R is not even. Write $d=b-t\ge5$ and let m0 be the **number of actual host quotient edges omitted from R**. A disconnected minimum support would then force
```text
25t ≤ 92d − 276 − 24m0.
```
Equivalently every removable host edge improves the intrinsic width obstruction by a 24-unit credit on the right side. This is a property of one protected spanning choice, not a graph-wide Hamiltonicity theorem.

Use precisely the definitions of a,r,h,s,β,j in the cut-class proof but replace the full selected host quotient by R wherever a **protected** degree or edge is counted. Thus s=|P|−2t, r=|δ_R(K)|/2 may be half-integer, and h=s−a−r is an integer since a+r=inc_P(K)−t. Each cut of nonempty proper subsets in R has size at least two. Furthermore any bridge of R−f separates the endpoints of f, because adding f back restores a bridgeless graph. The two incident-bridge bounds therefore still hold without evenness of R. In particular good vertices touching K have exactly one protected cut link and one good return edge, A3 has protected degree charge at most 2h, and the predecessor and cyclic-invisibility estimates are unchanged. Three-slot release tests do require absence of 3-edge cuts and are not transferred here.

The necessary parity adjustment is only in the active-degree-two count. Let o be the number of odd-degree vertices of R. After removing the good O-edges, a vertex with good degree two that is active has no cut edge to K; if it has just one invisible O incidence its R-degree is odd. Call the number of these active good-degree-two vertices n2. Then n2≤j+o/2, where j counts invisible O edges. In the invisible O-edge graph an all-n2 component has at least two vertices. A two-vertex such component consists of two odd vertices of R (each has the two good links and the one invisible edge), so there are at most o/2 two-vertex components. The number of entirely-n2 components is at most $n2/3+o/6$. The same rank-increase argument therefore gives
```text
n2 + g_J ≤ g_inc + 4j/3 + o/3.
```
Here J consists of the protected R-edges after deleting the good returns, and inc retains its edges touching K. For h≥1 and H0=s+u−β−1≥1, substitute this into the same active-order estimate and retain the actual protected edge count:
```text
2t ≤ 2d−2k0+s+u−2a−β−|B|+(7/3)j−5+o/3
   ≤ 2d−2k0+s+u+(7/3)h−5+o/3,
t  ≤ 2d−2k0+3s−3h−7.
```
The second displayed bound on t uses sparsity in O, as before. Combining them with weights 18 on the first bound divided by two and 7 on the last gives
```text
25t ≤ 32d−32k0+30s+9u−94+3o.
```
Since the original quotient is (2,3)-sparse and even, $s\le 2d-v-k0-3-m0$ and $o\le2m0$. With u=v−k0 and v,k0≥1, this implies the claimed $25t\le92d−276−24m0$.

For h=0, j=0 so there are no active good-degree-two vertices, nor any odd correction in the active-order estimate. The elementary edge bound becomes $2t\le4d−m0−11$. Because the protected budget theorem gives s≥2, we have m0≤2d−7. Thus $25t\le50d-25m0/2-275/2\le92d−276−24m0$ for d≥5. Finally H0=0 forces r=1,a=u=0,β=s−1 and j=0. The elementary active-order inequality with no cyclic edges gives $2t\le2d−2k0−|B|−3$, hence $t\le d−3$. Again m0≤2d−7 suffices. These exceptional cases do not rely on assuming R is even or ignoring its odd vertices.

The quantitative inequalities were separately replayed on 3,368,619 half-integer/odd-budget parameter shapes and 7,680 independent odd-degree rank patterns.

## A cycle-and-patch packing obstruction

Let $Q_C$ be the terminal host of the theorem. Suppose it contains vertex-disjoint, nontrivial bridgeless connected subgraphs $H_1,\ldots,H_j$, not necessarily induced. Give each patch the weight $2|V(H_i)|-|E(H_i)|-2$. In a failed support their total weight is at most
```text
2(b−t) − v − k0 − 4,
```
where v is the number of bricks and k0 the number of old components outside C. For vertex-disjoint cycles this is a bound on the sum of their lengths minus two each. A single cycle therefore has length at most $2(b-t)-v-k0-2$, a substantially stronger obstruction than “not Hamiltonian” when the intrinsic width is moderately above t.

To justify the construction, in any bridgeless connected graph begin with a connected bridgeless subgraph U. Contract U and remove resulting loops. If vertices remain outside, an edge at the contracted vertex lies on a cycle, because contraction of a connected subgraph preserves the lack of bridges (a remaining edge still has a walk avoiding it). A simple cycle in the contraction lifts to an ear with both ends in U and all internal vertices outside, possibly with both ends the same real vertex. It has at least two edges, and costs at most twice its number of newly included vertices. Adding the ear preserves bridgeless connectivity. Starting from one vertex this builds a bridgeless spanning subgraph on N vertices with at most 2(N−1) edges; a parallel 2-cycle is allowed in the contraction.

Contract the disjoint patches in $Q_C$, use this ear construction on the resulting bridgeless graph, then expand each patch and keep its own edges. The new spanning subgraph is bridgeless: every patch edge already has an internal bypass, and an outside edge has a bypass in the contracted graph that lifts to a walk using connected patches. Its edge count is at most
```text
2(b_C−1) − Σ_i (2|V(H_i)|−|E(H_i)|−2).
```
Adding the exterior-tree budget v−k0 and applying the theorem gives the claimed bound. This construction works for odd-degree protected subgraphs as well; it does not assume an even spanning patch. The quantitative removable-edge bound can be used as a second certificate by taking the saving between this constructed protection and the full quotient.

The constructive ear bound was replayed in 1,539 selected patch states across 762 even graphs, with 3,534 ears; every selected edge was checked against deletion and all patch edges were retained.
