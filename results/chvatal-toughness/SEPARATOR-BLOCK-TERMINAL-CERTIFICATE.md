# Block-tree certificates excluding terminal hosts

Scope: balanced complete-interface slot assignments with integer reserve t. Written self-audit only, no independent review or priority claim, and no resolution of Chvátal's toughness conjecture. This uses the [bridgeless-host protection](SEPARATOR-BRIDGELESS-HOST.md) and exact physical-slot switching, not a theorem that arbitrary tough graphs have the assumed separator.

## Structural result

Suppose a minimum-component support is disconnected and has b≤2t+1 total two-tree bricks. Its unique old terminal host C (independent of initial protected spanning-tree choices) does **not** contain a spanning subgraph built by joining triangles and books along cut vertices. A book has two adjacent vertices joined to every vertex of a set of at least two independent page vertices; the shared edge and these pages are its only edges. A windmill or an arbitrary tree of triangles is allowed in the excluded spanning family, including ones whose edge budget exceeds 2t+1. Books can have odd-degree spine vertices; no parity assumption on the protected spanning subgraph is needed.

Here is a more general block test explaining the class. In a bridgeless connected block B, for a local entry x call an edge e bad at x when no simple path from x to an endpoint of e, avoiding e, can be removed together with e while leaving B connected. Let ν_B=|V(B)|−1, g_B=|E(B)|−ν_B, and let a_B be an upper bound on the number of bad edges at any entry in that block. Suppose a spanning bridgeless protection R of C satisfies the following:
- In each block, every pair of vertices admits a path whose deletion leaves the block connected.
- With L=Σν_B, g=Σg_B and A=Σa_B, we have $L\ge2A$ and $2L\ge g+3A$.
Then this R cannot occur in a disconnected minimum-component support. It suffices to check the two inequalities block by block. This is an explicit sufficient certificate for exclusion of a host protection; it is not a characterization of arbitrary bridgeless graphs.

## Joining the local certificates

For a fixed entry brick x of R and a designated departing edge e in a target block B, follow the unique block-cut-tree route from x to B. Upon entering B use its local arrival vertex (x itself if x lies in it). All earlier travel can delete a suitable non-disconnecting path in each traversed block, by the first condition. In B any departure that is not locally bad can be reached and removed along with a non-disconnecting arrival path. The blocks are distinct along the route and their surviving pieces stay connected on all old block vertices, so the whole set of deletions preserves the protected host R. Thus at entry x **at most A protected host edges are unusable** as departure certificates, summed over their local blocks. This conclusion is about the protected subgraph, so it does not rely on any quotient edge outside R surviving a subsequent switch.

Now protect R in C, choosing its original spanning tree within R, and protect a tree in each exterior quotient as usual. The old C remains the host of all terminal SCCs under the enlarged protection: any terminal wholly elsewhere would already be terminal before enlarging only inside C; mixed SCCs would themselves give a repair. Let v be the exterior brick count, k0 the number of exterior components, u=v−k0 the number of their protected tree edges. Then u≤2t−L−1, since R has L+1 vertices, b≤2t+1 and k0≥1. The protected collection P has |P|=L+g+u. Because a canonical quotient is simple and (2,3)-sparse, each block of R satisfies g_B≤ν_B−1. Thus g≤L−(#blocks), and |P|≤2t+g−1<4t. Each terminal SCC has at least 2t protected degree incidences by successor reserve, so there are at most three terminals.

Assign each exterior brick to one terminal SCC it reaches. Since the exterior protected degrees total 2u, some chosen terminal K receives a group Z of exterior bricks with at least 2u/λ of those incidences, where λ is the number of terminal SCCs (choose a nonempty group if u=0). Let W consist of all predecessors of Z. K is disjoint from W, and reverse reserve gives at least t+ceil(u/λ) protected edges visible to W. At most u of these lie outside C, leaving at least
```text
t − u + ceil(u/λ)
```
protected host departures whose eligibility sees W. If any one is usable from a fixed entry brick x in K, release the corresponding safe route through R and departure: the root-of-block path moves to its actual adjacent slots, then the departure points into W, from which a group vertex and K are reachable in the original protected digraph. This makes a mixed SCC while the residual protection still spans every old component. The protected-slot switch then strictly reduces the support component count. Consequently the displayed count cannot exceed A.

If λ≤2, $L\ge2A$ gives $u\le2(t-A)-1$ and the displayed count is at least $A+1$. If λ=3, the terminal degree charges require |P|≥3t, hence g≥t+1. Now $2L\ge g+3A\ge t+1+3A$ gives $u\le 3(t-A-1)/2$. Therefore the displayed count is at least $t-2u/3\ge A+1$. Either case contradicts the failure count.

## Triangles and books meet the test

In a triangle a direct one-edge move between distinct vertices is non-disconnecting, and exactly one departing edge is bad at any vertex: the edge opposite it. Thus ν=2, g=1, a=1.

In a book with spine a,b and at least two page vertices, every pair has a non-disconnecting path: take the direct edge if adjacent, and for two page vertices the path through a spine vertex (both still attach to the other spine after deletion; the spine edge remains). All its departing edges are usable. For the spine edge ab and entry at a page vertex p, delete pa then ab; p still attaches at b and another page connects a to b. For departure ap with p a page, entry at b can use ba before ap, and entry at a different page p' can use p'a before ap; both deletions leave a connected book remnant. Departures at the prescribed endpoint can use a zero-length entry path, and symmetry covers the other spine. Thus a=0, ν=m+1 and g=m for m≥2 pages. Both block types meet the inequalities. Their spanning tree-of-blocks therefore violates minimality as claimed.

The proof attributes the decomposition and separate cycle/cut ingredients to standard graph theory (see the [bridgeless host note](SEPARATOR-BRIDGELESS-HOST.md)); the quantitative use of the reverse reserve with exterior reaches is the new part. A general sparse even quotient need not have such a spanning subgraph, so this still leaves nontrivial terminal hosts.

## A wider book family with length-three pages

The block test also applies to the graph formed by an edge ab and at least three internally disjoint a–b pages, each of length two or three, with no other edges. With m pages of which l are long, its parameters are ν=1+m+l and g=m. It is pair-path-safe: route two internal vertices on distinct pages through their nearest spine vertex or vertices, using ab only if those spines differ. At least one page is untouched and maintains a–b connectivity if ab is deleted. Each touched page loses only one end edge, so its remaining segments still attach at a spine. Two internal vertices of the same length-three page are adjacent, and a vertex and its farther spine can use the nearer spine and ab. Adjacent pairs and the two spines themselves use their direct edge.

Precisely l departures are bad at each entry:
- The spine edge is always usable, by reaching a nearer spine via one step if needed.
- A middle edge x–y of a length-three page a–x–y–b is usable from x or y (the empty entry path). From anywhere else ultimately reaching an endpoint without that edge would delete its other incident edge, isolating that endpoint. Thus it is otherwise bad.
- An end edge at a is usable from a or its internal endpoint with empty path, and from a different page by entering a directly or via b and ab. Together with the departure this removes at most one edge per affected page; the remaining third page keeps both spines connected if ab was removed. This also covers entry at b without an initial page edge. The only exceptional entry is the other internal vertex y of the same length-three page a–x–y–b: reaching x uses y–x and isolates x, and reaching a without using a–x forces exit from that page by y–b, so deletion then isolates the page. There is no such exceptional vertex on a length-two page.

An internal vertex on a long page trades that page's now-usable middle slot for the bad opposite end slot; a spine or short-page entry simply sees all l middle slots as bad. Therefore a_B=l. Both budget inequalities hold because l≤m: (\nu=1+m+l\ge2l) and (2\nu\ge g+3l). The terminal exclusion thus applies to any spanning protection assembled from triangles, books, and these length-three-page blocks, not just a prescribed finite list of diagrams.

## Replay and attribution

The local arrival test is the edge-deletion version of non-disconnecting paths; see [Kobayashi–Nagano–Otachi](https://arxiv.org/abs/2202.09718) for related path questions, not this marked-block criterion. The block lemma uses the usual block-cut tree. It does not identify the separate extremal book-number conjecture with the present toughness question.

The direct replay covers 177 pair routes and 576 marked departures in eight block trees, plus 869 pair routes and 2,723 departures in 22 short-page families. Six full-reserve fixture supports have two or three protected terminal SCCs and check all 86,004 proper reserve cuts and the relevant external-entry returns. These tests supplement the written audit; independent mathematical review is not claimed.

## Trees of bags joined by physical cut links

The block test can equally use a **tree of disjoint bags connected by cut links**, rather than a tree of blocks meeting at vertices. Suppose each bag is connected and pair-path-safe, with an upper bound a_i on the number of its internal bad departures at any local entry. For each edge of a tree on the bags, put k_e≥2 distinct physical links between its two bags, and no other interbag edges. Repeated endpoints at a bag are allowed. Let ν_i=|V_i|−1 and g_i=|E_i|−ν_i for each induced bag subgraph of this chosen protection (edge-less singleton bags are allowed). The entire protection has
```text
L = Σ ν_i + number of tree edges,
g = Σ g_i + Σ (k_e−1),
A ≤ Σ a_i.
```
These values can be used in the same two budget inequalities.

For a given entry, any target bag is reachable by following the unique bag-tree path, choosing one physical link per traversed tree edge and a pair-path-safe local route in each bag. The remaining at least one link per tree edge and every surviving local connected piece keep the protection connected. For a departure that is itself an interbag link, enter from the appropriate side of that tree edge and choose its endpoint on the entry's side; the prior route need not cross that tree edge at all. Thus **all interbag departures are usable**. For a fixed target bag choose a fixed incoming route (or the original entry if it is the entry bag), and at most its own a_i internal slots remain bad. The constructed global path is simple because the route visits no bag twice. The proof of the width-budget test only needed this global count of unusable edges; it never required the block-cut decomposition itself.

In particular if all tree edges have exactly two or three links, and each bag individually meets the same two budget inequalities, so does the assembled protection: each tree edge adds one unit to L, at most two to g and none to A. Furthermore, for a bag other than the entry bag, if two incoming links have distinct endpoints there, its local contribution can be reduced to the size of the **intersection** of the sets of bad edges at those two entries. Both arrival links are available separately even though earlier bags and their routes may differ, because the prior path is chosen afresh for testing each departure. For triangles the bad sets are distinct singletons, so every nonentry triangle bag contributes zero when both attachment endpoints are distinct. A tree of triangle bags with pairs of links at distinct endpoints then has at most one bad protected slot globally at any entry. This is a quantitatively stronger structural certificate than summing one defect per triangle, and does not require the chosen protection to be even.

The bag construction was independently implemented for six triangle-bag trees with shared and distinct endpoints, checking 54 entries and 762 marked departures. These finite checks are not independent mathematical review.

## Exact search for safe protected switches at bounded cycle rank

This is an algorithm for the protected-switch **certificate**, not a decision algorithm for connected realizability of an arbitrary complete-interface instance. Fix the old support and any protected spanning graph P on its bricks (one connected protected component per old support component). Mark its physical edges separately even if eligibility lists agree. A protected release set is safe if its complement in P still connects every old quotient. We can decide whether allowing some safe release set creates a directed SCC meeting two old support components, in $2^{O(g)}$ times a polynomial in the physical input, where g is the total cycle rank of P. In particular this tests arbitrary allowed release sets, not just the pair and triple rules.

Choose a fundamental-cycle basis of P over the binary field, and associate a g-dimensional column v_e to each protected physical edge e, recording its membership in those basis cycles. For a set X of protected edges, the restricted cycle-space matrix has rank
```text
rank columns(X) = g(P) − g(P−X) = |X| − c(P−X) + c(P).
```
Indeed its kernel (in the space of basis coefficient vectors) is precisely the cycle space supported entirely on P−X. Thus the columns are independent exactly when deletion of X preserves old connectivity. Bridges give zero columns and are automatically unavailable. This is the usual binary representation of the cographic matroid.

Build the digraph of eligible brick arcs, recording their physical witness. A free witness is any originally unprotected slot; a marked witness is a protected slot e with column v_e. A walk with marked witnesses e1,…,ek is admissible at the matrix level if their exterior product is nonzero. The product is zero for any repeated protected slot, and nonzero precisely for independence. For each intercomponent arc witness a, seed a return-walk search at its destination, with scalar exterior unit if it is free or column v_e if marked. At every brick and grade k retain a linear basis of actual walk products in the k-th exterior power of the binary g-space, with a representative walk for each retained raw vector. Propagate unchanged along a free arc, and wedge with v_e along a marked arc. Keep a new walk only when its raw product augments the span at its target state. If row-echelon elimination is used for insertion, propagate the **raw vectors of the retained actual walks**, not an echelon row misidentified as one actual walk.

The process terminates: there are at most a number of retained products equal to
```text
(number of bricks) × Σ_{k=0}^g binom(g,k) = (number of bricks) × 2^g.
```
At closure the retained span contains the product of every admissible walk to that state by induction on length: each transition is linear, and all basis vectors are propagated. A nonzero state at the source of a certifies a return walk. This compression is a standard representative-family use of exterior products; compare [Fomin–Lokshtanov–Panolan–Saurabh](https://arxiv.org/abs/1304.4626). Enumerating all intercomponent witnesses as seeds and doing the linear-algebra maintenance costs $2^{O(g)}$ times polynomial in the input size.

Soundness does not require the returned walk itself to be simple. Together with its seed it yields a mixed directed closed walk, using an independent set of distinct protected witnesses. Delete only those protected edges. The resulting allowed digraph contains that mixed closed walk and hence a mixed SCC; an ordinary shortest mixed cycle has distinct physical witnesses by the earlier exchange argument. In particular duplicating a *free* slot within an intermediate walk is harmless. Conversely a safe-release mixed SCC has a shortest mixed cycle with distinct physical witnesses; choosing one of its intercomponent arcs as seed gives an admissible return whose span cannot be lost by the compression. So the test is exact for this certificate, although failure still does not imply that the original instance lacks some other connected realization.

The exterior-product algorithm was checked against exhaustive safe-set enumeration on 576 marked digraphs (309 successful certificates, 267 failures); failure is not a non-Hamiltonicity witness.
