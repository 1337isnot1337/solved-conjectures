# A positive fraction of exterior flows extends across a near-bipartite six-shore

Let $`H`$ be a connected, internally bridgeless simple cubic fragment with six sockets at distinct owners. Assume it contains a cycle, has girth at least nine, and every proper subset of its native vertices whose width is at most six induces a forest. Width counts internal edges leaving the set and its sockets. These conditions hold on an inclusion-minimal cyclic six-shore of a cyclically six-edge-connected cubic graph of girth at least nine. Suppose cutting one internal edge $`e`$ makes the nonbipartite $`H`$ bipartite.

**For any exterior on the six labelled sockets, at least $`1/14`$ of all its nowhere-zero modular five-flows with nonzero boundary extend across $`H`$, retaining all exterior currents.** Each exterior flow counts once regardless of its number of extensions. The same inequality holds for every nonnegative function in the real span of the six-port zero-sum partition indicators. The profile of $`e`$ gives the stronger bounds $`1/6`$ and $`1/4`$ below. The earlier qualitative minimum-counterexample theorem uses smaller closures of the opposite shore. Here the estimate applies directly to the exterior tensor, without hypotheses on flows of any closure. [The earlier one-deletion exclusion and matching constructions](ONE-DELETION-CANNOT-BIPARTIZE-A-CYCLIC-SIX-SHORE.md).

## Ranks of partial matching requests

The six original socket owners form an independent set, and no vertex has three of them as neighbors. Deleting two adjacent owners or the four-vertex star at such a common neighbor would leave a proper subset of width six. Its forest would have at most four vertices by the cubic identity $`|S|=|\delta S|-2c`$ for a nonempty forest with $`c`$ components. Then $`H`$ would have at most eight vertices. The girth precludes extra star edges. [The minimum-shore geometry](NO-BIPARTITE-SHORE-AT-A-CYCLIC-SIX-EDGE-CUT.md).

Cut $`e`$ and name its two socket labels $`h_1,h_2`$. They belong to the same color $`U`$ of the bipartite fragment $`F`$; write $`W`$ for the other color. The two new owners have no common neighbor by girth. At most one owns an original socket. The cubic degree identity gives either seven $`U`$ sockets and one $`W`$, or four of each. Write $`O`$ for the six old labels.

A matching layer saturates every native vertex by an edge or a socket. Record chosen sockets at $`U`$ and unchosen sockets at $`W`$. These records are bases of a matroid of rank $`R=(t_U+2t_W)/3`$, where $`t_U,t_W`$ count the two colors of socket. For a subset $`S`$ of native vertices, let $`T_S`$ be its sockets and $`a,b`$ their counts at $`U,W`$. Write $`p,q`$ for the numbers of internal cut edges exiting at the two colors. Then the rank of any set of socket labels $`A`$ is
```math
 \mathop{\mathrm{rk}}(A)=\min_S\left(c(S)+|A\setminus T_S|\right),\qquad
 c(S)=(a+2b+p+2q)/3 .
```
To prove this, direct internal edges from $`U`$ to $`W`$ and the unit-capacity socket variables from every owner to a sink. The native net supplies are one at $`U`$ and the number of sockets minus one at each $`W`$ vertex. The sink receives $`R`$. To require at least $`k`$ recorded sockets from $`A`$, route their arcs through a new node with lower bound $`k`$ on its arc to the sink. The tightened cut inequalities are exactly $`k\le c(S)+|A\setminus T_S|`$: put the new node with $`S`$ away from the sink. Incoming capacity there is $`q+|A\setminus T_S|`$. All other cut inequalities already hold since an unconstrained layer exists by bipartite edge coloring. Integral transshipment proves the formula. Exchanging the colors complements all bases and gives the dual test. [The represented socket matroid](AN-EXACT-SOCKET-MATROID-FOR-CHOOSING-FIVE-FLOW-BANKS.md#one-matching-on-a-bipartite-fragment).

If a request for at most $`R`$ labels fails, some proper $`S`$ has $`k=|A\cap T_S|>c(S)`$. Since $`c(S)`$ is integral, its original physical width satisfies
```math
 |\delta S|\le3k-3-b-2\mathbf1_{\{\text{both endpoints of }e\text{ in }S\}} .
\tag{1}
```
For induced fragments obtained by deleting vertices, use the same inequality without the last subtraction. On a forest shore, $`c(S)`$ equals the number of $`W`$ vertices plus the number of components. Failure therefore gives a tree containing more requested labels than one plus its number of $`W`$ vertices. Any three old labels are independent whenever the rank is at least three: (1) forces a forest and distinct old owners exclude two requests on an isolated $`U`$ vertex. Three old labels in a closed $`W`$-star are excluded by independence of the owners and the common-neighbor bound. The same argument holds in the dual when its rank is at least three and in any induced bipartite subfragment retaining the old owners under consideration.

## Boundary words guaranteed by fixed signs

Scale the proposed outward word by a nonzero $`\lambda\in\mathbb F_5`$ and normalize each entry by its vertex sign, positive on $`U`$, negative on $`W`$. Require the resulting residues to be in $`\{3,1,-1\}`$. For a normalized representative $`j`$, put $`z=(3-j)/2`$. Its two-layer recorded load is $`w=z`$ at $`U`$ and $`w=2-z`$ at $`W`$. The two matching layers give currents $`3-2z`$ in native sign and a modular flow that can be scaled back. On the two halves of $`e`$, use loads one and two to obtain opposite nonzero currents. If an old socket shares a new owner, its load $`z`$ must be at most one. Impose this restriction whenever applicable.

**Seven $`U`$ sockets.** Every old word of total recorded load three satisfying these conditions is realized. The first basis uses both new labels and one noncoincident old label. Its only possible obstruction by (1) would be a $`W`$-star with both new owners, impossible. The second uses one new label and two different old labels. For two old $`U`$ owners, there is at most one common $`W`$ neighbor by girth. That neighbor cannot also meet both ends of $`e`$. For an old label of each color, their owners are nonadjacent, so no $`W`$-star contains both. If one of the two old labels in this second basis shares a new owner, use the other new label; a star obstruction involving the shared owner would require a common neighbor of the ends of $`e`$. Thus the two old labels extend with at least one new label. A doubled old load is used in both layers and cannot be shared. If three old loads are single, choose any nonshared singleton for the first basis and use the other two in the second. This proves the assertion.

**Four sockets of each color.** Every old word of total recorded load five satisfying the conditions is realized provided the two old $`U`$ loads are not both two. Any three old labels $`A`$ can use at least one new label to complete a basis. Otherwise independence gives rank three to $`A\cup\{h_1,h_2\}`$, which would give dual rank two to the three remaining old labels.

For the other basis take both new labels and two distinct old labels, including at least one $`W`$ and avoiding any shared owner. All its subsets of size at most three are independent by (1): two new owners cannot share a neighbor, two old $`W`$ owners cannot both occur in a closed $`W`$-star, and old owners of opposite colors are nonadjacent. A failure of the four-set must occur on a connected component of a violating shore that contains all four labels, by additivity of the cut excess. This component contains both ends of $`e`$ and has $`b\ge1`$, hence physical width at most six by (1). Its internal $`F`$ path joining the two ends makes an original cycle, contradicting the width-six forest property.

Distribute the five old units between this two-old basis and the three-old basis, using every doubled old label in both. Two doubles include at least one $`W`$. With one double, choose one of the three singles to get a $`W`$ label if needed, avoiding the shared owner. If the double is at $`U`$, at least two singles are at $`W`$. With all singles, choose two including a $`W`$ and avoiding the shared owner. This gives the stated realizations.

## An additional orbit in the seven-to-one interior case

Suppose neither end of $`e`$ owns an old socket and the profile is seven to one. Every word consisting of three copies of $`a`$ and three of $`-a`$ is also realized. Choose an end $`v`$ of $`e`$ whose two proper neighbors do not include the unique old $`W`$ port; otherwise the ends would have a common neighbor. Remove $`v`$ and its two proper neighbors. The remaining induced bipartite fragment $`J`$ has all six old sockets and five new ones at $`U`$: one at the mate across $`e`$, and four from the other two neighbors of each removed $`W`$. Thus it has ten $`U`$ sockets and one $`W`$ socket, and layer rank four.

Every five of the six old labels have rank four in $`J`$. For such a set $`A`$ a lower rank would give $`c(S)\le j-2`$, $`j=|A\cap T_S|`$, by the partial rank formula. Its original width is at most $`3c(S)`$. For $`j\le4`$ this forces a forest. If $`j\le3`$ the width bound and the forest order formula cannot accommodate $`j`$ distinct old owners. For $`j=4`$ the forest would consist of exactly four independent old owners, whose physical width is twelve. For $`j=5`$ the width is at most nine. If precisely five old sockets lie in $`S`$, its complement within $`H`$ then has width at most $`9+6-2\cdot5=5`$. That complement contains the three removed vertices and the remaining old socket owner, too many for a forest at width five. If all six old sockets lie in $`S`$ the complement has width at most three, already too small for the three removed vertices.

The restriction to all six old labels therefore has rank four with no coloop. Its dual on the six labels has rank two and no loops. Each parallel class has size at most two, because its complement is a circuit of the rank-four restriction and every old triple is independent. Hence a four-set is a basis unless its omitted pair is one of a family of disjoint forbidden pairs.

Scale the unique $`W`$ socket to physical current $`-1`$. The old $`U`$ sockets then have three physical $`+1`$ and two $`-1`$ entries. The recorded old loads are two doubles and four singles, including a single at $`W`$. Set every new socket load to zero. Both layers use the doubles. Partition the four singles into two pairs avoiding the forbidden omitted pairs, which is possible since disjoint pairs among four elements occur in at most one of their three pair partitions. The resulting bases realize the loads. The five new $`U`$ sockets send $`+3`$ outward. Give $`v`$ current $`-3`$ toward the mate on $`e`$ and $`-1`$ toward each of its two removed neighbors. Those two vertices have outward currents $`1,-3,-3`$. All edges and conservation equations are restored with the specified six-word.

## The fraction of exterior flows that extends

Let $`N(\beta)`$ be any nonnegative function in the real span of the indicators $`I_P`$ that require zero sum modulo five on every block of a six-port partition $`P`$. The count of exterior flows offering the opposite boundary is such a function by inclusion-exclusion on edges forced to be zero. Only partitions without singleton blocks matter on nonzero boundary words. Average $`N`$ over port permutations within the classes below. Global scalar multiplication already fixes each partition indicator. The set $`B`$ of guaranteed words is invariant, so averaging preserves the total mass and the mass on $`B`$. [Partition expansion for arbitrary exteriors](BOTH-SHORES-OF-A-MINIMUM-CYCLIC-SIX-CUT-CONTAIN-ODD-CYCLES.md).

The following fractions are sharp for the stated word set $`B`$ and the abstract nonnegative partition-function space. A physical fragment can restore additional words; the abstract equality witnesses need not be flow counts of graphs.

| Profile | Permutable classes of old ports | Restored word orbits | All word orbits | Restored and full row rank | Guaranteed fraction |
| --- | --- | ---: | ---: | ---: | ---: |
| Four of each, neither endpoint shared | Two $`U`$, four $`W`$ | 11 | 19 | 7 | $`1/6`$ |
| Seven to one, neither endpoint shared | Five $`U`$, one $`W`$ | 6 | 11 | 4 | $`1/14`$ |
| One endpoint shared | Shared owner, distinct exceptional owner, other four labels | 19 | 28 | 8 | $`1/4`$ |

In the last row delete the shared owner $`v`$. Its two internal neighbors have opposite colors since otherwise the coloring extends to the nonbipartite $`H`$. The resulting seven sockets split five to two, leaving four ordinary old labels of one color and one exceptional old label of the other, besides $`v`$'s own old socket. Assigning either color to $`v`$ gives the two profiles: in the four-to-four orientation the shared and exceptional labels are the old $`U`$ ports; in the seven-to-one orientation the shared and the four ordinary labels are the old $`U`$ ports. Both apply the shared-owner restriction. Take the union of these restored word sets.

For each word orbit $`i`$ and partition orbit $`j`$ put $`A_{ij}=\sum_{P\in j} I_P(\beta_i)`$ and write $`n_i`$ for its number of ordered words. Averages are exactly the column span of $`A`$. For each asserted fraction $`\gamma`$, the [standard-library exact certificate](verify_near_bipartite_six_shore.py) supplies nonnegative rationals $`d_i`$ with the row identity
```math
           \sum_{i\in B} n_i A_{i,*}-\gamma\sum_i n_i A_{i,*}
                     =\sum_i d_i A_{i,*}.
```
Evaluation on any coefficient vector whose response is nonnegative proves $`N(B)\ge\gamma N(\mathrm{all})`$. The certificate also gives a coefficient vector with nonzero nonnegative response attaining equality for each $`B`$. All matrix entries, inequalities and identities are checked in rational arithmetic, on just the 820 conserved ordered nonzero words. The result controls the fraction of existing exterior flows that can be retained; it applies regardless of the number of native vertices.

## Contraction of arbitrarily many fragments

Consider a closed graph assembled using $`H_1,\ldots,H_h`$ as disjoint six-port fragments satisfying the hypotheses. Joining wires can be parallel or join two sockets of the same fragment. Keep the rest of the graph fixed, and let $`Q`$ replace each fragment by one six-valent conservation vertex. With fixed edge orientations write $`Z_5`$ for the number of nowhere-zero modular five-flows. If $`\gamma_i`$ is the fraction in the table for fragment $`H_i`$, then
```math
 Z_5(G)\ \ge\ \Bigl(\prod_{i=1}^h\gamma_i\Bigr) Z_5(Q)
                \ \ge\ 14^{-h} Z_5(Q).
```
Indeed reinsert one fragment at a time. Removing its conservation vertex exposes an exterior with six ports. A loop on that vertex becomes a two-port wire requiring opposite outward currents, with exactly one extension per permitted pair. Such wires give a two-element partition block and are included in the partition expansion. The conserved boundary words of this exterior count precisely the old flows. Each retained exterior flow has at least one extension across the inserted fragment, and different exterior flows have disjoint sets of extensions. Multiplying the one-step inequalities proves the claim.

If the entire graph is assembled from these fragments, each vertex of $`Q`$ has degree six. Orient an Euler tour of each component and put a current of one along that tour, changing signs relative to the fixed orientations as needed. Independent nonzero scalings on the components give $`Z_5(Q)\ge4^{c(Q)}`$. Thus every such closed network has a five-flow, for every pairing of its ports and every number of fragments. The product estimate counts retained exterior flows in aggregate. An individual prescribed exterior flow can be outside the guaranteed boundary set.
