# A capacitated bipartite flow test and marked cyclic cuts at nine uncut edges

In a cubic graph, fix a vertex bipartition whose uncut edges form a matching $`F`$ of size $`k`$. Orient the cross graph $`H`$ from its class $`U`$ to its class $`W`$. Consider positive cross-edge currents $`w_e\in\{1,2,3,4\}`$ with integer sum five at every vertex outside $`P=V(F)`$. The flows obtained in this way admit a finite test using a matrix on at most $`12k`$ columns. A successful test produces an ordinary nowhere-zero five-flow of the original graph. General five-flows can have integer sum ten at unmarked vertices.

For a smallest counterexample whose maximum cut leaves nine edges, the test gives an additional restriction even if [all 84 matching triples extend](NINE-UNCUT-EDGES-FORCE-TERMINAL-MATCHINGS.md). Say two uncut edges are in contact if their ends have a common neighbor in $`W`$. Choose **any** triple $`S\subset F`$ with no two edges in contact. Such triples always exist. If there is no cyclic edge cut of size at most nine, the original graph has one of the following cuts for this $`S`$:

- A cyclic **twelve-edge cut** has all three edges of $`S`$ wholly inside and all six other uncut edges wholly outside. Every edge of this cut is a cross edge.
- A cyclic **eleven-edge cut** meets each of the three edges of $`S`$ on its inside shore, contains one of the six other uncut edges there, and leaves the other five wholly outside. Every uncut edge crossing the cut belongs to $`S`$.

Here a cyclic cut means that both shores contain cycles. The obstruction follows by attempting to route positive integral currents, without enumerating graph topologies. Steffen's theorem independently requires a cut below twelve separating odd cycles of a minimum 2-factor at oddness six. The assertions above prescribe the sides of specific original edges for every chosen triple. [Steffen, *Tutte's 5-flow conjecture for highly cyclically connected cubic graphs*](https://www.sciencedirect.com/science/article/pii/S0012365X09001423).

## A bounded matrix for both shores

Write $`b_e=w_e-1\in\{0,1,2,3\}`$. Every unmarked vertex needs residual degree $`\sum_{e\ni v}b_e=2`$. A marked vertex $`v`$ has two cross edges and residual degree $`a_v\in\{0,\ldots,6\}`$. The two same-shore endpoints $`u,v`$ of an uncut edge extend across it precisely when

```math
 (2+a_u)+(2+a_v)\equiv0\pmod5,\qquad 2+a_u\not\equiv0\pmod5.     \tag{CB1}
```

The unique current on that edge cancels either endpoint's signed cross sum. It suffices to test the feasible residual degrees of the marked vertices.

Make two compulsory slots at each unmarked vertex and six optional slots at each marked vertex. For each cross edge $`uw`$, with $`u\in U`$, make three separate copies of the following matching gadget. Join a left and a right node, join the right node to every slot of $`u`$, and join the left node to every slot of $`w`$. All gadget nodes are compulsory. A matched internal gadget edge skips the copy. Otherwise its two nodes must match owner slots, passing one residual unit. Hence a matching covering all compulsory nodes and exactly $`a_v`$ slots at each marked owner is equivalent to an integral residual assignment. At each owner it suffices to specify the first $`a_v`$ slots, since its slots have identical neighbors.

Use all left nodes as rows. Use all right nodes as columns and add a private optional column for every optional left slot, joined only to that slot. Place distinct indeterminates in the allowed entries over $`\mathbb F_2`$. Retain all compulsory columns, the active right slots and the private columns of the inactive left slots. The chosen columns form a square matrix of nonzero determinant exactly for feasible profiles, since permutation terms for distinct matchings use distinct monomials. If the matrix is not square the test fails. At least one profile is feasible before CB1 is imposed. Properly three-edge-color the bipartite subcubic $`H`$ and use weights $`1,2,2`$ for its colors, giving sum five at the unmarked vertices. The coloring follows by completing to a cubic bipartite multigraph and repeatedly taking perfect matchings.

In particular the compulsory columns are independent and the entire matrix has full row rank. Quotient the column space by the span of its compulsory columns. The remaining at most $`12k`$ columns form a representable matroid. A profile passes precisely when its selected optional columns form a basis. This matrix tests all terminal profiles and all CB1 choices. It can be made finite. Take the product of one full determinant for each feasible profile, at most $`7^{2k}`$ determinants. This nonzero polynomial has individual degree at most $`7^{2k}`$ since each entry variable occurs at a single position. Specializing over any field of characteristic two of size larger than that degree can keep the product nonzero, by the univariate root bound applied successively. Identically zero minors remain zero. Quotienting and normalizing a basis to the identity leaves at most $`36k^2`$ field entries plus pivot labels. The matrix encodes feasibility. A bipartite matching on the original slot graph recovers the physical currents.

There is also an exact finite union for unrestricted cross flows. For any fixed choice of the unmarked vertices with integer sum ten, replace their two compulsory slots by seven. The same capacity gadgets work, because a cross sum of ten gives residual degree seven. Discard any choice for which no terminal profile is feasible. All remaining choices have the same matrix-size bound and finite-field specialization as before. Every nowhere-zero cross flow has unmarked sum five or ten, so their union preserves the full set of feasible residual profiles, including any later CB1 gluing. One may retain at most $`7^{2k}`$ matrices by choosing one witnessing bulk pattern for each feasible terminal profile. This is an algebraic representation after computing the profiles. It gives no bound on the number of bulk assignments that may need testing to obtain it, and its matrices are not ordinary bridgeless graph replacements.

## The exact sum-five sector at nine uncut edges

The [nine-edge theorem](NINE-UNCUT-EDGES-FORCE-TERMINAL-MATCHINGS.md) puts all nine edges in $`U`$, gives $`|U|-|W|=6`$, and ensures that every $`W`$ vertex has at most two marked neighbors. Write $`U_0=U\setminus P`$. Every $`W`$ vertex supplies two residual units, so every cross edge automatically carries at most two such units, and $`0\le a_u\le4`$ at each terminal. The allowed residual pairs in CB1 are now exactly $`(0,1)`$ and $`(2,4)`$ up to exchange. Indeed the two positive cross sums range from two to six, must add to five or ten, and each must differ from five. The total residual demand on the eighteen terminals is $`2(|W|-|U_0|)=24`$. Thus exactly three uncut edges have residual pair $`(2,4)`$, and the other six have $`(0,1)`$.

Here the smaller matching matrix has two compulsory row slots per $`W`$ vertex, two compulsory column slots per $`U_0`$ vertex, and four optional column slots per marked vertex. Join all pairs of slots whose owners are adjacent. The two slots per $`W`$ enforce the edge capacities already. Quotienting by the compulsory columns gives rank 24 on 72 columns. A candidate basis is obtained by choosing the three pairs of type $`(2,4)`$ and the assignments within each of the nine pairs.

The contact graph on the nine uncut edges is triangle-free. Each contact uses a distinct $`W`$ vertex around a prospective triangle, since no $`W`$ vertex has three marked neighbors. Following its three contacts through the defects, traversing a defect edge only when its two contacts are at different ends, would then give a simple original cycle of length between six and nine. This contradicts the girth bound. A triangle-free graph on at least six vertices has an independent triple: three neighbors of a fixed vertex suffice, and among three nonneighbors either two are nonadjacent or they form a triangle. Fix any such triple $`S`$. The six endpoints of its three edges have twelve distinct $`W`$ neighbors, also using the fact that a single defect and a common neighbor cannot form a triangle. We attempt the larger residual pair on these three edges, without presuming a complete flow.

## First matching: choosing the three larger endpoints

Give every vertex of $`U_0\cup V(S)`$ one token with its ordinary neighbors in $`W`$. For each $`f\in S`$ add one token adjacent to the combined neighbor sets of its two ends. Try to match all tokens to distinct $`W`$ vertices. If this succeeds, let $`Q`$ consist of the endpoint used by the extra token of each $`f`$. For every $`A\subset U_0\cup V(S)`$ we then have

```math
 |A|+|Q\cap A|\le |N_H(A)|.                                      \tag{CB2}
```

Indeed each ordinary token in $`A`$ and each extra token assigned to an endpoint in $`A`$ has a different matched neighbor in $`N_H(A)`$.

If the matching fails, a Hall witness may be enlarged to include the ordinary tokens at both ends of every extra token it contains: their neighborhoods are already present. Write $`A`$ for the resulting set of ordinary vertices, $`B=N_H(A)`$, $`t=|A|-|B|`$, $`h`$ for the number of edges of $`S`$ meeting $`A`$, and $`v`$ for the number wholly in $`A`$. Then $`t+v\ge1`$. For $`X=A\cup B`$ the original boundary has size

```math
 d_G(X)=2h-3t\le 2h+3v-3\le12.                                   \tag{CB3}
```

For this count, let $`p=|P\cap A|`$. The cross boundary has size $`p-3t`$ because all $`3|A|-p`$ edges at $`A`$ in $`H`$ end in $`B`$. The uncut boundary has size $`2h-p`$.

This cut is cyclic. If $`H[X]`$ were a forest with $`c\ge1`$ components, its edge count would give $`-t=|U_0\cap A|+c`$. Put $`a=|U_0\cap A|`$. The failed Hall test implies $`v\ge a+2`$. But $`|B|\ge2p`$ by the twelve distinct neighbors, so $`-t\ge p-a\ge2v-a\ge v+2`$, contradicting $`t+v\ge1`$. Moreover, the complement contains the twelve endpoints of the six edges outside $`S`$. A nonempty cubic forest shore of boundary at most twelve has at most ten vertices, since its boundary is its order plus twice its number of components. Thus it too contains a cycle. If $`d_G(X)\ge10`$, CB3 forces $`h=v=3`$ and $`t=-2`$, giving exactly the stated twelve-cut with no uncut edge crossing. Otherwise there is already a cyclic cut of size at most nine.

## Second matching: completing the flow or finding the eleven-cut

Assume the first matching succeeds. Use two slots at every vertex of $`W`$. On the other side use two tokens per vertex of $`U_0\cup V(S)`$, two further tokens at each of the three chosen endpoints in $`Q`$, and one token for each of the six other uncut edges adjacent to the combined neighbors of its endpoints. A token may match either slot at an allowed neighbor. The total sizes are equal. A matching covering all tokens therefore gives degree two at every $`W`$, degrees two and four at the two ends of each $`S`$ edge, and one residual unit in total on each other pair. The original cross weights $`1+b_e`$ and CB1 would give a five-flow. Hence the test fails in a counterexample.

In a failed Hall set take all copies of every represented owner. For a represented single token of an uncut edge outside $`S`$, put both its owners in $`A`$. All other represented owners also go in $`A`$. Set $`B=N_H(A)`$, $`t=|A|-|B|`$, $`q=|Q\cap A|`$, $`h=|\{f\in S:f\cap A\ne\varnothing\}|`$ identifying edges with their two endpoints, and let $`l`$ be the number of represented edges outside $`S`$. Each of those $`l`$ pairs contributes one token for two owners, in place of four tokens. Hence

```math
 2t+2q>3l,\qquad d_G(A\cup B)=2(h+l)-3t.                       \tag{CB4}
```

As in CB3, every defect outside $`S`$ lies entirely on one side, and precisely $`h+l`$ defects meet $`A`$. The case $`l=0`$ is impossible by CB2. If $`l\ge4`$, CB4 gives $`d_G(A\cup B)\le2`$ (the maximum occurs at $`l=4,q=h=3`$), contrary to three-edge connectivity. For $`l=1,2,3`$, the upper bounds from CB4 are respectively $`11,7,6`$. In these cases the complement contains respectively ten, eight or six ends from wholly omitted pairs. Each count is strictly larger than $`d_G(A\cup B)-2`$, so the complement cannot be a forest.

For $`l\ge2`$ the first inequality in CB4 gives $`t\ge1`$, making $`H[A\cup B]`$ cyclic since it has at least $`2|A|`$ edges. For $`l=1`$ we have $`t\ge-1`$. If $`H[A\cup B]`$ were a forest, the same edge count as in CB3 would force $`t=-1`$, no unmarked vertex in $`A`$, and a single component. By CB4, all three members of $`Q`$ lie in $`A`$. The component is a path with endpoints in $`W`$: its marked $`U`$ vertices each have degree two, and no $`W`$ vertex has more than two marked neighbors. In the order of the $`U`$ vertices along this path, no two members of $`V(S)`$ are successive, by the choice of $`S`$. There are at least three vertices of $`V(S)`$ and just two other $`U`$ vertices, the ends of the single represented pair outside $`S`$. The order must alternate, placing the latter two ends at distance four in $`H`$. Their defect edge closes a five-cycle, excluded by girth. Thus the inside shore also contains a cycle.

Finally, CB4 can give a cut above nine only for $`l=1,q=h=3,t=-1`$. It gives exactly eleven edges, meets all three edges of $`S`$ in $`A`$, and has the asserted distribution of the six other uncut edges. This proves the alternative. No general bound on the orders of these shores or a flow for every graph with the marked cuts follows.

## Counting distinct cuts

Let $`d_1,\ldots,d_9`$ be the degrees in the simple contact graph, and suppose there is no cyclic cut of size at most nine. Write $`N_{11},N_{12}`$ for the numbers of distinct unordered cuts arising above at the indicated sizes, over all eligible triples and Hall witnesses. If the contact graph has $`m`$ edges, inclusion–exclusion counts its independent triples as

```math
 \binom93-7m+\sum_{i=1}^9\binom{d_i}{2}
   =12+\frac12\sum_{i=1}^9(4-d_i)^2.
```

Each contact edge lies in seven triples, two edges on three vertices share a vertex, and no triangle contributes. In a Hall cut all cross-boundary edges of $`H`$ have their $`W`$ endpoint inside, since $`B=N_H(A)`$. At least one such edge crosses in every eleven- or twelve-cut above. Thus the unordered cut determines the inside shore. A twelve-cut identifies its unique high triple. For an eleven-cut, four specific defects meet the inside shore, and the one assigned the smaller residual pair must lie wholly inside. Thus it can account for at most four high triples. Consequently

```math
 4N_{11}+N_{12}\ \ge\ 12+\frac12\sum_i(4-d_i)^2.                    \tag{CB5}
```

This forces at least three distinct cyclic eleven- or twelve-edge cuts. If the nine defects have no contacts, there must be at least twenty-one such cuts. Their shores can overlap.
