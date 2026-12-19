# The four-flow quotient for simultaneous five-flow repair

Let $`G`$ be a simple cyclically six-edge-connected cubic graph with ordinary edge connectivity at least three. For any marked set $`W`$, however large, consider the vertices whose three incident edges all belong to $`W`$. If there are fewer than eight such vertices, one partial integer four-flow is nonzero on **every** marked edge. More generally, protecting $`W`$ reduces exactly to linking terminals, with the number of terminals bounded in terms of those vertices alone.

This protection criterion gives a sufficient condition for a nowhere-zero five-flow. Give edges weights measuring the contribution of the bonds that still need to be oriented. If the edges of excessive weight can all be protected in the same four-flow, the remaining zero edges can be oriented simultaneously. These zeros can branch. Pairing them into paths of length at most two keeps every small physical bond valid and preserves the exponential bound on the risk at every other bond.

## An exact projection for all marked edges

Use the Klein group $`A=\mathbb F_2^2`$. The supports of its flows are exactly the supports of partial integer four-flows. For the forward implication orient the two binary even subgraphs independently as Eulerian circuits, multiply the second circulation by two and add. On an edge used by both coordinates the result has magnitude one or three. Conversely, on the subgraph of occupied edges a nowhere-zero integer four-flow implies a nowhere-zero Klein flow by Tutte's group-flow equivalence. The construction below needs only the forward implication. [Group flows and integer flows](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch6.pdf).

Contract every component of $`G-W`$ to obtain $`Q`$, retaining the marked edges as distinct edges. Loops may be assigned any nonzero value. A partial Klein flow protects $`W`$ exactly when $`Q`$ has a nowhere-zero Klein flow. Summing over each component gives the forward projection. Conversely the prescribed divergences inside each component sum to zero, so leaf elimination on a spanning tree supplies the missing currents, including possible zeros. This is an equivalence for the **same** marked coordinates.

Further contract any nontrivial subgraph containing two edge-disjoint spanning trees. This preserves four-flowability in both directions. For the lift, the prescribed divergences over its vertices sum to zero in each binary coordinate. In the first coordinate put one on every edge outside the first tree and solve its tree edges by leaf elimination. Do the same in the second coordinate with the other tree. Every internal edge lies outside at least one of the two trees, so the lifted value is nonzero there. Delete loops whenever they occur.

Write $`K`$ for the terminal quotient of these contractions. If it is a single vertex the protection succeeds. Otherwise it is loopless, simple and three-edge-connected, and every set $`U`$ of at least two vertices satisfies
```math
                       |E_K(U)|\le 2|U|-3.
```
Indeed a minimal set violating the bound has at least $`2|U|-2`$ edges. In any partition of it into $`j\ge2`$ parts, the internal edges of each part number at most twice its size minus two, including singleton parts. At least $`2(j-1)`$ edges cross the partition. The Nash-Williams–Tutte theorem gives two disjoint spanning trees, contrary to termination. This also excludes parallel pairs. Contraction preserves the cut lower bound. [Spanning-tree packing and four-flows](FOUR-FLOW-AND-DENSITY-OBSTRUCTIONS-ON-THE-TWO-WIRE-CLOSURE.md).

Let $`a`$ count the degree-three vertices of $`K`$, and let $`s`$ count the vertices of $`G`$ whose whole star lies in $`W`$. Summing the degree bound gives
```math
            \sum_{v:\,d_K(v)\ge5}(d_K(v)-4)\le a-6.
```
In particular $`K`$ has at least six vertices. Each degree-three shore lifts to a physical cut of width three. Cyclic connectivity and the cubic forest identity imply that one bank consists of a single physical vertex. The other vertices of $`K`$ already occupy at least five distinct physical sites, so the degree-three vertex itself represents one original site and all three incident edges are marked. Thus $`a\le s`$. It follows that the set $`T`$ of odd-degree vertices and its total number $`D`$ of incidences satisfy
```math
                |T|\le 2s-6,\qquad D\le8s-30.
```
Here every odd degree at least five is bounded by five times its excess over four.

## A finite interface and a cubic obstruction

Detach every incidence at the vertices of $`T`$ as a separate labeled leaf, retaining its original owner. There are $`D`$ leaves. At every internal site of even degree, a nowhere-zero Klein flow uses each of the three nonzero colors an even number of times. Indeed the two conservation equations give the three counts equal parity, and their total is even. Pair equal-colored incidences locally. Following these transitions pairs the leaves by trails and partitions any remaining edges into closed trails.

Call a pairing attainable if edge-disjoint paths connect the prescribed pairs of leaves. Every transition pairing gives such paths after removing closed subtrails. Conversely, after routing any such paths, the unused internal edges have even degrees everywhere. They split into closed trails. For an attainable pairing, make one edge between the original owners of each pair, allowing loops. Then $`W`$ is protectable **if and only if** at least one of the resulting multigraphs on $`T`$ has a nowhere-zero Klein flow. In one direction use the equal-color pairing above. In the other direction put each edge's color on its path and any fixed nonzero color around each leftover trail. This uses every required edge even when several paths visit the same site.

The physical interface is therefore a subset of the $`(D-1)!!`$ pairings, each tested by edge-disjoint paths in the detached graph. For instance, use vertex-disjoint paths in its line graph with the individual leaf edges as terminals, treating an edge joining two leaves as an already forced pair. A sequence of adjacent distinct edge labels yields a connected edge set between its leaves and hence a path, so the line-graph test works in both directions. This finite interface allows arbitrarily many even sites and arbitrarily many marked edges. Its size can grow with $`s`$. The choice of pairing matters. Subdivide two disjoint edges $`01,23`$ of one outer pentagon of Petersen and identify the subdivision sites. The three pairings at the resulting quartic site give two colorable cubic graphs and one uncolorable graph, as checked below.

For a necessary obstruction one can also split $`K`$ to a single bridgeless cubic graph on $`|T|`$ sites. At an even vertex split all its edges, and at an odd vertex of degree above three split down to three. Use Mader's admissible pairs to preserve three-edge-connectivity between all other sites of the current graph. Delete loops freely, which does not change any cut or degree parity. At a splitting center, while at least three nonloop incidences remain, every cut still has width at least three: one separating other vertices has the preserved connectivity, and the remaining cut isolates the center. If two nonloop incidences remain at an even center, suppress it. If all incidences disappear, discard the isolated center. Each split lifts a flow by putting its new edge's current back on the two old edges. Deleted loops carry arbitrary nonzero currents. Thus failure of protection implies failure on this cubic graph. The smallest bridgeless cubic multigraph without a four-flow has ten vertices. Consequently failure implies $`|T|\ge10`$ and $`s\ge8`$. In particular any union of paths and cycles in the physical graph is protectable in its entirety. [Mader's splitting-off theorem](https://cs.uwaterloo.ca/~lapchi/papers/Darek-thesis.pdf#page=23). [The Petersen graph as the smallest obstruction](https://pmc.ncbi.nlm.nih.gov/articles/PMC6559332/).

## Orienting branched zeros without introducing sources

Among the Klein flows protecting $`W`$ choose one with maximal support under inclusion. Its zero edges form a forest, since an all-zero circuit could be filled by one nonzero color. At a cubic vertex the number of zeros is zero, one or three. Root each nonempty zero tree at a leaf. At each trivalent site pair the edges to its two children. Each zero edge participates in at most one such pair, at its parent. These pairs and the leftover single edges are paths of length at most two partitioning all zeros. Orient the paths independently and uniformly, keeping their two edges coherent on every nonsingleton path. Orient the occupied edges by the integer four-flow lift above.

Every physical site now has an incoming and an outgoing edge. This follows from the independently oriented pair at each wholly zero site and from the reference circulation at the others. For a bond of width $`d\le5`$ one bank is a tree of order $`d-2`$. Its signed edge count has absolute value at most $`d-2`$, since every vertex contributes only $`+1`$ or $`-1`$. As $`d-2\le3d/5`$, the bond already has at least $`d/5`$ edges in each direction.

For any remaining bond count $`a,b`$ occupied edges out and in, $`z`$ zeros, and put $`\ell=\lceil d/5\rceil-1`$. Exactly $`j`$ paths have opposite endpoint banks, where $`j\le z`$ and $`j\equiv z\pmod2`$. The signed count from the zero edges is a sum $`R_j`$ of $`j`$ independent uniform signs. The two bad tails for $`R_j`$ are separately bounded by the corresponding tails for $`R_z`$. Indeed $`4a,4b\ge d-z`$ by conservation in the starting four-flow, so $`2a+z-2\ell`$ and $`2b+z-2\ell`$ are positive. At a positive target of the admissible parity, adding two independent signs can only increase the upper tail of a Rademacher sum, by symmetry and binomial unimodality. Reversing signs gives the other tail. Thus the previous bound on the probability that the bond fails still applies:
```math
                   p_C\le u_d=2y^{4\ell-d},
               \qquad y>1,\quad y^3=y^2+y+1.
```
[The exponential bound and the cluster-expansion local lemma](ORIENTING-THE-ZEROS-OF-A-PARTIAL-FOUR-FLOW-ACROSS-ALL-BONDS.md).

Given a family of tested bonds and $`\eta>0`$, give each edge upper load
```math
      L(e)=\sum_{C\ni e,\ |C|\ge6} u_{|C|}(1+\eta)^{|C|},
           \qquad W=\{e:L(e)>\eta/2\}.
```
The sum can omit bonds certified safe for every row and path orientation used in the argument. If $`W`$ is protectable, all tested bonds pass simultaneously in some completion. Indeed a path variable influences only bonds separating its endpoints, each containing one edge of the path. The sum of event weights $`p_C(1+\eta)^j`$ involving that variable is at most the sum of its one or two edge loads, hence at most $`\eta`$. Independent path variables provide the clique cover of each event's dependency neighborhood, one clique per influencing path. The cluster-expansion local lemma now applies. Taking all bonds gives a nowhere-zero five-flow by the integral circulation criterion. The threshold counts only bonds of width at least six, even when three zero edges meet at a site.

There is also a version using advance knowledge about the starting support. Take any $`P`$ known to be protectable. In calculating loads omit every bond with fewer than $`d-4\ell`$ boundary edges outside $`P`$, since that many zeros are necessary for failure. If the union of $`P`$ and the new excessive-load set is protectable, the proof applies with both sets protected in one row. This permits the count to discard tree bonds whose dangerous zero patterns have already been excluded.

Using all width-six tree bonds without any risk exclusions gives a precise limitation. At girth at least six every physical edge lies on the boundary of the closed neighborhood of a suitable adjacent vertex. This four-site star has width six. Each outside site has at most one neighbor in the star by girth, so all components of its complement contain a cycle. Two such components would each have boundary at least six by cyclic connectivity, exceeding the six available edges. The cut is therefore a bond. Already one such bond contributes $`u_6(1+\eta)^6>\eta/2`$ for all $`\eta>0`$. With this unfiltered family the marked quotient is the original graph. A smaller refuting family or actual exclusions from the starting support are essential for a proper contraction.

In particular, every bond family refuting all these completions in a smallest counterexample must, for every $`\eta>0`$, have a non-four-flowable quotient after all edges of load at most $`\eta/2`$ are contracted. At least eight entire physical stars have excessive load, and all attainable pairings of the bounded interface must fail. Neither the number of such stars nor the existence of a successful pairing in every minimum graph is established here. [Exact finite checks](verify_marked_four_flow_quotient.py).
