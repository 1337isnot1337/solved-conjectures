# Berge–Fulkerson: even defects in six Petersen projections

**Scope:** a structural invariant of a supplied six-matching cover, not a proof that the cover exists. This is not an attempt to prove the refuted Petersen coloring conjecture. Direct written self-audit only; no independent review, formal verification, or priority claim.

Let G be a finite loopless cubic graph with a Berge–Fulkerson cover. At each graph edge record the two indices of the perfect matchings using it. This is a pair from a six-label palette. At a vertex the three pairs partition the palette.

Call an edge of the palette K6 a duad, a perfect matching of that K6 a syntheme, and a partition of its edge set into five synthemes a pentad. Each vertex of G therefore has a syntheme type. The claims are:

1. Every pentad gives a Petersen edge map with a local defect at exactly those vertices whose types belong to that pentad. Every one of the six defect sets has even cardinality, and their sizes sum to twice the order of G. Thus some has size at most the greatest even integer not exceeding one third of the order.
2. On the K6 whose vertices are the pentads, identify each syntheme with the pair of pentads that contain it. The edges corresponding to odd-multiplicity syntheme types form an even-shore cut, or the complement of an odd-shore cut. In particular, apart from the empty pattern the mod-two support is either K2,4, a five-clique, or two disjoint triangles.
3. If two pentads cover all used syntheme types, then G is 3-edge-colorable. Also, for any given pentad distinct defective types have no graph edge between them. Each type induces a subgraph with a 3-edge-coloring, and any weighted average over the six projections charges each vertex twice.

## Palette facts and the Petersen maps

Each syntheme has exactly two pentads. To see this, remove the syntheme and view the remaining graph as complete tripartite with two vertices per part, with each part's vertices given bits. Each perfect matching there uses one edge across each pair of parts. If its first two parts are matched at bits a,b, its other two edges are uniquely determined by a bit c in the third part. A factorization chooses one c for each a,b. Each row and each column of the resulting two-by-two choice table must contain both bits, because it must also cover all edges across the two other pairs of parts. Thus c=a XOR b XOR epsilon, with two choices of epsilon. The two resulting factorizations share no matching of the tripartite graph. There are fifteen synthemes, each belongs to two pentads, and every pentad has five synthemes. Hence there are six pentads, and two pentads share at most one syntheme. This identifies the synthemes bijectively with the edges of a new K6.

Any original duad belongs to three synthemes. No two of these can be in the same pentad since they share that duad. Thus the three corresponding new edges constitute a perfect matching of the pentad K6. These mappings exhaust its fifteen perfect matchings: two distinct old duads do not belong to the same three synthemes (two disjoint old duads occur together in only one syntheme, and intersecting old duads occur together in none).

Fix a pentad P. On the ten synthemes outside P put one edge for each original duad, joining the two remaining synthemes containing it. This is a cubic graph: each of a syntheme's three duads gives a distinct neighbor, since distinct synthemes cannot share two duads. The ten synthemes are identified with the pairs of the other five pentads. Adjacent synthemes correspond to disjoint pairs by the preceding matching fact. The Kneser graph on these pairs has degree three, so this cubic subgraph is the entire Kneser graph, namely the Petersen graph. Its edges are bijective with the original duads. Map each graph edge of G by its duad. Precisely the types outside P give Petersen stars; distinct synthemes have distinct triples of duads. This proves the described defect sets, and each vertex is defective for exactly two choices of P.

## Parity classification

Write x_ij for the parity of the multiplicity of the syntheme corresponding to the pentad pair i,j. Every perfect matching of the pentad K6 arises from one original duad; the number of vertices of G incident with such a duad is twice the number of graph edges having it. Hence the sum of x on every perfect matching is zero modulo two. On any four distinct vertices, different pairings give equal pair sums, because one can complete each pairing by the same final pair.

All arithmetic below is over the two-element field. Fix distinct vertices 1 and 2. For i,j outside them the equal pair sums show that x_1i+x_2i is independent of i; write the value b. Set c=x_12+b, a_1=0, a_2=b, and a_i=x_1i+c for the remaining vertices. The same pair-sum equations give x_ij=a_i+a_j+c for every pair. The sum on a perfect matching is sum(a_i)+c, so c=sum(a_i). Thus if c=0 the odd-multiplicity edges cross a cut with an even shore, and if c=1 they lie within the two shores of an odd-shore cut. Conversely these patterns satisfy every matching parity equation. This is a classification of the parity equations, not a claim that every pattern is realized by a graph cover.

The degree parity at pentad i is the sum of its five incident x_ij, namely sum(a_i)+c=0. That degree is the parity of the number of defective graph vertices for this projection. Averaging their exact sizes and using evenness gives the claimed bound.

## Colorability and defect structure

If two pentads cover all used types, assign every used type to one of those containing it. Types in each part have mutually disjoint duads, so a duad occurs in at most one type per part. Make a bipartite graph on the used types with an edge for each duad used in both parts. Its maximum degree is three. A proper three-edge-coloring of this bipartite graph colors every shared duad; fill the unshared duads at each type with the remaining colors to make its triple rainbow. An unshared duad occurs at just one type, so there is no consistency problem. Applying these colors to the edges of G by their duads gives a 3-edge-coloring.

Two distinct types belonging to one pentad have no common duad, hence graph edges never join vertices of those two types. Within any one type its three duads already give a proper three-edge-coloring of the edges internal to its vertices. More precisely, an edge joining equal types belongs to exactly two of the six induced defect subgraphs, and an edge joining distinct types belongs to none: distinct endpoint types must share its duad and therefore cannot occur in the same pentad. These counts also give weighted averaging bounds.

## Two alternating path pairings on every complementary factor

Fix a pentad P and any one palette index, denoted infinity. There is an ordering of the other five indices by the cyclic group of order five in which the five synthemes of P have the form
(infinity,i), (i−1,i+1), (i−2,i+2),
one for each i. Indeed these five synthemes form a pentad. A permutation fixing infinity can take a chosen syntheme of any other pentad to a chosen syntheme of this one. If it sends the pentad to the other factorization through that syntheme, swap the two labels in one of its matched pairs not containing infinity. The bit-table construction above shows that such a swap exchanges the two factorizations, while still fixing infinity.

Split the ten duads not involving infinity into the five cycle edges of cyclic distance one and the five diagonals of cyclic distance two. In a syntheme of P the two non-infinity pairs lie one in each class. In either of the other two synthemes that pair infinity with i, both non-infinity pairs lie in the same class: on the four labels besides i and infinity there are just the complementary cyclic combinations. This can also be seen for i=0 by pairing the labels 1,2,3,4; translation covers the other four cases.

Delete from G the perfect matching indexed by infinity. Its complementary 2-factor now has its edges colored by the two classes of duads. At a defective vertex of P the two factor edges have different colors. At any nondefective vertex they have the same color. Consequently:

* Every cycle of this complementary factor contains an even number of P-defects.
* In each of the two colors, the components incident with defects are vertex-disjoint paths pairing them. The two path systems use disjoint edges, and are vertex-disjoint from each other except at their defect endpoints. Other components are cycles or isolated vertices.
* In particular if a projection has exactly two defects, those two vertices lie on the same cycle of the complement of each of the six perfect matchings.

The same construction on a vertex subset U shows that its number of P-defects modulo two equals the number of cut edges of just one of these two colors modulo two, by the ordinary degree sum in the corresponding color layer. These are statements about each supplied cover, not a construction repairing arbitrary Petersen defects.

## A connected-support obstruction for genuine Petersen defects

Let Q be the simple graph on the six pentads whose edges are the synthemes actually used by the supplied cover. If G has no Petersen coloring, Q must be connected. An isolated pentad already gives an exact projection. If Q is disconnected without isolated vertices, its vertices can be split into two sets of size three, or into a two-vertex component and a four-vertex remainder.

In the three-plus-three case, each original duad corresponds to a perfect matching of the pentad K6. Such a matching uses at most one state edge in each of the two triples. Every shared duad therefore belongs to at most two used types, one in each triple. The bipartite shared-duad coloring argument from the two-pentad criterion applies unchanged: color the graph of shared duads with three colors, then fill unshared labels independently. This gives a 3-edge-coloring of G.

In the two-plus-four case, let e be the sole type edge in the two-vertex component. Give its three original duads distinct colors. For any used type on the other four pentads, exactly one of its three duads comes from a perfect matching of the pentad K6 containing e: its own type edge determines the complementary edge on those four vertices. Every matching not containing e uses two cross edges and has just one edge remaining on the four-vertex side. Thus this type's other two duads are shared with no other used type and can receive the other two colors independently. Again G is 3-edge-colorable. A proper 3-edge-coloring gives a Petersen coloring by mapping the three colors to a single star, completing the proof.

There is a linear-algebraic corollary. Let W consist of the binary vertex subsets meeting every cycle of each of the six complementary factors in even cardinality. The six row vectors of pentad defects are in W by the path-pairing theorem. The matrix of these rows is the binary incidence matrix of Q with repeated columns when a type occurs more than once. Its row rank is six minus the number of components of Q, including isolates: a row dependency must be constant across each type edge. Thus a graph with a six-matching cover but no Petersen coloring has dim W at least five for every such cover. Conversely, dim W at most four is an explicit certificate of Petersen colorability for the supplied graph, by the constructive cases above. This is a sufficient structural test, not a new claim about the existence of either cover.

## Sharpness for a fixed cover

The one-third bound for choosing among the six projections of a given cover is sharp even on connected simple bipartite cubic graphs. Make a piece for each of the fifteen synthemes. For any integer m at least three, a piece is the connected cubic bipartite graph on two copies of the cyclic group of order m with edges from index i on the first side to i, i+1 and i+2 on the second side. The three perfect matchings of these offsets are labeled by the three duads of the syntheme. All 2m piece vertices now have that type.

The graph on synthemes in which adjacency means a shared duad is connected. In the pentad representation it is the Kneser graph on pairs from six points: adjacency requires disjoint pairs, and both graphs have degree six. Two intersecting pairs have a common disjoint pair, proving connectedness. Fix a spanning tree of this type graph.

For each tree edge between two types, choose an unused internal edge in each of their pieces with the common duad label, and exchange the right endpoints of those two edges. Such edges remain available: any given type has only two other types sharing a specified duad, and had m internal edges of that label. The two current components at that step are distinct by the tree condition. Neither chosen edge is a bridge in its current component: a connected cubic bipartite graph cannot have a single-edge cut, since the difference between the two side degree sums on such a shore would be plus or minus one and also divisible by three. Hence the exchange joins the two components, stays bipartite and cubic, and preserves every local type. Simplicity is preserved because tree pairs of types are used only once and the two new cross edges are different. Every index still gives a perfect matching because every vertex type partitions the six indices.

The resulting graph has exactly 2m vertices of each type. Every pentad has five types and consequently exactly one third of the vertices are defective in every projection of this cover. The graph is bipartite and could have a different cover with no defects; this is sharpness for a fixed input cover only.

## Provenance and audit

The palette construction is classical; see [Howard, Millson, Snowden and Vakil](https://math.stanford.edu/~vakil/files/sixjan2308.pdf) on the outer automorphism of S6. [Ulyanov's oriented-cover work](https://www.researchgate.net/publication/403115743_Graph_Puzzles_I1_Oriented_Berge-Fulkerson_Conjecture) also relates Fulkerson configurations to pentads. [Goedgebeur et al., arXiv:2608.10028v4](https://arxiv.org/abs/2608.10028v4) give theoretical Petersen-coloring counterexamples, and [Santibáñez-Leal's witness archive](https://zenodo.org/records/22836612) shows that the five graphs studied there have six matching covers despite their Petersen defects. The conditional projection here is consistent with both facts. This is not a calculation of the ordinary optimum Petersen defect, where one is free to choose arbitrary maps rather than these cover-derived maps.

The audited deductions here are the mod-two type constraints, even defect cardinalities, two-pentad colorability, and defect partition counts. A bounded search did not settle priority for these specific conclusions. No independent review or formal proof is claimed.
