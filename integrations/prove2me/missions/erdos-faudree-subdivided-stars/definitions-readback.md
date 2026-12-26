# A907 · First blind reconstruction

The three predicates in `Prove2MeErdosFaudreeSubdividedStars` use an arbitrary vertex type V in any universe. There is no finiteness, nonemptiness, labelling or decidability assumption on V. A simple graph on V has symmetric, irreflexive adjacency. An edge is an unordered pair of distinct adjacent vertices. All graphs in a given predicate share V. The parameters d and t are natural numbers, including zero. Write Iₖ for the k indices from 0 through k − 1, empty for k = 0. The two Boolean labels are false and true. Each embedding here is an injective function on the entire displayed set of labels. It imposes no graph conditions beyond the adjacencies stated.

## HasMatching G t

There exists one injection from Iₜ × {false, true} to V such that, for every i in Iₜ, the vertices labelled (i, false) and (i, true) are adjacent in G. Thus one may select t edges with all 2t endpoints distinct. No condition is imposed on edges between different pairs, on unused vertices or on the possibility of finding a larger matching. For t = 0 the function has empty domain and the adjacency requirement is vacuous.

## HasSubdividedStar G d

There exists one injection into V from the disjoint union of I_d and {false, true}. Denote its images on the left by xᵢ and its two images on the right by c for false and z for true. All d + 2 vertices are distinct. The same injection must satisfy both conditions.

1. For every i in I_d, c is adjacent in G to xᵢ.
2. There exists j in I_d such that xⱼ is adjacent in G to z.

This specifies a star with d spokes in which one edge is subdivided once. The required edges consist of the path c, xⱼ, z and the other d − 1 edges from c to xᵢ for i different from j. The index j can be chosen with the witness and need not be unique in G. The copy is a subgraph, with extra edges allowed even among its vertices, including an edge from c to z. Degrees in G need not equal degrees in the copy. For d = 0 there is no j, so the predicate is false. For d = 1 it asks for a path of two edges on three distinct vertices.

## ArrowsMatchingStar F d t

For every simple graph R on V, if every edge of R belongs to F, then at least one of the following holds.

* R contains a matching of t edges in the sense above.
* The graph on V whose edges are precisely the edges of F absent from R contains the subdivided star with parameter d described above.

Equivalently, colour every edge of F red or blue, with R the red graph and F ∖ R the blue graph. Every such colouring must give a red matching of size t or a blue copy of the specified star. Both are allowed. Either colour may be unused. Pairs absent from F receive neither colour. The witnesses may depend on R. The order of the numerical arguments is star parameter d followed by matching size t. There is no bound here on the size of F or further restriction on d and t.
