# How large a common piece is forced?

A common piece of two triple systems is a subhypergraph of each, up to relabelling. Keep only the vertices on the chosen edges. For systems on n vertices, each such isomorphism extends to a bijection of the full vertex sets.

Let g(n,m) be the minimum, over pairs of n-vertex triple systems with m edges each, of the greatest number of edges in a common piece. In [the decomposition problem](README.md) we need lower bounds for g at every density. We will also prove matching upper bounds. All constants below are absolute.

## The two elementary bounds

Write t = √(m/n). A uniformly random bijection gives expected overlap
```math
 m^2/\binom n3\ge t^4/n.
```
Also, each system contains at least t/2 edges meeting in one fixed point and otherwise pairwise disjoint. This is the elementary star method of [Chung, Erdős and Graham](https://fanchung.ucsd.edu/ron/papers/82_05_hypergraph_decomposition.pdf), included to specify the constants.

Indeed the link of a vertex is the graph of pairs completing it to an edge. Let s be the largest matching size of any link. As long as an edge remains, take a vertex of largest degree d in the remaining system. Its link has a vertex cover of size at most 2s, by the endpoints of a maximal matching. Hence there is a second vertex forming with the first a pair in at least d/(2s) edges. Delete both vertices, removing at most 2d edges. The pairs so chosen are disjoint. Summing the numbers of completions at selection gives at least m/(4s). Each point completes at most s of the pairs, since those pairs are a matching in its original link. Thus ns ≥ m/(4s), as claimed. The two stars give a common piece of at least t/2 edges.

## The intermediate range

Write L = log n and suppose
```math
 n^{1/3-1/1000}\le t\le(nL)^{1/3},
 \qquad D=1+\log(nL/t^3).
```
We prove
```math
 g(n,m)\gg tL/D.
```

Let the systems be A and B. If both have a matching of size at least tL, we are done. Otherwise assume A has a maximal matching of size below tL. Its vertices form a cover C of size at most 3tL. In particular A has a vertex of degree at least nt/(3L). If B has a vertex of degree at least nL², a random bijection identifying these vertices gives expected overlap of their links at least
```math
 \frac{(nt/(3L))\,n L^2}{\binom{n-1}2}\gg tL.
```
We may therefore assume that B has maximum degree at most nL². Deleting O(tL⁵) vertices from B then loses only O(ntL⁷) = o(m) edges. In every such remainder some link still has at least t² edges.

### Reducing to a few centres or a small set of pairs

Let h be the floor of t/(100L) and let M be the ceiling of L². In A, try to choose M successive centres in C. Only use triples through the current centre with both other vertices outside C, avoiding all previously used vertices. Require at least 2nh such triples at the time of choice. Their link graph contains both a matching of size h and a star of size h. The matching assertion follows by covering its edges with the endpoints of a maximal matching.

In the unused part of B choose a link with at least t² edges. It contains a star of size h or a matching of size h. Indeed if its maximum degree is smaller than h, the endpoints of any maximal matching must number at least t²/h. Choose the same shape of h edges in both links and restore their centres. Remove the vertices of these two pieces from their respective systems. Every step uses at most 2h+1 vertices per system.

Success for M steps gives a common disjoint union with Mh ≫ tL edges. Otherwise let T consist of C and all vertices used in A. We have |T| = O(tL). At the time of stopping the triples meeting C in exactly one unused centre and having both other points outside T number at most 2nh|C| ≤ 0.06m. Since C is a cover, at least one of the following holds in the **original** system A.

1. The fewer than M chosen centres together meet at least m/4 edges.
2. At least m/2 edges have at least two points in T.

In both cases we start afresh, retaining no earlier choices of pieces.

### Case 1. A few centres

Order the chosen centres by decreasing original degree. For some j ≤ M, at least j of them have degree ≥ m/(8j²). Otherwise their degree sum would be bounded by m/8 times the sum of the reciprocal squares, which is below m/4.

Process these j centres in turn. In their links exclude every one of the j centres and all vertices used in earlier steps. Take at most the ceiling of tL triples per step. The exclusions cost each link at most O(ntL³) edges, which is o(m/j²) uniformly for j ≤ M. Thus each available link R has at least m/(16j²) edges. As before, in the unused part of B a link Q with at least t² edges is available.

If Q has at least twice the ceiling of tL nonisolated vertices, a spanning forest on its support contains at least the ceiling of tL edges. Take that many edges in the forest. They embed greedily into R since R has a nonempty subgraph of minimum degree at least m/(32nj²), much greater than 2tL. To obtain it, delete vertices below that degree until none remain below it. The entire graph cannot disappear by the bound on total edges. Embed the forest one component at a time, starting each at an unused vertex and placing each child at an unused neighbour of its parent.

Otherwise Q has O(tL) vertices on its edges. Pass to a bipartite subgraph of R containing at least half its edges by a random cut. The [embedding lemma](embedding.md) with z = j and empty label sets gives a common piece in the two links with at least
```math
 c\,t L/(D+2\log j)
```
edges. This same lower bound holds in the forest case. Trim the piece to the ceiling of tL edges if necessary. Restoring the two centres lifts it to a common triple system. The j pieces are vertex-disjoint on each side. Since D ≥ 1 and D+2 log j ≤ 3jD, adding them proves the required bound.

### Case 2. A small set containing two points of many edges

Only O(t³L³) = o(m) triples lie entirely in T. Thus at least m/3 triples use a pair of T and a point outside T. Make a graph Q on T of the pairs that have at least γn/L² such completions, for a sufficiently small absolute γ. Since |T| = O(tL), the other pairs account for fewer than m/12 of the triples. Each pair contributes at most n, so Q has at least t²/4 edges. In particular Q has a matching of size at least a constant times t/L.

Call a pair of B heavy if it lies in at least L⁴ triples. If at least m/2 triples of B contain a heavy pair, we can take a constant times t/L vertex-disjoint collections, each consisting of a pair and the floor of L⁴/2 separate completions. Indeed the vertices chosen so far remove o(m) triples. If every heavy pair had lost at least half its completions, there would be at least m/4 lost incidences with heavy pairs, but each removed triple costs at most three incidences. Hence some heavy pair survives with enough completions. Use the matching of Q for the corresponding pairs in A, choosing the outside points greedily and distinctly. We use only O(tL³) of them, much less than γn/L². This gives more than enough common edges.

We are left with at least m/2 triples of B containing no heavy pair. Randomly divide the vertices into three parts and keep the triples using all three. Some division retains at least m/9 of these triples. On the first two parts, label each occurring pair with the set of its completions in the third part. Each set has size at most L⁴. At each endpoint any individual label occurs on at most L⁴ incident pairs, by the bound on the pair formed by that endpoint and the label.

For each power of two z up to L⁴, group the pairs with at least z and fewer than 2z labels. Some group R has at least m/(40z²) pairs. Otherwise the total number of triples would be less than
```math
 \sum_{i\ge0} 2^{i+1}m/(40\cdot 2^{2i})=m/10.
```

Apply the [embedding lemma](embedding.md) to Q and R. This gives at least a constant times tL/(D+2 log z) corresponding pairs with pairwise disjoint sets of labels. Trim to at most the ceiling of tL pairs. Use z labels per pair as the third vertices in B. In A choose z fresh completions outside T for each corresponding pair. This is possible since the total needed is O(tL⁵), much less than γn/L². The resulting systems are isomorphic because the extra vertices are all distinct and outside the two pair graphs. The size is at least a constant times
```math
 \frac{ztL}{D+2\log z}\ge\frac{tL}{3D}.
```
This proves the intermediate estimate.
