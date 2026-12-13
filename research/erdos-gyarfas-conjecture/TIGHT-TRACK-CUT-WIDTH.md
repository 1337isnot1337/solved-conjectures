# A cut-width obstruction for tight same-direction tracks

Erdős–Gyárfás research follow-up to [equal-length promotion](SHORT-EAR-PROMOTION.md) and [the reverse-return exchange](REVERSE-TIGHT-EXCHANGE.md). These are exact conditional structural statements, not a resolution. Self-audited, not independently reviewed; no priority claim.

In a simple cubic bipartite graph fix a minimum conformal odd K₃,₃ subdivision and an exterior matching. On one arm choose a set of tight alternating ears that all go in the same spatial direction from their left-colored source to their right-colored destination. Number that arm in this direction. Tight means that the ear length equals the number of arm edges between its endpoints. Start and end coordinates along the arm need not be the same for different ears. No disjointness of their exterior blocks is required.

## A shared matching block has a unique coordinate

For each ear, give every vertex the coordinate equal to its original source coordinate plus its step along the tight path. These assignments agree whenever a matching block occurs in two ears. To prove this, write the intervals as [a,b] and [c,d], with a,c left-colored and b,d right-colored. At a common exterior block, cross the prefix of the first ear with the suffix of the second and vice versa, in the matching-block digraph. Loop erasure can only shorten the crossed walks, and gives actual alternating paths. The sum of their lengths is at most (b−a)+(d−c). Minimum-core comparison makes that sum at least |d−a|+|b−c|.

Disjoint intervals would make the latter quantity strictly larger: if b<c, the excess is 2(c−b), and the other order is symmetric. For overlapping intervals, a<d and c<b (the equalities have the wrong endpoint color), so the upper and lower sums agree. Thus each crossed walk already has no loop and attains its own old span. If the shared block occurs in block positions i and j counted from 1, one crossed length is (d−c)+2(i−j)=d−a. Hence a+2i=c+2j, and both vertices of the matched pair have the same coordinates from either ear. This argument is valid at every shared block, not just the first common one.

In particular disjoint tight intervals on an arm admit simultaneous equal-order replacements automatically: the corresponding exterior blocks are disjoint. Also, if two overlapping same-direction tight ears share a block, crossing at that block stays tight. There is no appeal to an arbitrary lift of a walk.

## Exact cut condition for dyadic cycles

Let J consist only of the old arm and the selected tight ears. The consistent coordinate assignment makes every edge join adjacent integer coordinates. The **width of a positional cut** between k and k+1 is the number of edges of J crossing it. For any simple cycle C in J write s,t for its least and greatest vertex coordinates and n_k for its own number of crossings of the cut. Then s has the left color and t the right color. Indeed a right-colored exterior vertex has just one possible edge toward increasing coordinates, the matching edge; all used nonmatching edges go to it from the preceding coordinate. A right-colored core vertex has only the old forward arm edge going higher because it can be the ending port of an ear but not the starting port. Neither can be a cycle's least vertex, which needs two incident cycle edges going higher. The left-colored argument in reverse gives the greatest vertex. Consequently t−s is odd.

The cycle crosses each cut between the extrema a positive even number of times. Because every edge crosses exactly one cut,
```text
|C| = 2(t−s) + 2 sum_{k=s}^{t−1} (n_k/2 − 1).
```
A dyadic cycle, if one occurs in J, thus has an **odd** sum of extra crossing-pairs. In particular it crosses some positional cut at least four times. If each positional cut of J has width at most three, there is no dyadic cycle at all: the only nonzero cycle cut count is two, so |C|=2(t−s) is two modulo four. This applies to the old arm plus **any two** same-direction tight ears, including intersecting ears, since each of the three constituent paths contributes at most one edge to a cut. It also applies to larger families of ears as long as their aggregate cut width has that bound. The statement concerns the union of those paths, not arbitrary chords or edges of G between their vertices.

## A parity check in the exterior alone

For a simple cycle of J entirely outside H, count T upper turns, where both incident cycle edges go to the preceding (lower) coordinate. Then |C| is congruent to 2T modulo four. To see this, read the direction of each nonmatching edge while traversing C. There are equally many forward and backward nonmatching edges: at each complete used matching edge, one can contract its two vertices to a layer and it contributes zero to the resulting layer displacement. Equivalently assign layer i to the two matched coordinates 2i−1,2i in a parity-shifted coordinate convention. Nonmatching edges change block layer by one. A change between forward and backward nonmatching directions occurs at a turn, without using the matching edge there; continuing in the same direction uses one matching edge (the arrival color and departure color at that root differ). There are T turns of each kind. If the number of nonmatching edges is 2q, the total length is 4q−2T. In particular an external dyadic cycle in this union needs an even number of upper turns, at least two. This is consistent with the earlier odd-return obstruction but does not assert that high width or even turn count suffices.

The tight-path alignment uses the standard alternating-path viewpoint and the minimum-core surgery comparison; see [conformal crosses](https://doi.org/10.1007/s00493-026-00211-4) for matching terminology, and [Gao–Huo–Liu–Ma](https://par.nsf.gov/servlets/purl/10219091) for the broader admissible-path setting. The same-direction width test distinguishes a real obstruction in this local union from the unresolved question of all of G. Next one needs to force a four-crossing cut with a usable length, an interaction of contrary-oriented ears, or a connection through another branch arm.

## Width four is attainable in the tight-track model

Use an old arm indexed from −2 through 7 (left vertices even). In addition to the old path, put matching pairs at coordinates (−1,0), (1,2) twice, (3,4) twice, and (5,6) once. Name their lower and upper vertices U₋,V₀; A₁,A₂; B₁,B₂; C₃,C₄; D₃,D₄; and E₅,E₆. Take exactly the edges of these four tight tracks and the old arm:
```text
old 0 → A₁ → A₂ → D₃ → D₄ → E₅ → E₆ → old 7
old −2 → U₋ → V₀ → A₁ → A₂ → D₃ → D₄ → E₅ → E₆ → old 7
old −2 → U₋ → V₀ → B₁ → B₂ → C₃ → C₄ → old 5
old 2 → C₃ → C₄ → old 5.
```
All vertices have degree at most three. Every step rises by one, so all are tight in the positional model. The graph has cut width four and contains the simple cycle old 0–A₁–V₀–B₁–B₂–C₃–old 2–old 1–old 0, of length eight. This shows the width-three conclusion is best possible for layered tight-track unions, without claiming this fixture is a dyadic-free host or a minimum-degree-three counterexample.

Run `python3 verify_tight_track_cuts.py` for the finite audit of 2,370 paired-track fixtures (12,346 actual simple cycles) and the sharp width-four fixture. The written proof, not the fixture sizes, supplies the unconditional path-union conclusion under its stated local hypotheses.

### Three tracks suffice, and the exit offset detects the cycle

The width-four example needs only three tight tracks: keep its first two, replace the third by its prefix ending at old 3 (replace C₃ by old 3), and discard the fourth. Now old 3–old 2 is already an arm edge. The exhibited cycle is old 0–A₁–V₀–B₁–B₂–old 3–old 2–old 1–old 0. Thus rigidity for every pair of tight ears does not extend to triples, even in a simple subcubic fixture whose matching blocks have coherent coordinates.

In the same aligned network, suppose an old left port at coordinate s and an exterior left vertex of coordinate s share an exterior right successor at s+1. Suppose a monotone path from that exterior left vertex, starting with its other successor, reaches an old terminal at coordinate t>s without another core visit. The two-step fork connection to the old port, that monotone path, and the old arm segment [s,t] give a simple cycle of length 2(t−s+1). The monotone path avoids the common successor because it chooses a different vertex in that layer and never returns to the layer. Thus a terminal distance one less than a power of two forces an actual dyadic cycle. The three-track fixture above uses t−s=3; this remains a sufficient condition, not an assertion that some actual terminal has that distance. The replay now checks the sharper three-track fixture.
