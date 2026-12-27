# An 8/5 bound when the remaining color-line graph is triangle-free

Let J be a finite disjoint union of properly edge-colored cycles of length at least four, with each color occurring at most twice in total. Let ρ be the largest size of a rainbow matching, vc the minimum vertex cover size and k the number of alternating bichromatic four-cycles. Delete those k components. Suppose the color-line graph H of what remains is triangle-free. Thus H has one vertex per remaining edge, with adjacency for a shared endpoint or color. Then

```math
\mathrm{vc}(J)\le 2k+\frac85(\rho-k).
```

This extra hypothesis holds for colored cycles arising from the full set of triangles of a graph, by the repeated-color path closure in <https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-further-investigations/main.md#L593-L601>. In that representation a path with successive colors r,s,r must close to a four-cycle with last color s. Every triangle of H would give such a path, and all these four-cycles have already been removed. The assertion also extends to the same graph-derived setting with paths when the nonnegative edge weights sum to one at each vertex and to at most one for each color. Take the edges of weight one first. They form a rainbow perfect matching on the paths and on any cycles with a zero edge, paying their exact vertex cover cost. Their colors cannot occur on any surviving positive edge.

## Proof

The graph H consists of designated cycles, one for each remaining component of J, plus a matching. The deleted four-cycles used no colors outside themselves, so its independence number is ρ−k. Write h for the sum over the designated cycles of the ceiling of half the cycle length, so h = vc−2k. On any union of whole designated cycles with n vertices its contribution is at most 3n/5.

We use Theorem 7 of Cames van Batenburg, Goedgebeur and Joret at <https://arxiv.org/pdf/1911.12471v2#page=4>. If H contains none of the six graphs in their Figure 1 as a subgraph, its independence number is at least 3n/8. This suffices since (8/5)(3n/8) = 3n/5.

Otherwise remove the vertices of such a subgraph F, solve on the remainder and extend. The two graphs on 14 vertices and the one on 22 are cubic. The graph on 11 and the two on 19 have one vertex of degree two and all others of degree three, as recorded on p. 3 of the same paper. Since H is subcubic, F is induced and there is at most one edge from F to the remainder. No designated cycle crosses such a cut. We can therefore iterate this removal while preserving whole cycles. When extending an independent set we avoid the degree-two vertex in F if present.

The independence bound of Dvořák, Sereni and Volec, <https://arxiv.org/pdf/1301.5296v3>, gives at least 5/14 of the vertices in any triangle-free subcubic graph. Apply it after discarding the one possible boundary vertex of F, then round up. For orders 11, 14 and 19 this yields at least 4, 5 and 7 vertices respectively, against contributions to h of at most 6, 8 and 11. For order 22 we get at least 8 vertices. It remains to show that the contribution in this case is at most 12.

## The 22-vertex exception

The graph in Figure 1 is the generalized Petersen graph with outer edges aᵢaᵢ₊₁, inner edges bᵢbᵢ₊₅ and spokes aᵢbᵢ, with indices modulo 11. To check the identification, the GraphML for F₂₂ in the authors' source archive <https://arxiv.org/src/1911.12471v2> uses the following node numbers, omitting the prefix n and starting at index zero.

```text
a    0   7  13   4   3  17  16  10  11  18  15
b   20   6  12   5  21  14   2   9   8   1  19
```

A contribution of 13 would require four odd designated cycles. Each has length at least five, so the lengths must be 5,5,5,7. Every pentagon uses two spokes, since both layers are eleven-cycles and spokes form a matching. Of its other three edges, one is outer and two are inner. Indeed two outer steps and one inner step cannot sum to zero modulo 11. By rotation the pentagon is therefore on a₀,a₁,b₁,b₆,b₀.

Deleting it leaves the following cycle of length 17 and the six chords listed below. In the lists, a10 means the vertex of type a with index ten.

```text
cycle   a10 a9 a8 b8 b3 b9 b4 a4 a3 a2 b2 b7 a7 a6 a5 b5 b10
chords  a3-b3   a4-a5   a7-a8   a9-b9   b2-b8   b4-b10
```

A spanning collection of cycles in this remainder must omit a perfect matching on the twelve chord endpoints, since precisely those vertices have degree three. The vertices b10, b2, a5 and a7 each have both cycle neighbors outside those twelve. Thus their chords must be omitted. The four still unmatched endpoints induce the path a3,b3,b9,a9, forcing the last two chords to be omitted as well. The unique spanning collection of cycles is the displayed seventeen-cycle. This excludes 5,5,5,7 and proves the required bound.

## Sharpness in the abstract class

Take two seven-cycles with edges indexed by residues modulo seven in cyclic steps of one and two respectively. Give both edges of each index the corresponding color. The color-line graph is triangle-free, since the only edges between the two cycles form a matching. Its independence number is five. An independent triple in the first cycle has indices i,i+2,i+4 in some rotation. They exclude three consecutive vertices of the second cycle, leaving a four-vertex path with independence number two. If the first cycle contributes at most two, the second contributes at most three. Taking indices 0,2,4 on the first and 6,3 on the second attains five. The two cycle covers cost eight.

This proves sharpness for the abstract class with triangle-free color-line graph. Realizability of this equality example by graph triangles is not asserted. The unrestricted problem <https://www.erdosproblems.com/167> remains outside the argument.

## Comparison with unrestricted triangle covers

For the graph-derived application, the vertices of J are the permitted edges B of a graph G. Two such edges are joined for each graph triangle they form, and their color is its third edge, outside B. Every triangle is assumed to have exactly two edges in B. The degree and color multiplicity bounds therefore put each edge of G in at most two triangles. Haxell, Kostochka and Thomassé call these graphs flat. Their Theorem 2 at <https://perso.ens-lyon.fr/stephan.thomasse/liste/packplanar.pdf#page=2> gives the stronger coefficient 3/2 for unrestricted triangle covers of flat graphs without four-cliques. It allows purchasing edges outside B. Here vc counts only covers contained in B.
