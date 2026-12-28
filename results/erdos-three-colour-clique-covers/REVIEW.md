# Review of the three-colour clique covering theorem

OpenAI Codex and Cinna Davis · 26 December 2026

## The printed question

D. de Caen, P. Erdős, N. J. Pullmann and N. C. Wormald, *Extremal clique coverings of complementary graphs*, Combinatorica **6** (4) (1986), 309–314, <https://doi.org/10.1007/BF02579256>. The question is the final suggestion in the concluding remarks. It has no problem number in the paper.

* Page 309 defines $`\mathrm{cc}(G)`$ by covering the **edges** with complete subgraphs. The separate function $`\mathrm{cp}(G)`$ requires each edge to occur exactly once. <https://users.renyi.hu/~p_erdos/1986-06.pdf#page=1>
* Page 313 assumes that $`G_1,G_2,G_3`$ are edge-disjoint and have union $`K_n`$. The authors first discuss $`\mathrm{cp}(G_1)+\mathrm{cp}(G_2)`$ and refer to the pentagon in Figure 3. Then they switch to covering numbers for **all three** classes. They attribute the leading estimate $`(1+o(1))2n^2/5`$ to L. Pyber. <https://users.renyi.hu/~p_erdos/1986-06.pdf#page=5>
* The word “Perhaps” at the foot of p. 313 introduces the formula at the top of p. 314. <https://users.renyi.hu/~p_erdos/1986-06.pdf#page=6>

```math
\max\{\mathrm{cc}(G_1)+\mathrm{cc}(G_2)+\mathrm{cc}(G_3)\}
=2n^2/5+5.
```

The three graphs retain the edge decomposition condition. For example, three identical balanced complete bipartite graphs would each need a separate clique per edge, but such a triple is inadmissible. Colouring each edge by its unique graph gives precisely the problem in §1 of the proof. A colour may be absent. Requiring all three colours to occur gives the same eventual maximum, since the pentagon construction uses all three.

**Name in the byline.** The scan and the bibliographic record at <https://api.crossref.org/works/10.1007/BF02579256> print N. J. Pullmann. References [3] and [4] on p. 314 use N. J. Pullman. The latter spelling appears on the cited paper with H. Shank and W. D. Wallis, <https://doi.org/10.1017/S0004972700005414>. We preserve the printed 1986 byline and searched both spellings.

The page images were checked in the six-page scan at <https://users.renyi.hu/~p_erdos/1986-06.pdf>. Its SHA-256 is `28d0a71b90b829cbae81879b0d1d374725f0a787ff0f9b109b71115af8816e16`. The extracted text loses characters in the final formula.

## Rounding and the order of the graph

The paper gives no floor, divisibility restriction or threshold in the final suggestion. The large-order qualification earlier on p. 313 belongs to a two-graph result. The theorem in this manuscript makes two choices explicit.

* For $`n=5q+r`$, the difference between $`2n^2/5`$ and the balanced crossing count is $`r(5-r)/10`$. At residues 0 through 4 the differences are $`0,2/5,3/5,3/5,2/5`$. Thus the floor is forced by the extremal partition. Rounding to the nearest integer would give one too many at residues 2 and 3.
* A restriction on the order is necessary even when $`5\mid n`$. Theorem 4 of R. E. Greenwood and A. M. Gleason, *Combinatorial Relations and Chromatic Graphs*, Canadian Journal of Mathematics **7** (1955), 1–7, <https://doi.org/10.4153/CJM-1955-001-4>, gives a three-colouring on 16 vertices without a monochromatic triangle. Their cosets of cubic residues are the cosets of the order-five subgroup used in §1. See pp. 4–5, <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/BF0DEBC881488344266BCD77CBBCD86B/S0008414X00030091a.pdf/div-class-title-combinatorial-relations-and-chromatic-graphs-div.pdf#page=4> and <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/BF0DEBC881488344266BCD77CBBCD86B/S0008414X00030091a.pdf/div-class-title-combinatorial-relations-and-chromatic-graphs-div.pdf#page=5>. Deleting zero leaves 105 edges, each requiring its own clique. The trivial upper bound of one clique per edge proves the exact maximum at 15. The proposed expression gives 95.

The theorem establishes the printed equality on all sufficiently large multiples of five. It gives the eventual integer maximum for each remaining residue class. It supplies neither a least threshold nor a table of the smaller maxima.

## Checks on the proof

OpenAI Codex reviewed the mathematical argument in two separate passes. One checked the weighted bound, the passage to a five-part core and the hypotheses used afterwards. The other checked the attachment argument, the exact cost comparison, the classification and the example at order 15. The following points explain the main checks. Section numbers refer to the proof.

### The weighted count in §§2–3

A marked edge costs one clique and two paired edges together cost one. For uniform vertex masses on $`p`$ vertices, the ordered sum in the lemma is $`2\sum_{i\lt j}w_{ij}/p^2`$. This accounts for the change from $`4/5`$ to $`2/5`$. In the minimum support argument the formula $`d_i=2\lambda-1+x_i`$ for the marked mass holds on the support clique. It need not hold at the other vertices.

The two local colours can depend on the vertex. In particular the nonblue marked edges from $`A`$ to $`B`$ need not be red. Two at the same endpoint in $`A`$ would force their ends in $`B`$ to agree on the unique second colour, since their mutual edge exists and cannot be blue. This is why the weighted estimate still applies with three colours available globally.

The gap argument allows supports of unbounded size. The mass missed by a heavy vertex, excluding itself, is $`1-\sigma-2x_i`$. It tends to zero when $`\sigma\to3/5`$ and $`x_i\to1/5`$. This forces the two matching partners used to extract five vertices of positive limiting mass. The subsequent degree argument takes place on the original vertex set with a small number of deletions. It does not infer large degrees from the size of the support.

At current order $`p`$, deleting a vertex of weighted degree $`w`$ decreases the deficit by $`4p/5-2/5-w`$. The lemma remains valid after deletions with the original weights. The bound $`3D/(\epsilon n)=o(n)`$ therefore applies before the order could fall to $`n/2`$. The five-clique is found after this step. At most $`10\epsilon p`$ remaining vertices can have weight sum below four to it, because each loses at least half a unit.

### Which triangles may be used?

The pairing in §3 is maximal among pairs that can share a triangle in the **original** colouring. A third edge covered earlier is still available. If one checked only triangles of the uncovered graph, two marked red edges with a previously covered red third edge could escape detection. That would invalidate the proof that the interiors of the five sets are green.

In §4 the fractional grouping is applied to a limiting vector. Rounding down five pair counts loses fewer than five pairs. Further reductions are bounded by the sum of the actual positive overloads, which is $`o(n)`$. The two groups for each request have equal size, so a maximal matching leaves the same number on either side. If nonempty, one unmatched set consists entirely of exceptions at any unmatched vertex on the opposite side. The uniform bound at the end of §3 makes this loss $`o(n)`$ even for groups selected after seeing all neighbours of the outside vertex.

A total limiting cost of four forces four full coordinates in distinct parts. The fifth part can still contain neighbours of either colour. The definition of type leaves exactly that part free.

### The exact comparison in §§5–6

The matching of nongreen internal edges must have maximum cardinality. On a four-vertex path the middle edge alone is a maximal matching, yet its endpoints have distinct unmatched neighbours. The augmentation in §5 rules this out for a maximum matching.

When a matched edge $`uv`$ is used with many vertices $`z`$, each triangle replaces just the two crossing cliques on $`uz,vz`$. One endpoint of every replaced edge is matched and the other is unmatched. This identifies the generating pair uniquely. The internal edge $`uv`$ can belong to all those triangles. The net saving per pair, divided by $`n`$, is at least $`2/5-4/100-1/5-o(1)=0.16-o(1)`$, so the claimed $`1/10`$ works even for one pair. For a positive number $`f`$ of untyped vertices the available margin after charging their edges is at least

```math
nf\left(\frac{\gamma}{2}-\frac{2f}{5n}-\frac{1}{nf}\right).
```

This is positive eventually even at $`f=1`$. When $`f=0`$ the two balanced counts agree exactly.

Finally, a green matching between each pair of parts alone would still permit a green triangle on three parts. Conversely, a green star with two leaves in the same second part makes a triangle without using three parts. Both restrictions are needed. Once imposed, no crossing edge can lie in a monochromatic clique of order at least three, which also rules out saving an internal clique by covering edges of two parts together.

## Related results and limits of the search

The citation on p. 313 points to L. Pyber, *Clique covering of graphs*, Combinatorica **6** (1986), 393–398, <https://doi.org/10.1007/BF02579265>. We rely on de Caen and coauthors for the attribution of the three-colour leading estimate. Our proof derives the bound it needs directly. The exact two-colour sum for a graph and its complement concerns a different maximum.

Henry Liu and Teresa Sousa study partitions of an arbitrary edge-coloured graph into single edges and monochromatic triangles. See Theorem 1.7 at <https://www.cantab.net/users/henry.liu/mono%20Kr.pdf#page=5>. With two colours the eventual extremal cost is $`t_5(n)`$. Applying this to the union of two colour classes leaves the third class uncovered. That class alone can require more than five cliques, for instance when it is a matching of size six.

Cummings, Král’, Pfender, Sperfeld, Treglown and Young identified the same family in Theorem 2 and Corollary 3 of their paper on minimising monochromatic triangles. See <https://arxiv.org/pdf/1206.1987#page=2>, <https://arxiv.org/pdf/1206.1987#page=3> and <https://doi.org/10.1016/j.jctb.2013.05.002>. Their rule permits a green matching between each pair of parts provided the changes introduce no new monochromatic triangle. A green triangle meeting two parts would use two edges of the same matching. A triangle meeting three parts uses three recoloured edges, exactly the case excluded by the remaining condition in our construction.

Hong Liu, Oleg Pikhurko and Maryam Sharifzadeh, *Edges not in any monochromatic copy of a fixed graph*, Corollary 1.10, <https://doi.org/10.1016/j.jctb.2018.07.007> and <https://pikhurko.github.io/E/LiuPikhurkoSharifzadeh19jctb.pdf#page=6>, give the eventual maximum $`t_5(n)`$ for the number of edges outside every monochromatic triangle in a three-colouring. At equality those edges form the balanced complete five-partite graph. Hence every monochromatic triangle must lie in one of its parts. The sum of the five internal triangle counts in the complete parts is already the minimum in Corollary 3 of Cummings and coauthors. Their theorem therefore identifies all such colourings. Conversely, all members of their family have precisely the crossing edges outside every monochromatic triangle when the parts have at least three vertices.

For the cover problem these crossing edges force individual cliques. An upper bound on their number leaves the cost of covering all other edges to be determined. In §3 a marked edge can itself lie in a monochromatic triangle.

Csilla Bujtás, Akbar Davoodi, Laihao Ding, Ervin Győri, Zsolt Tuza and Donglei Yang, *Covering the edges of a graph with triangles*, <https://doi.org/10.1016/j.disc.2024.114226>, use triangle-independent edge sets in studying covers by edges and triangles. See their bound (2) and the count of edges left singly covered, <https://dirros.openscience.si/Dokument.php?id=28913&lang=eng#page=2> and <https://dirros.openscience.si/Dokument.php?id=28913&lang=eng#page=5>. The marking rule here uses that condition in each colour, and the weighted lemma couples the colours through the restriction at each vertex.

The search on 26 December 2026 covered the source title and DOI, the author names, Pyber, sums of clique covering numbers, three-colour edge covers, triangle-independent sets and related decomposition theorems. The Semantic Scholar query <https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/BF02579256/citations?fields=title,abstract,externalIds,publicationDate&limit=1000> returned eleven citing titles. Five had abstracts available. The checks also covered arXiv, DataCite, indexed GitHub material, both repository branches and issue history, selected formal libraries and public problem registries.

These searches located no earlier proof of the eventual integer formula for the cover number or of the necessity of this family for the cover objective. Unavailable full texts and abstracts, rate limits and gaps in indexing limit that finding. The search does not establish priority. The mathematical checks are internal reviews of a written argument. There has been no Lean verification or external refereeing. This describes the written proof. External Lean proofs of [the maximum](README.md#external-lean-proof-of-the-mission-goal) and of [the equality condition](README.md#external-lean-proof-of-a-mission-statement) are recorded separately and were not part of these reviews.
