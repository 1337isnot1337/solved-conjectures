# Density obstructions for six-critical graphs

[Issue 1387](https://github.com/1337isnot1337/solved-conjectures/issues/1387) concerns [Erdős 917(ii)](https://www.erdosproblems.com/917). Is every six-chromatic graph on $`n`$ vertices in which deleting any edge lowers the chromatic number bounded above by $`(1/4+o(1))n^2`$ edges? See [Erdős 1969, p. 28](https://users.renyi.hu/~p_erdos/1969-13.pdf#page=2). The lower coefficient follows from Dirac's join of two odd cycles.

**Comparison on 29 December 2026.** [Conrules’s `density_3021`](https://github.com/Conrules/Erdos-917/blob/5589c73e26ea3f53514afbcf3999c21dc71a0ed1/Erdos917/Density3021.lean#L28-L32) gives an upper coefficient of $`0.3021`$ under the edge-deletion hypothesis. The [theorem guide](https://github.com/Conrules/Erdos-917/blob/5589c73e26ea3f53514afbcf3999c21dc71a0ed1/THEOREMS.md#L19-L23) also lists the strict-critical version. We checked the declarations without rebuilding the project. The earlier search notes below give the bounds available at their respective dates. The partition obstructions here concern additional structure. The gap to $`1/4`$ remains.

## Sparse cross pairs for every fixed $k\ge6$

[The new partition theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-917-six-critical/NO-TRIPLE.md) concerns graphs of chromatic number $k$ in which every edge deletion lowers that number. Fix $\alpha,p>0$. For some $c>0$ and all sufficiently large orders, whenever $k-3$ disjoint parts of size at least $\alpha n$ each leave at most $cn$ vertices outside, two different parts contain subsets of size at least $cn$ each with edge density below $p$ between them. Internal edges are unrestricted.

In particular three large parts in the six-color question cannot have positive density bounded away from zero on all large subpairs, even when the bound depends on the scale. First a sampled set of vertices and neighborhood equations rule out two parts with sublinear matching number. For six colors the remaining two large matchings force most pairs of outside vertices to avoid sharing their colors. A linear system propagates a change from one endpoint of the deleted edge through a bipartite subgraph. The resulting recoloring contradicts criticality.

A separate reader checked the full argument, including the exceptional pairs, the source in the linear system and the boundary after recoloring. The December 27 literature check included the works listed below and specific searches for positive cross densities, lower regular pairs and multipartite obstructions. I found no prior exclusion of this form in the material inspected. This leaves the unrestricted edge bound open.

## The original cross-defect bound

**Partial theorem.** Partition any such graph into three sets and an exceptional set of size $`s`$. Let $`a`$ be the smallest ordinary part size. Let $`d`$ be the largest number of nonneighbors any vertex of an ordinary part has in a single other ordinary part. Then

```math
a\lt 6(d+1)+2s.
```

Consequently, with three parts of linear size and $`s=o(n)`$, the maximum defect is linear and **quadratically many** cross edges are missing. There is no hypothesis on edges inside any part. The estimate still allows graphs with more than $`n^2/4`$ edges.

[Proof, including the higher-color extension](PROOF.md) · [Finite check of the counting lemma](check_rank.py)

## Three quasirandom cross pairs

Suppose three linear-sized parts cover all but $o(n)$ vertices and each pair has a limiting density $p$ with $e(X,Y)=p|X||Y|+o(n^2)$ uniformly on its subpairs. [Two of the three densities have sum at most one](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-917-six-critical/QUASIRANDOM.md), regardless of the internal graphs. Consequently the quarter bound holds in this setting if the parts span only $o(n^2)$ internal edges. There is no lower bound on the smallest of the three cross densities.

A [finite empty rectangle theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-917-six-critical/RECTANGLE.md) deals with incoming degrees above one half by a fixed margin, without assuming quasirandomness. Two of the parts must contain linear-sized subsets with no edges between them. The argument handles a third color in the witness rectangles by ordering deleted edges according to their common neighbors in the remaining part.

Separate readers checked the finite theorem and the extension to unequal densities. A December 27 search including [Conrules's updated bound of 0.304](https://github.com/Conrules/Erdos-917/tree/94ca2f41229e10cc4ce3c8d0a09991f1b2d42228) found no matching statement in the material inspected. The specific partition hypotheses remain essential to the proofs here.

## Three parts with unequal degree thresholds

Take three linear-sized parts covering all but $`o(n)`$ vertices. Fix $`\varepsilon>0`$. The [stronger degree theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-917-six-critical/THREE-QUARTERS.md) rules out the following combination for large orders. Every vertex in either other part sees a fraction at least $`3/4+\varepsilon`$ of the first part, and the corresponding fractions into the second and third parts are both at least $`2/3+\varepsilon`$.

In a coloring after a cross edge is deleted, a private color occurs in just one of the three parts. A decision tree counts restrictions of the colorings without the requisite private colors. Each branch accounts for many new neighbors in a fixed part. Only linearly many deleted edges can be exceptional. An internal edge in the second or third part would then force a large independent set with too few witnesses in the first part and the exceptional set.

The [earlier sampling proof](https://github.com/1337isnot1337/solved-conjectures/blob/938688d149842d79eddec74c06e0d082ba853701/research/erdos-917-six-critical/THREE-QUARTERS.md) used a three-quarter threshold for all three parts. It already implies that for every $`\varepsilon>0`$ a positive proportion of the vertices of some part miss at least a $`1/4-\varepsilon`$ fraction of another. For equal parts this improves the $`1/6-o(1)`$ maximum-defect fraction above.

Separate readers checked the sampling and decision tree proofs, including the exceptional cases and the final counting argument. A December 27 search for related bounds, including the sources cited below, found no prior result of this form. The exponent $`3/4`$ in Yu's work concerns the order of the defect, a different quantity.

## At the balanced threshold

The [second argument](THRESHOLD.md) applies to three disjoint sets of size $`t`$ missing only $`o(t^2)`$ cross edges. It forces at least $`t-o(t)`$ vertices outside. When the outside has size $`t+o(t)`$, the total number of edges is at most $`(1/4+o(1))n^2`$. The rank argument yields two matchings and makes the remaining triangles countable by fixing one endpoint for many different edge deletions. The proof includes internal and outside edges. [Small checks](check_threshold.py) test the triangle count and the finite extremal lemma.

## Almost complete cuts

Suppose a cut into two parts $`A,B`$ misses $`M`$ cross edges. Put $`d=\lfloor\sqrt M\rfloor+1`$. If the smaller part has at least $`10d`$ vertices, then the number of internal edges on either side is at most $`9d`$ times its order. In particular for two linear parts and $`M=o(n^2)`$ we obtain $`e(G)=|A||B|+o(n^2)`$. No hypothesis on either induced graph is needed.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-917-six-critical/HARMONIC.md) propagates a proposed color change through a fixed bipartite subgraph. It uses a linear system on this subgraph to track an obstruction at any of the exceptional vertices. A second set of linear conditions deals with a light color that can vary from one deletion to another. The [finite check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-917-six-critical/check_harmonic.py) uses rational row reduction. It passed on 256 bipartite graphs, 22,936 proper assignments, 80,533 possible conflicts with exceptional vertices and 63 two-color column splits.

A second reader independently checked the proof, including the signs in the propagation, the choice of the bipartite subgraph, the witness counts and the dimension calculation. This check covered the written argument only. The result concerns one class of cuts and leaves the general edge asymptotic open.

The December 27 search included the recent [Nistal manuscript for nine or more colors](https://aixiv.online/pdf/2612.05555), [Lopez's bound of 0.306](https://github.com/Javilop/erdos-917-six-critical/tree/cf69e974d538e08b63554f0f883edaa8167073c5) and [Conrules's reported bound of 0.3045](https://github.com/Conrules/Erdos-917/tree/ee25d2c5050b4fcded7cbb29dd4c09c9b32d7b96). The proof credits the related positive propagation in the last source. I found no earlier two-part theorem of the form above in the papers, registries or repository work I could inspect. Access to the forum and the forward citation lists was incomplete.

## Source and scope

[Yi Yu, December 3, 2026, Theorem 1](https://doi.org/10.5281/zenodo.24802080) establishes a defect of order at least $`n^{3/4}`$ with three linear parts and no exceptional vertices. The heavy colors, two small covers and witness neighborhoods below are Yu's. The new step bounds the dimension of the span of the **entire family** of edge certificates. It replaces the summation of bridge counts over separate pairs of witnesses. This also handles an exceptional set of sublinear size.

The [Luo–Ma–Yang upper bound](https://arxiv.org/abs/2301.01656) leaves a gap above one quarter. [Gu's construction](https://hexagonmath.org/pdf/2612.00037v1) and the [nine-color counterexample](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-917-critical-graphs/PROOF.md) do not settle six. The latter has a different use here. For every fixed $`k\ge7`$ it supplies graphs almost wholly covered by $`k-4`$ independent sets joined completely to one another. Our obstruction excludes even asymptotically complete joins of $`k-3`$ linear parts covering all but a sublinear set. For six colors the join of two odd cycles supplies the two parts, with internal edges allowed.

The [source audit](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-917-critical-graphs/REVIEW.md) includes the six-color searches and limits. An additional search on December 11 for the six-critical cross-defect question, rank, bridges, linear defects and three-part configurations, including the [formal upper-bound target](https://lefttosolve.com/p/Erdos917.erdos_917.parts.ii), found no prior linear bound. This is a self-checked research note. There is no independent review or Lean formalization. The full problem remains open in this search.

The threshold argument was checked against the same literature, including a December 11 refresh of the forum, proof claims, six-color and cross-part searches and the [earlier audit](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-917-critical-graphs/REVIEW.md). I found no matching result in that search. Its extremal lemma is an existing special case of [Allen, Böttcher, Hladký and Piguet](https://arxiv.org/abs/1403.3801). No reduction from unrestricted density to the required three sets is claimed.
