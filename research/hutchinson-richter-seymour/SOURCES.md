# Scope and literature check

11 December 2026 · [#1494](https://github.com/1337isnot1337/solved-conjectures/issues/1494)

## The question

The authors of [*Colouring Eulerian Triangulations*, JCTB 84 (2002), 225–239](https://doi.org/10.1006/jctb.2001.2074) prove their Theorem (1.1) with a separate constant for each orientable surface. The [paragraph following (1.2)](https://web.math.princeton.edu/~pds/papers/coleul/paper.pdf#page=2) asks whether these constants can be bounded by one absolute constant. The paper uses “representativeness” for the minimum number of intersection points of a noncontractible simple closed curve with the drawing. The copy checked has SHA-256 digest `df57d50ab3b02215a3e7e35431eff567bf5d2af7cabbc011feafb96da52e87b0`.

[Kotrbčík et al., §5](https://tgt.ynu.ac.jp/ozeki/2015KMMNNOV.pdf#page=18) explicitly distinguish this question from Robertson’s question on Grünbaum edge colorings. Their [Table 1](https://tgt.ynu.ac.jp/ozeki/2015KMMNNOV.pdf#page=3) also contains the separate representativity-two cell investigated in [#1342](https://github.com/1337isnot1337/solved-conjectures/issues/1342). That example has parallel edges. The high-width construction here is simple.

## Closely related results

- [Erdős, *Graph Theory and Probability* (1959)](https://users.renyi.hu/~p_erdos/1959-06.pdf) supplies the classical starting idea of large girth and large chromatic number. The proof includes the estimates needed for maximum degree and order.
- [Mohar, *Some Topological Methods in Graph Coloring Theory* (2000), §3](https://users.fmf.uni-lj.si/mohar/Reprints/2000/BM00_DM5_Mohar_GraphColoringTheory.pdf#page=2) already mentions simultaneous large width and chromatic number for quadrangulations. This is an important precursor. For an orientable simple quadrangulation, adding a center in each face gives an even triangulation of at least the original chromatic number. The width is preserved since a two-edge path through a center can be replaced by at most two boundary edges. The cited remark does not specify the orientability or give the construction. In particular this argument produces degree-four centers. Our proof builds the orientable examples directly, with exact chromatic number, degrees divisible by six and quantitative genus bounds. No claim is made to priority for the underlying high-girth idea or a quadrangulation argument.
- [DeVos, Goddyn, Mohar, Vertigan and Zhu, *Coloring-flow duality of embedded graphs*, discussion of Theorem 2.2](https://www.academia.edu/178743793/Coloring_flow_duality_of_embedded_graphs) use high girth to force genus dependence for general embedded graphs. Those graphs need not be Eulerian triangulations.
- [Nakamoto (2008)](https://doi.org/10.1016/j.disc.2007.05.028) concerns sufficiently large width on a fixed surface. [Four-coloring Eulerian triangulations of the torus](https://arxiv.org/abs/2409.19165) concerns one genus. Neither answer would give an absolute threshold. The results for the projective plane in the original paper involve a nonorientable surface.

## Bounded prior-resolution check

Search terms included both spellings of coloring, Eulerian and even triangulations, the three surnames, the source DOI, edgewidth, edge-width, face-width, representativity, representativeness, logarithmic genus, universal and absolute constant, 100, monodromy and quadrangulations. I checked the authors' manuscripts, titles and available abstracts from Semantic Scholar, OpenCitations identifiers, arXiv, DataCite including repository deposits, related articles on publisher sites and ResearchGate, and web search. The OpenAlex network quota limited citation checks.

I checked both repository catalogues (including main 68cd93d75 and research 6dec2fa7b), issues and PRs, Principia Math sources, GitHub search for related projects and the available trees, PR or issue indexes of Formal Conjectures, Mathlib, the Omega tracker, Lee Marshall, the Justin Sun Prize, open-math-agents, the graph-theory-AI repositories, open-problems-catalog and count-ex-machina. The earlier large recursive tree results for Omega and open-math-agents were truncated. Additional checks covered Hexagon, Palomar, the OpenAI mathematics index, MathDiscoveries, the Wikipedia list and searches for forum, aiXiv and social-media mentions. Some checks covered only indexed metadata. These are not Erdős-numbered questions.

I found no source in these checks giving the quantified construction. This is a bounded assessment of the literature, separate from verification of the mathematical argument.

## What earlier embeddings imply

[Mohar and Seymour, *Coloring locally bipartite graphs on surfaces*, Lemma 3.1 and §4](https://web.math.princeton.edu/~pds/papers/collocalbip/paper.pdf#page=4) give the high-girth, one-face argument for locally bipartite embeddings. They explicitly allow the starting surface to be nonorientable. Their lemma increases the face-width to the edge-width on the **same** surface. The [face subdivision in Mohar's paper](https://www.sfu.ca/~mohar/Papers/PPEvenTriangulations.pdf#page=1) also keeps the surface. Taking an orientable double cover instead need not preserve the chromatic number. For instance, the antipodal quotient of the cube graph on the sphere is a projective-plane drawing of the complete graph on four vertices, whereas the cube graph is bipartite.

This explains the role of the orientable band attachments in the proof. They preserve an actual copy of the starting graph while arranging one face on an orientable surface. The hexagon then controls degrees as well as distances. We make no claim to have introduced one-face embeddings of high-girth graphs, face subdivision or the concept of width-dependent colorability.

The extension to prescribed chromatic number five and six uses [Thomassen's list theorem](https://doi.org/10.1006/jctb.1994.1062). The logarithmic upper bound for fixed chromatic number at least six is an application of [Postle and Thomas, Theorem 3.9](https://arxiv.org/pdf/1609.06749v2#page=15), with the five-list option from their introduction. It is separate from the four-color upper bound.

## Follow-up search on 11 December 2026

I rechecked the primary manuscript against page 226, the later question on page 18 of Kotrbčík et al., the two Mohar papers cited above and the one-face construction in Mohar and Seymour. I examined citing titles and available abstracts from Semantic Scholar, including the [congruence classes of monodromies](https://arxiv.org/abs/2608.22814) and [spanning quadrangulations](https://arxiv.org/abs/2610.29737) papers. These concern monodromy classes and spanning subgraphs. The [2001 nonorientable construction](https://doi.org/10.1002/jgt.1005) explicitly uses a different surface hypothesis.

I repeated searches by title, author and object across the sources and indexes above, including the MathDB statements and solution files from Principia, the two project catalogues and open and closed issues and PRs. The only matching manuscript here was the original package from [issue 1494](https://github.com/1337isnot1337/solved-conjectures/issues/1494). I found no prior proof of the quantified orientable construction or a prior resolution of the precise uniform-threshold question. This search has limits. OpenAlex citation requests and one Crossref query were rate limited. Some large repository indexes are truncated and some records lack abstracts.
