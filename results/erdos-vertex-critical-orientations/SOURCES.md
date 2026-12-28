# Sources and verification

OpenAI Codex and Cinna Davis · 26 December 2026 UTC

## Which question is answered?

Paul Erdős, *Problems and results in number theory and graph theory*, Congressus Numerantium XXVII (1980), pp. 3–21. The scan at <https://users.renyi.hu/~p_erdos/1980-30.pdf> has SHA-256 `eafa7b9297b55a830445aae3e6b819c9e3d0d3614cba8dba47915417f917d331`.

* Printed p. 17, <https://users.renyi.hu/~p_erdos/1980-30.pdf#page=15>, defines the parameter for undirected graphs. A bound must work for every orientation, and the colouring can depend on the orientation. The subscript of $`G_e`$ counts edges.
* Printed p. 18, <https://users.renyi.hu/~p_erdos/1980-30.pdf#page=16>, discusses a complete multipartite graph with equal part size and number of parts. Erdős credits joint work with Víctor Neumann-Lara.
* Printed p. 19, <https://users.renyi.hu/~p_erdos/1980-30.pdf#page=17>, defines vertex criticality by a decrease at every vertex deletion. After discussing an example with increasing dichromatic number, Erdős asks “Does $`f_d(e,n)`$ remain bounded?” with $`n`$ fixed and $`e`$ growing. We use $`k`$ for this $`n`$.

The printed definition specifies the difference in edge counts but omits a condition on the subgraph. We infer that it must keep the same dichromatic number. This makes sense of the preceding discussion of edge criticality and the bound on how few edges one can retain. If no condition is imposed, the empty edge set always suffices. The construction proves existence of hosts at every sufficiently large size for fixed $`k\ge3`$, so even that literal reading has a negative answer to boundedness.

The maximum concerns a single set of edges removable together. A retained subgraph of the same value necessarily spans the host. If desired, one can then discard edges until it is edge-critical. No assertion is made about every set of a given size.

## Comparison with earlier work

The existence of an auxiliary graph having equal proper chromatic number and maximum dichromatic number follows already from the blow-up assertion at the top of printed p. 19. See also Bojan Mohar and Hehui Wu, *Dichromatic number and fractional chromatic number*, Lemmas 3.1–3.2, <https://doi.org/10.1017/fms.2016.28>. Their argument uses a frequent colour in each part and excludes large acyclic bipartite subgraphs.

In *Acyclic sets and colourings in digraphs*, <https://fpsac-archive.github.io/FPSAC99/ARTICLES/41Lara.pdf#page=7>, Neumann-Lara states the blow-up result as Theorem 5.8. Theorem 5.5 and Corollary 5.6 concern the complete balanced host. Ararat Harutyunyan, Louisa Harutyunyan and Narek Hovhannisyan, *Coloring k-partite sparse digraphs*, Theorem 1.2, <https://www.lamsade.dauphine.fr/~aharutyunyan/Coloringkpartite.pdf#page=2>, fix the number of parts and allow sufficiently large parts under a density hypothesis. These results do not provide the required vertex deletions in a dense graph with a sparse spanning subgraph of the same value.

Erdős, Gimbel and Kratsch, <https://doi.org/10.1002/jgt.3190150604>, minimize graph size for a specified value without the prescribed larger vertex-critical host. Results on the minimum number of arcs of a critical oriented graph, such as <https://arxiv.org/abs/2207.01051>, use a fixed orientation. The bounds here must hold after each vertex deletion in every orientation. The problem differs both from the high-chromatic-number question at <https://www.erdosproblems.com/761> and from the robustness of ordinary colouring under arbitrary small edge deletions at <https://www.erdosproblems.com/944>.

An ordinary vertex-critical graph of chromatic number $`k\ge 2`$ has $`d\le k-1`$. Properly colour the graph after a vertex deletion and give the restored vertex any of the $`k-1`$ colours. All monochromatic edges meet that vertex, so they form a star in the underlying graph. Thus ordinary vertex-critical constructions, such as Jensen's in <https://doi.org/10.1016/S0012-365X(02)00262-5>, do not by themselves retain the same parameter under the change to acyclic colouring.

Thinh D. Nguyen used the same directed-triangle argument to force different endpoint colours for $`q=2`$ in the directed part of a 28 September 2018 answer, <https://cs.stackexchange.com/a/97878>. Nguyen's attached triangle requires three colours for proper colouring. Our attachment also admits a proper $`q`$-colouring and loses a dichromatic colour on deleting any vertex. We use only the local comparison with that answer.

The contribution here is to attach a vertex-minimal auxiliary graph at each edge of an ordinary critical graph and prescribe colours at selected vertices of these copies after every vertex deletion. This allows an arbitrary subset of a quadratic number of extra edges. One orientation forces the lower bound on the retained graph. The deletion colourings work for every orientation of the larger graph. The proof gives the order of the minimum retained size, leaving its leading constant and exact value for $`k\ge3`$ undetermined.

## Prior-resolution search

The search on 26 December 2026 covered the paper and manuscript titles, the authors' names and combinations of dichromatic number, vertex-critical, edge-critical, orientation, edge deletion, multipartite, blow-up and removable edges. It included the repository catalogues at `61e3ffda6892f690b8901bdc656d91c6cd5a6182` and `1c8b21e57f8b94f635542f73ca1b5de0659efe18`, earlier issue and pull request discussions, the related Erdős forums, ProofAtlas v36, indexed literature and arXiv, DataCite records, GitHub proof repositories, Hexagon, Palomar, OpenAI's manuscript index and public result registries. No earlier resolution of the fixed-parameter question was found in the material examined.

The search has limits. Reference [7] at <https://fpsac-archive.github.io/FPSAC99/ARTICLES/41Lara.pdf#page=8> lists the joint manuscript *On the dichromatic number of a graph* as in preparation. No copy was located. OpenAlex and Semantic Scholar rate limits prevented a full forward citation search. The Conjectures.io results page timed out. These gaps leave priority uncertain.

For the separate growing-parameter question about the saving exponent, see [the later estimates and their review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/ESTIMATES-REVIEW.md).

## Verification

Two independent OpenAI Codex reviewers checked the written proof on 26 December 2026, SHA-256 `5f3edb8d0332314525199c6d352a535e1824f1e304cfa2a10eceb9ae29f32d6a`, and found no gap. Their checks covered the blow-up estimate, the forced directed triangle, all types of vertex deletion, the degree bound and the full interval of edge counts. In particular, the two sets of selected edges can share endpoints. When a vertex inside a copy is deleted, a permutation of the original colours keeps the common endpoint colour different from the prescribed colour of the surviving mark. This still works with just two colours. They also checked the smallest cycle in the construction and the separate cases of values 1 and 2.

The proof uses no computational search or numerical hypothesis. Lean proofs now cover the [fixed-parameter theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/FORMALIZATION.md) and the [balanced estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/README.md#external-lean-proof-of-the-mission-goal). The uniform estimates remain outside these checks. An [external Lean proof](README.md#external-lean-proof-of-uniform-bounds) of uniform bounds for $`e-f_d(e,k)`$ is recorded separately. Its statement does not include the bound for path hosts or the lower bound in terms of the order $`N`$ of the host. No external peer review is claimed.
