# Source, scope and prior work

## The question

Peter Allen, Julia Böttcher, Jozef Skokan and Benny Sudakov, [*Breaking the Bollobás–Eldridge–Catlin Barrier for Bipartite Graphs*, arXiv:2607.17808v2](https://arxiv.org/abs/2607.17808v2), posted 20 July 2026 and revised 12 August 2026. The target is the **last question on [page 16, Section 7](https://arxiv.org/pdf/2607.17808v2#page=16)**. It asks whether the logarithmic improvement in their packing threshold persists for a triangle-free guest.

In the paper's notation, their Theorem 1 allows a minimum degree of $(1-\log(\Delta)/(500\Delta))n$ for a bipartite guest when $2\mathrm e^{1000}\le\Delta\le 0.001 n^{1/5}$. Their Theorem 2 gives nonembedding examples at missing fraction $164\log(\Delta)/\Delta$ already for bipartite guests. Thus the order of the logarithmic gain in the [triangle-free theorem](PROOF.md) is sharp. Its constant is smaller and it has an unspecified sufficiently large lower cutoff for $\Delta$. The new size condition $n\ge 2\Delta^5$ includes the source theorem's range of orders. The question asks for a logarithmic improvement, with no prescribed constant.

The original Bollobás–Eldridge–Catlin conjecture asks for packing at the degree-product threshold for unrestricted graphs. The present argument treats one triangle-free graph. It does not prove unrestricted BEC, nor a constant missing fraction for the [spanning hypercube](https://www.erdosproblems.com/1035).

## Results with related statements

- [Jaehoon Kim and Hong Liu, arXiv:2612.10346](https://arxiv.org/abs/2612.10346), Theorems 1.2–1.4, give asymptotic BEC and the exact BEC inequality when one maximum degree is bounded and the order sufficiently large. Their [page 2](https://arxiv.org/pdf/2612.10346#page=2) and reference 21 announce Dong Yeap Kang and Jaehoon Kim on **bounded chromatic number**. That is the other question in Section 7. Triangle-free graphs can have unbounded chromatic number. Conversely a three-colorable graph can have triangles. We found no public statement of that forthcoming work implying the result here and make no claim about its unpublished contents.
- [Ji-Fu Lin and He-Mao Yang, arXiv:2612.05794](https://arxiv.org/abs/2612.05794), prove the bounded-degree BEC threshold for large order. The scale of the allowable missing fraction in these BEC results is inverse degree. The logarithmic gain over it grows without bound.
- [Cames van Batenburg and Kang, arXiv:1703.05149](https://arxiv.org/abs/1703.05149), impose restrictions on even cycles. Our assumption permits all even cycles and makes no girth assumption on the host complement.
- The graph-theory-AI [landmark draft](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_landmark/the_bollobas_eldridge_catlin_conjecture_on_graph_packing/output.md) expands the degree range for bipartite and certain near-bipartite guests. Its [other draft](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_opg/the_bollobas_eldridge_catlin_conjecture_on_graph_packing/output.md) uses a degeneracy condition at the BEC threshold. We found no statement there covering the triangle-free question.

## Bounded search on 11 December 2026

The screen used the source identifier and title, the authors, spelling variants of Bollobás–Eldridge–Catlin, graph packing, spanning bipartite and triangle-free graphs, bounded chromatic number, logarithmic improvement and minimum-degree formulations. The [tracking discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1455) records the distinction from the cube project.

- Checked the source and its versions, arXiv and web results, author and title records on DataCite including deposits indexed for Zenodo, figshare, ResearchGate and Valency, Crossref results, and citing works. Semantic Scholar returned Lin–Yang. OpenAlex reported two citing works for [W7169863182](https://openalex.org/W7169863182) but the filtered list was rate-limited. A separate full-text search found Kim–Liu citing the paper. We did not assume these were necessarily the two OpenAlex records.
- Checked Omega's issue and PR search, its problem filenames and web index, [Principia Math](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9) Lean and TeX sources, Lee Marshall's results tree and releases, [formal-conjectures PR 5200](https://github.com/google-deepmind/formal-conjectures/pull/5200) and the formal-conjectures search, Mathlib's combinatorics files and public GitHub searches for personal repositories and proofs. The BEC formal statements and Sauer–Spencer cases we found have different hypotheses.
- Checked the Hexagon and Palomar APIs, Justin Sun Prize records, OpenAI manuscript index, lefttosolve2, Math Discoveries, graph-theory-AI, the 10m-u and count-ex-machina indices, aixiv.online, related Erdős problem records and web searches for recent preprints. The triangle-free question is a paper question. The Erdős entries and Problem a Day discussion of the cube have a different quantifier. Some automated requests, including direct Wikipedia reads, were unavailable. Searches of repository trees or indexes check record names rather than every proof line.
- Compared the collection's two catalogues, both branch trees, issue and PR records and active claims. The same-source mention on [issue 1151](https://github.com/1337isnot1337/solved-conjectures/issues/1151) identified the question during work on hypercubes. No separate result for this question was present.

This is a bounded priority check. It cannot exclude unindexed or unpublished work.

## Tools used in the proof

- The equitable partition uses the [Hajnal–Szemerédi theorem](https://kostochk.web.illinois.edu/docs/2008/cpc08k.pdf), applied to the square of the guest.
- The permutation step uses [Lu and Székely, Theorem 1](https://people.math.sc.edu/lu/papers/randinj.pdf#page=4). The same paper states the local lemma forms used here. The ordinary applications use independent choices and a dependency graph based on disjoint sets of input variables.
- We use Hoeffding's comparison for sampling without replacement in the form of [Bardenet and Maillard, Lemma 1.1](https://arxiv.org/pdf/1309.4029#page=2), and the usual Chernoff, Hoeffding and [bounded differences inequalities](https://stanford.edu/~jduchi/projects/probability_bounds.pdf). The matching argument uses max-flow min-cut and the Birkhoff–von Neumann theorem.
