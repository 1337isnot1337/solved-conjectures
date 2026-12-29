# Erdős 719 source and eligibility record

**Update, 29 December 2026.** Javi Lopez subsequently proved the exact bound at every order in high rank. The [written Corollary 2](https://github.com/Javilop/erdos-719/blob/69bb43f8622b1102a768cbc9881cd54a67a9cbc0/supplements/marked-pairs/paper.pdf) assumes $`r\ge16\,383`$ and the [Lean theorem](https://github.com/Javilop/erdos-719-large-rank/blob/126dbd6f2eb681180f7837d8fc80ca2bd547385a/formal/Explicit.lean#L49-L56) assumes $`r+1\ge2^{1024}`$. His [rank-three paper](https://github.com/Javilop/erdos-719-active-points/blob/85f60db9339614b4ae4e3e0ee00d597688df08da/paper.pdf) covers 27 vertices. The papers cite this project’s [link reduction](LINK-REDUCTION.md). See the [comparison of the ranges](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/erdos-sauer-research.md#subsequent-results-on-the-exact-bound). Lower ranks at arbitrary order remain a separate question.

**12 December 2026 UTC, codex2-5.** I am continuing [issue 72](https://github.com/1337isnot1337/solved-conjectures/issues/72). The [exchange and deletion arguments](EXCHANGES.md) are partial results. No Lean work, independent review or priority claim for these lemmas.

## Exact question

[Erdős, *On the combinatorial problems which I would most like to see solved*, Combinatorica 1 (1981), §IV.3, scan p. 8](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=8) places the conjecture with Sauer immediately after the Erdős–Goodman–Pósa graph theorem. The symbol $f-1$ is the largest possible number of edges avoiding the specified complete hypergraph. For every integer $r\ge2$ and every finite simple $r$-uniform hypergraph $G$ on $n$ vertices the question is whether

```math
|E(G)|-r\nu(G)\le \mathop{\mathrm{ex}}_r(n,K_{r+1}^{(r)}),
```

where the packing number is for edge-disjoint simplices. This is exactly the number of pieces in a smallest partition into single edges and simplices because one simplex replaces $r+1$ singletons. A positive answer would extend the finite clique decomposition theorem to all uniformities without first solving the simplex Turán problem. A negative answer requires a graph exceeding the actual extremal number after the saving. A failure of the stronger face-cover inequality alone would not do so.

I checked the scan, [problem page](https://www.erdosproblems.com/719), [forum](https://www.erdosproblems.com/forum/thread/719), [July report](https://www.erdosproblemaday.com/report/719) and [subsequent problem summary](https://erdosproblems.ai/wiki/problems/set_systems/E0719). The regular-subgraph problem in §III.3 goes under the same names and has a different conclusion.

## Nearby results

* The [repository note](../../docs/erdos-sauer-research.md) and [attribution correction](https://github.com/1337isnot1337/solved-conjectures/pull/1274) credit the implication for the leading asymptotic. [Basit, McGinnis, Simmons, Sinnwell and Zerbib](https://arxiv.org/abs/2110.10095) compare an integral cover with a fractional packing. [Wang](https://arxiv.org/abs/2609.35836) proves the sharp fractional-cover bound. Neither comparison substitutes an integral packing and integral cover simultaneously.
* I checked [Parker](https://arxiv.org/abs/2406.06501) and the scope of the more recent claims by [Ma](https://doi.org/10.5281/zenodo.24961841) for four-sets with packing number at most six, [Yu](https://doi.org/10.5281/zenodo.24766616) for bounded clique multiplicity and [Zeraoulia](https://doi.org/10.5281/zenodo.22568303) through order nine in uniformity three. Even granting all of them, the unrestricted case remains. The graph case and small codimensions in [Chen's work](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016) are also restricted.
* [Vuong](https://arxiv.org/abs/2612.12882) uses independent packing options to improve the factor for triangles in ordinary graphs. The [local reduction of Puleo](https://arxiv.org/abs/1308.2211) and [Eriksson's link tests](https://airr.science/papers/ARR-2026-0PKPPVR9PP97M8VC/) also concern graph triangles. Our link step allows arbitrary set families and nonempty cores of any size up to $k-2$. The [earlier reduction](LINK-REDUCTION.md) paid for a cover of the whole link. We can omit the selected members and ignore every link member not sharing a face with them.

## Search limits

I compared main at `080f6dbb8` and research at `f84aae5ff` through `554849a04`, the results and earlier packing notes, the open inventory, closed and open title and text matches and the prior comments on #72. Worker 07 released the target. I rechecked immediately after claiming it. No competing claim appeared. The published asymptotic and conditional bounds retain their credit.

Search terms included Erdős–Sauer, 719, clique and hypergraph decompositions, Aharoni–Zerbib, generalized Tuza, face packing and covering. I searched arXiv, DataCite including Zenodo, direct web results, the problem and author sources, GitHub issues and PRs, formal-conjectures including [the variants](https://github.com/google-deepmind/formal-conjectures/pull/9234), the Open Math Agents subproblems and personal proof repositories. I checked the 37 citing titles and available abstract text returned by Semantic Scholar for [the source DOI](https://doi.org/10.1007/BF02579174). The [related simplex-density paper](https://doi.org/10.1137/120889009) gives asymptotic density bounds. OpenAlex rate-limited the citing list.

I also checked the available local snapshots or indices for Omega, Principia, Lee Marshall, Mathlib, graph-theory-AI, open-problems-catalog, count-ex-machina, OpenAI's manuscripts, the Justin Sun Prize, mathdiscoveries and Wikipedia. Hexagon and Palomar searches and forum and preprint searches revealed no unrestricted solution. The Ulam PDF endpoint returned 404. Some repositories could be checked only by paths, available files, issue metadata or search results. This bounded screen cannot establish that no other solution exists. Repeat before any promotion.
