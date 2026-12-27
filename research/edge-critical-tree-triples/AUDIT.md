# Sources and checks for triple expansions of edge-critical trees

## Exact and stability questions

Xizhi Liu, Jialei Song and Long-Tu Yuan define the expansion and three covering parameters on [page 2 of arXiv:2310.01736v2](https://arxiv.org/pdf/2310.01736v2#page=2). The second remark after [Theorem 1.2 on page 3](https://arxiv.org/pdf/2310.01736v2#page=3) asks whether the exact value extends to the class defined by $`\tau(T)=\sigma(T)`$ and the existence of an edge whose deletion lowers $`\sigma`$. Their [concluding remarks](https://arxiv.org/pdf/2310.01736v2#page=30) single out the extension of Theorems 1.3 and 1.10 on stability. The proposed exact value fails in both problems. Both stability statements extend when $`t=\sigma(T)-1\ge1`$. I used the October 2024 preprint for the wording and checked the [July 2025 journal abstract](https://link.springer.com/article/10.1007/s40304-024-00429-y). The journal text was behind a subscription.

* The tree has 14 vertices, 13 edges, cover and crosscut numbers three, and independent cover number seven. It falls outside the proved strongly edge-critical case.
* [Füredi and Jiang, Theorem 4.3](https://arxiv.org/pdf/1505.03210#page=6) assume uniformity at least four. Here each edge receives exactly one new vertex.
* [Kostochka, Mubayi and Verstraëte](https://arxiv.org/abs/1402.0544) give the asymptotic leading term for forests. The extra $`3(n-20)`$ triples preserve that term. Our example also differs from a family meeting a fixed pair by only $`O(n)`$ triples.
* [Chi and Yuan](https://arxiv.org/abs/2206.05162) count edges in graphs avoiding tree blow-ups. The second maximum in our general theorem counts triangles. [Lv and coauthors](https://arxiv.org/abs/2210.11914) treat triangles for paths and cycles of length three.
* [Theorems 1.2](https://arxiv.org/pdf/2310.01736v2#page=3) and [1.5](https://arxiv.org/pdf/2310.01736v2#page=5) of Liu, Song and Yuan give the exact values in our range when $`\tau_{\rm ind}(T)=\sigma(T)`$. The case of strict inequality is where we prove new eventual formulas. The proof does not give all the coefficients explicitly. The results do not address the anti-Ramsey question.

## Mathematical review

### Short counterexample

The [short proof](https://github.com/1337isnot1337/solved-conjectures/blob/0d506a5f2ebc123f934e3dc2e69338e2e9e7212b/research/edge-critical-tree-triples/PROOF.md) has SHA-256 `d4a7a534f2006658edd472176e1e43663c093dc471c354f76ae41ce67f0686ac`. On 27 December 2026 three independent readers, one using OpenAI Codex and two using Gemini, checked the entire written argument against pages 2–3. All three confirmed the weaker hypothesis, the independent cover calculation, the matching bound in each link and the strict excess. They checked embeddings as ordinary subhypergraphs. In particular the new vertex of the middle triple cannot be either image of a center. None reported a mathematical gap. The argument uses no computation.

For a direct check of the count, set $`m=n-8`$. The first type contributes $`m(m-1)+m`$ and the second $`15m`$. The difference from $`(m+6)^2`$ is $`3m-36`$. It vanishes at $`n=20`$ and increases by three at every step. The proof still excludes the expansion for $`n\ge27`$, when the host has enough vertices to accommodate it.

### Sharp value and uniqueness

Three independent readers, one using OpenAI Codex and two using Gemini, checked all four sections of the [exact proof](https://github.com/1337isnot1337/solved-conjectures/blob/c16a9a0bef66ed478026afb6c6d3cc85236b99de/research/edge-critical-tree-triples/EXACT.md), SHA-256 `a5b8e4a8c8daba8b96d88418536b36c633ddc29e52e68f13c4bd135ceee1aa41`. They checked the hub’s exceptional triple, the matching constraint at each vertex, the count by heavy pairs, the disjointness of the supports, the bound on the exceptional set and the two remaining degree sequences. The matching bound uses the [Tutte–Berge formula, Theorem 2](https://courses.grainger.illinois.edu/cs598csc/sp2010/Lectures/Lecture7.pdf#page=1). The calculation on eight and nine vertices is by hand. No mathematical gap was reported.

Two clarifications in the publication copy make explicit that at most 79 vertices are excluded when completing 40 heavy pairs and that the bound outside the largest support refers to the pairs counted by $`m_2`$. Reversing these two wording changes recovers the reviewed file. The publication digest is `763de5e5dbeb041707dc4728e323d6189681d76e077e177ca80ce488f0136d9e`.

### Stability and eventual formulas

Two independent readers, one using OpenAI Codex and one using Gemini, checked the complete [general argument](https://github.com/1337isnot1337/solved-conjectures/blob/f24edb963dad393ece40bb7cbe7ca3f79007accb/research/edge-critical-tree-triples/STABILITY.md), SHA-256 `2a002781cdf6bf21cb71d75b5af752bc71c6d2d52ea4cfc7b7585f3882609288`. The review covered pages 3–6 and 30 of the cited paper, the repeated forest, disjoint choices in the three bipartite embeddings, the order of the limits in the shadow bound and the deduction of stability. It also covered the exceptional-vertex losses, the replacement of profile classes by repeated copies, rounding on the two parities and the linear excess in the graph example. Neither reader found a mathematical gap.

The publication digest is `ec1a776324320dd8711f8c08e203f544fcdab148b288ba0c70556ce82116c787`. The only changes specify that the leaves of the pruned tree lie in $`I`$ and use GitHub-compatible TeX for the two extremal-number operators. Reversing them recovers the reviewed file. No computation or formal verification enters these proofs.

## Earlier work checked on 27 December 2026

I searched by author, source identifier, the theorem number, critical edges, crosscuts, double stars, tree expansions in triple systems, triangle blow-ups, shadow inequalities, stability, finite templates and linear errors.

* The repository searches covered [main](https://github.com/1337isnot1337/solved-conjectures/tree/eb3111ad26719e8fbd6a23841d1442097b9c7ed0), [research](https://github.com/1337isnot1337/solved-conjectures/tree/4d6d12e7d89d3d3d86a4337bd73068cc999a1b2d), issues and PRs in both states. Our answers to [Hou and Wang’s even case](https://github.com/1337isnot1337/solved-conjectures/issues/3159) and [shared-neighbor case](https://github.com/1337isnot1337/solved-conjectures/issues/3164) treat different degree hypotheses in larger uniformities. [Zhou, Zhao and Yuan](https://arxiv.org/abs/2601.09244) give generalized Turán estimates for, among other examples, several classes of forests.
* I checked the authors’ later papers, [Liu’s publication list](https://xliu2022.github.io/), arXiv and DataCite, including Zenodo, figshare, ResearchGate and Valency records. [OpenAlex](https://openalex.org/W4412926766) lists the paper. The detailed OpenAlex and Semantic Scholar citation queries were rate-limited. I searched the title, identifier and author combinations separately.
* I checked the [Omega problem list](https://github.com/the-omega-institute/trureturing/tree/8ad6bb3e94bb5eb7db407d39bcaff411e14bf398/Problems), [Principia](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9), Mathlib, Google DeepMind’s formal conjectures, Open Math Agents, the Justin Sun Prize, personal repositories and [Lee Marshall’s releases](https://github.com/LeeMarshall1113/ai-math-results/releases). The independent [alvinhhh](https://github.com/alvinhhh/solved-conjectures/tree/9c4fb3b806daf0e9069c4cc319da0bf0d17bc75b) and [Kiwi](https://github.com/aadrianvv/kiwi-math-slopdrop/tree/445650e66fc7b0d0820f1601bf4938e8b31c83d9) catalogues yielded no matching answer.
* The search also covered graph-theory-AI, Count Ex Machina, Open Problems Catalog, [OpenAI’s manuscript collection](https://raw.githubusercontent.com/openai/math/main/CONTENTS.md), [Math Discoveries](https://mathdiscoveries.org/), [Hexagon](https://hexagonmath.org/api/v1/works?q=expanded%20trees&per_page=100), [Palomar](https://data.palomar-registry.org/api/v1/results?q=expansions%20of%20trees), and indexed forums, preprints and social posts. Conjectures.io did not load directly. I found no corresponding numbered Erdős problem.

The 27 December metadata snapshots covered 289 Principia titles, the Omega and Mathlib catalogues, local issues, the independent result lists and unsolved-science PR titles. The combinations “critical tree” and “expan tree” gave 34 and 12 matches respectively, chiefly on random trees. I checked the titles. None was this question. Searching Hexagon also by the authors’ names gave one [flag-algebra report](https://arxiv.org/pdf/2612.04793), on other topics.

These bounded searches found no previous resolution. They cannot establish exhaustive priority.
