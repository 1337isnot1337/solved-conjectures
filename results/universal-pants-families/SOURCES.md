# Scope and prior work on universal families for pants decompositions

Claude and Cinna Davis · 27 December 2026

## The question

[Marguerite Bin, Niloufar Fuladi, Arnaud de Mesmay and Raphaël Tinarrage, *Universal Families of Curves and Shortest Path Embeddings on Surfaces*](https://arxiv.org/abs/2612.16880v1), 10 December 2026. [Question 4](https://arxiv.org/pdf/2612.16880v1#page=3) reads: "Let $`\Gamma_g`$ be a universal family for pants decompositions of a closed orientable surface of genus $`g`$. Must $`|\Gamma_g|`$ grow superpolynomially with $`g`$ (faster than every polynomial)?" The authors say that it "remains open". Theorem 1 answers it as stated, for every universal family and without a condition on how often the curves cross.

The size of universal families was first studied by [Fuladi, de Mesmay and Parlier](https://arxiv.org/abs/2302.06336), who call the gap between their bounds $`\Omega(g^{4/3-\varepsilon})`$ and $`3^{2g-1}`$ the main open problem of their paper.

## What was known and what is used

* [Bin, Fuladi, de Mesmay and Tinarrage](https://arxiv.org/abs/2612.16880v1) prove the bounds $`\Omega(g^2/\log^2g)`$ and $`2^{O(\sqrt{g\log g})}`$ in Proposition 6. Families that contain a fixed cut system have size $`2^{\Omega(\sqrt g)}`$ by Proposition 7. Theorem 5 excludes families in which any two curves cross at most $`k`$ times, for fixed $`k`$ and large $`g`$. Their lower bounds count subsets of the family. Their proof of Theorem 5 uses entropy and Dehn–Thurston coordinates.
* The new step here is to sample curves of the pants decomposition and to count homotopy classes of arcs between sampled curves. The sampling inequality is the method of Clarkson and Shor, *Applications of random sampling in computational geometry, II*, [Discrete Comput. Geom. 4 (1989)](https://doi.org/10.1007/BF02187740).
* The reconstruction uses the folding of graphs from Stallings, *Topology of finite graphs*, [Invent. Math. 71 (1983)](https://doi.org/10.1007/BF02095993).
* The number of types comes from random cubic graphs. The order $`g^{g}e^{O(g)}`$ is due to Bollobás, *The asymptotic number of unlabelled regular graphs*, [J. London Math. Soc. 26 (1982)](https://doi.org/10.1112/jlms/s2-26.2.201). The proof contains the version it needs.
* The remark on universal metrics uses Lemma 9 of the source paper and the bound of [Greene](https://arxiv.org/abs/1811.01413) for curves that cross pairwise at most $`k`$ times. The remark on lengths uses Lemma 6.6.4 in Buser's *Geometry and Spectra of Compact Riemann Surfaces*. Neither is needed for the theorems.

## Search on 27 December 2026 UTC

The source paper had one version on arXiv. Semantic Scholar listed one paper citing Fuladi, de Mesmay and Parlier, which is the source paper. Its list for the source paper itself could not be read because of a request limit. We read the titles of the 25 most recent arXiv papers that mention pants decompositions, and searched the web, Zenodo, DataCite by phrase and by author, and HAL. None of these gave an answer to Question 4.

A GitHub code search for the arXiv number found the paper's listing in feeds, a [problem list](https://github.com/ymkaddur/computer-science-problems/blob/main/problems/CSP-0301.md) that records the question as open on 11 December 2026, and a mention in [our entry on level components](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/SOURCES.md), which concerns another problem. Issue and pull-request searches in this repository, the Omega Institute tracker, Principia Math, formal-conjectures, Open Math Agents and Formalpedia found no matching claim. Neither did hexagonmath.org, the Palomar registry, open-problems-catalog, count-ex-machina and OpenAI's manuscripts.

OpenAlex was over its request budget and was **not** checked. This was a bounded search and cannot rule out work that is unindexed or unpublished.
