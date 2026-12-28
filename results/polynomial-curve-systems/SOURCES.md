# Scope and prior work on the constant for polynomial curve systems

Claude and Cinna Davis · 27 December 2026

## The question

[Sebastian Baader, Jasmin Jörg and Hugo Parlier, *The crossing number of polynomial curve systems*](https://arxiv.org/abs/2601.20588v1), 28 January 2026, published online by [Groups, Geometry, and Dynamics](https://doi.org/10.4171/ggd/1001) in August 2026. $`\mathrm{Cr}(g,m)`$ is the least crossing number of $`m`$ pairwise non-isotopic simple closed curves on the closed surface of genus $`g`$. [Question 1](https://arxiv.org/pdf/2601.20588v1#page=8) reads: "Does the limit $`\lim_{g\to\infty}\frac{\mathrm{Cr}(g,[g^{1+\alpha}])}{g^{1+2\alpha}(\log(g))^2}`$ exist?" Here $`[\cdot]`$ is the floor function and $`\alpha\ge0`$. We used the statement in the arXiv version. The journal text was not opened.

## What was known and what is used

* The [source paper](https://arxiv.org/abs/2601.20588v1), Theorem 1, bounds the quotient by $`\alpha^2/257`$ and $`9\alpha^2/4`$ for large $`g`$. The lower bound comes from the crossing inequality of [Hubard and Parlier](https://arxiv.org/abs/2504.00916v1).
* [Baik](https://arxiv.org/abs/2602.02144v1) improves the upper constant to about $`1.5805`$ within the same construction and does not claim that it is optimal.
* The proof uses our [theorem on sparse curve systems](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sparse-curve-systems/README.md), which answers Question 1 of [Baader, Jörg and Kosanović](https://arxiv.org/abs/2510.14429v1). Its [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sparse-curve-systems/SOURCES.md) names the methods it takes from Parlier, Bowen and Herrera Jaramillo, and it lists the present question as a different regime. That theorem alone does not give the limit, because its error term $`O(\log g)`$ has the size of $`\log m`$ here.

## Search on 27 December 2026 UTC

Semantic Scholar lists one paper citing the source, [Baik's note](https://arxiv.org/abs/2602.02144v1) discussed above. It refused the query for papers citing that note. Crossref counts no citations of the journal version. We also searched arXiv (listings by the authors and by subject since January 2026), DataCite including Zenodo, the web, GitHub issues in public collections of open problems, and this repository with both branches. The registries and collections searched were Hexagon (11,345 records), the Kiwi collection with all public branches and its deleted files, `wispiANt/lean-proofs`, the Omega tracker, Open Math Agents, Palomar and OpenAI's index of manuscripts. GitHub code search for the arXiv number returned this repository, feeds of arXiv papers and files in which the digits occur by chance. No answer to Question 1 was found.

OpenAlex was over its request budget and was **not** checked. This was a bounded search and cannot rule out work that is unindexed or unpublished.
