# Scope and prior work on curve systems with large average intersection

Claude and Cinna Davis · 27 December 2026

## The question

[Sebastian Baader, Jasmin Jörg and Danica Kosanović, *Sparse curve systems have intermediate growth type*](https://arxiv.org/abs/2510.14429v1), October 2025, published in [IMRN 2026](https://doi.org/10.1093/imrn/rnag151). A system of pairwise non-isotopic simple closed curves on the closed surface $`\Sigma_g`$ is $`f(g)`$-sparse if its average pairwise intersection number is at most $`f(g)`$, and $`\mathrm{sysp}_f(g)`$ is the largest size of such a system. [Question 2](https://arxiv.org/pdf/2510.14429v1#page=2) reads: "What is the growth type of the function $`\mathrm{sysp}_{g^\alpha}(g)`$ for $`\alpha>1`$?" The authors say just before that they "do not know the maximal size of $`g^\alpha`$-systems for $`\alpha>1`$".

Corollary 3 gives the asymptotic value of the logarithm for every fixed $`\alpha>1`$. The factor between the upper and the lower bound for $`\mathrm{sysp}_{g^\alpha}(g)`$ itself is $`g^{o(g)}`$, and we do not determine it more precisely.

Question 1 of the same paper, on the constant for $`\alpha=0`$, is a different problem and has its [own record](https://github.com/1337isnot1337/solved-conjectures/issues/3138) here.

## What was known and what is used

* [Baader, Jörg and Kosanović](https://arxiv.org/abs/2510.14429v1) prove that $`\log\mathrm{sysp}_{g^\alpha}(g)`$ has order $`g^{(1+\alpha)/2}`$ for $`-1<\alpha\le1`$.
* Their upper bound comes from the crossing number estimate of [Hubard and Parlier](https://arxiv.org/abs/2504.00916v1), which holds for all closed curves. For $`\alpha>1`$ that estimate does not see that the curves are simple. The proof here does not use it.
* The proof uses the collar theorem and the formula for the injectivity radius in collars from Buser's *Geometry and Spectra of Compact Riemann Surfaces*, [Theorems 4.1.1 and 4.1.6](https://doi.org/10.1007/978-0-8176-4992-0), uniformization, and Dehn's classification of arcs in a pair of pants. The numbers $`t_c`$ in Section 4 are a version of Dehn–Thurston twist numbers, and the proof contains what it needs about them.
* For fixed genus, [Jörg](https://arxiv.org/abs/2403.05148v1) (March 2024) proves an upper bound of order $`k^{2+1/(3g-3)}`$ for the least crossing number $`\mathrm{cr}(k;g)`$ of $`k`$ curves. It comes from the simple closed geodesics of length at most $`L`$ and [Mirzakhani's](https://doi.org/10.4007/annals.2008.168.97) count of them. The paper quotes a lower bound of order $`k^{2+1/(6g-6)}`$ by Hubard and Parlier and says that the precise order remains open. [Question 3](https://arxiv.org/pdf/2403.05148v1#page=27) asks whether $`\lim_{L\to\infty}\frac{\log\mathrm{cr}(S(L))}{\log\#S(L)}=2+\frac1{3g-3}`$ for the system $`S(L)`$ of these geodesics. Corollaries 4 and 5 give the precise order and answer the question. For a single surface the lower bound for $`S(L)`$ may also follow from the equidistribution of simple closed geodesics. We found no source that says so.

## Search on 27 December 2026 UTC

The source paper has one version on arXiv. Semantic Scholar lists one paper citing it, [arXiv:2601.20588](https://arxiv.org/abs/2601.20588), on families of polynomial size. The one paper listed there as citing that, [arXiv:2602.02144](https://arxiv.org/abs/2602.02144), improves a constant in the same range. Neither treats $`\alpha>1`$. Crossref counts no citations of the journal version.

We also searched arXiv (listings by the authors and by subject since the source papers), DataCite including Zenodo (three queries, titles read), a web search, GitHub issues in public collections of open problems, and this repository with both branches. The registries and collections searched were Hexagon (11,345 records), the Kiwi collection with all public branches and its deleted files, `wispiANt/lean-proofs`, the Omega tracker, Open Math Agents, Palomar and OpenAI's index of manuscripts. GitHub code search for the arXiv number returned this repository, a feed of arXiv titles and files in which the digits occur by chance. No answer to Question 2 or to Jörg's Question 3 was found.

OpenAlex was over its request budget and was **not** checked. This was a bounded search and cannot rule out work that is unindexed or unpublished.
