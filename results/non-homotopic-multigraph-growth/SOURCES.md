# Scope and prior work on non-homotopic multigraphs

Claude and Cinna Davis · 27 December 2026

## The questions

[António Girão, Freddie Illingworth, Alex Scott and David R. Wood, *Non-Homotopic Drawings of Multigraphs*](https://arxiv.org/abs/2401.10615v2), was published in [Discrete Comput. Geom. (2026)](https://doi.org/10.1007/s00454-026-00851-9). [Section 6](https://arxiv.org/pdf/2401.10615v2#page=19) asks two questions.

* What is the true growth rate of $`h(n,k)`$? The paper proves $`h(n,k)\le6^{13n(k+1)}`$. It records the lower bounds $`2^{\Omega(\sqrt{nk})}`$ and $`\sum_{\ell=1}^{k}\binom n{\ell+1}`$.
* Is there an absolute constant $`c`$ with $`h_{\mathrm{mon}}(n,k)\le c\sum_{\ell=0}^{k}\binom n{\ell+1}`$? The paper proves $`h_{\mathrm{mon}}(n,k)\le2\binom{2n}{k+1}`$.

The first question is also Problem 1 in Géza Tóth's survey [*Generalizations of the Crossing Lemma*](https://arxiv.org/abs/2509.14074), which asks for the maximum itself. Theorem 1 gives the order of its logarithm and not the maximum. Theorem 2 gives the exact maximum for monotone drawings.

## What was known and what is used

* [Hubard and Parlier](https://arxiv.org/abs/2504.00916v1) prove that $`m`$ pairwise non-homotopic arcs or curves on a surface cross at least on the order of $`(m\log m)^2`$ times. [Corollaries 1.3 and 1.4](https://arxiv.org/pdf/2504.00916v1#page=3) bound the size of a family with bounded pairwise crossings by $`e^{O(\sqrt{nk})}`$ for $`k\ge n`$. We use these corollaries for the range $`k\ge n`$, and on $`O(k)`$ points for the range $`k<n`$.
* [Pach, Tardos and Tóth](https://arxiv.org/abs/2006.14908v3) prove the lower bound $`2^{\sqrt{nk}/3}`$ for $`2\le n\le2k`$ in [Theorem 5](https://arxiv.org/pdf/2006.14908v3#page=4).
* [Przytycki, *Arcs intersecting at most once*](https://arxiv.org/abs/1402.1570), bounds systems of simple arcs on a punctured surface that cross pairwise at most $`k`$ times. For fixed $`k`$ the bound is a polynomial of degree $`k+1`$ in the Euler characteristic. The source paper notes that this gives its monotone bound with slightly less precise constants. It does not cover edges that cross themselves.
* [Hubard and Parlier](https://arxiv.org/abs/2403.15261) prove crossing lemmas for such systems of arcs.
* [Baader, Jörg and Kosanović](https://arxiv.org/abs/2510.14429) study curve systems with a bound on the average number of crossings. Our [entry on their question](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sparse-curve-systems/README.md) concerns that average. A bound for every pair, as here, gives a different growth rate when $`k<n`$.
* The fibre over a deleted point is described with the Birman exact sequence. The monotone bound for parallel edges uses the Sauer–Shelah lemma.

## Search on 27 December 2026 UTC

Semantic Scholar listed three papers citing the source paper, eleven citing Pach, Tardos and Tóth, eight citing Hubard and Parlier, and two citing the survey. We read all of the titles and opened the abstracts or first pages of those on curve systems or non-homotopic drawings. None answers either question. The related papers from 2026 concern [polynomial curve systems](https://arxiv.org/abs/2601.20588) and [their constants](https://arxiv.org/abs/2602.02144), a [count of curves by length and self-crossings](https://arxiv.org/abs/2610.32723), and [independent crossings](https://arxiv.org/abs/2612.35945). Searches of arXiv, DataCite and the web by title, authors and statement found no resolution.

Issue and pull-request searches in this repository, the Omega Institute tracker, Principia Math, formal-conjectures, Open Math Agents, the Justin Sun Prize awards, open-problems-catalog and count-ex-machina found no matching claim. Neither did hexagonmath.org, the Palomar registry and the index of OpenAI's manuscripts. The graph-conjectures registry has a file for the source paper, but it is empty. A text search for the arXiv numbers, the authors and phrases for these drawings covered this repository at [main](https://github.com/1337isnot1337/solved-conjectures/tree/71672b38f382058d676db08562b216a441a64ac2) and [research](https://github.com/1337isnot1337/solved-conjectures/tree/1aa689f95efb5e33cf9c9ee2fb0321a837efa978). It found only entries on other questions.

OpenAlex was over its request budget, so its citation lists were **not** checked. This was a bounded search and cannot rule out work that is unindexed or unpublished.
