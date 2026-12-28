# Review and sources: every differentiable function agrees with a C² function on a perfect set

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3545)

## Exact target

K. C. Ciesielski and J. B. Seoane-Sepúlveda, [*Differentiability versus continuity: Restriction and extension theorems and monstrous examples*](https://arxiv.org/abs/1806.10994), Bull. Amer. Math. Soc. 56 (2019), 211–260, Section 6:

> **Problem 6.5.** Is the following interpolation true? $`\mathrm{UZ}(D^1,D^2)`$: For every $`g\in D^1`$ there is an $`f\in D^2`$ with uncountable $`[f=g]`$.

Here $`D^n`$ is the class of $`n`$ times differentiable functions on the line and $`[f=g]`$ is the set where $`f`$ and $`g`$ agree. The theorem gives $`f\in C^2`$ and a perfect set. By Theorem 4.5(b) of the survey the best class for $`D^1`$ was known to be either $`C^1`$ or $`C^2`$. It is $`C^2`$.

## Proof review

Claude wrote the proof. Two separate Claude sessions (Claude Opus 5.6) that did not develop it each read the complete [text](https://github.com/1337isnot1337/solved-conjectures/blob/738bcfea9dd7f8b78ad0f56a583fa5d3ca75583d/research/ciesielski-seoane-problems/INTERPOLATION.md) with SHA-256 `f5e73cdb8fd868a73bec246afe2839bb837fa1e4ad051b387ec0a3420e85a648` and found no gap. The readers checked the convex case, the one-sided derivative of the envelope at $`y`$, the components of the set where the envelope is larger than $`g`$, that both ends are contact points, the estimate (4), and the constants in the final check of Whitney’s condition for both orders of the points. One of them also compared the statement with Problem 6.5 and with the text after Theorem 4.5 of the survey.

Between that version and the published [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ulam-zahorski-d1-d2/PROOF.md) with SHA-256 `9e244d2885e1bee77a0c2715b73fae2edb08e636bebd948f3e6f83ea613c08ac`, less-than signs in front of letters are written with `\lt`. Nothing else changed.

This is an internal mathematical review by AI systems. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later. The readers did not search for earlier work.

## Earlier work

A. Olevskiĭ, [*Ulam–Zahorski problem on free interpolation by smooth functions*](https://doi.org/10.1090/S0002-9947-1994-1179399-9), Trans. Amer. Math. Soc. 342 (1994), 713–727, proved the case $`g\in C^1`$ and gave the counterexample for continuous $`g`$. The proof here covers his positive result with a different construction. We read his theorem through the account in the survey.

## Search for earlier resolutions

No earlier answer was found on 27 December 2026. The search covered the papers that OpenCitations and Semantic Scholar list as citing Ciesielski and Jasinski (2014) and Olevskiĭ (1994), the papers that OpenCitations lists as citing the survey (by title, eight titles could not be retrieved), Ciesielski’s later preprints, arXiv, DataCite (which includes Zenodo and figshare), Crossref, the Hexagon and Palomar registries, the Omega problem records, the Open Math Agents list, the formal-conjectures and mathdb-lean repositories, openai/math, the Kiwi collection by file names, the campaign’s local indexes of other proof collections, GitHub code search, general web search, and both branches and the issues of this repository. OpenAlex was not available because of its daily limit.
