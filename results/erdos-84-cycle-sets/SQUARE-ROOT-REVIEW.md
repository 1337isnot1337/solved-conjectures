# Source, scope and review of the square-root bound

## Questions

[Erdős, Some recent problems and results in graph theory](https://doi.org/10.1016/S0012-365X(96)00044-1), Discrete Mathematics 164 (1997), 81–85, item 5, equation (6), attributes the cycle-set questions to Erdős and Faudree. [The source notes](https://erdosproblems.ai/wiki/library/ramsey_theory/erdos_1997_some_recent_problems_results_graph_theory) and [Erdős problem 84](https://www.erdosproblems.com/84) give the context. [Verstraëte](https://mathweb.ucsd.edu/~jverstra/numcyc.pdf) proved $`f(n)=o(2^n)`$. The question about the limit of $`f(n)/2^{n/2}`$ is still open.

Our two quantitative targets come from Rajko Nenadov, *Improved bound on the number of cycle sets*, Combinatorial Theory 6 (1) (2026), paper 17, [DOI](https://doi.org/10.5070/C66165704), [journal Section 6 on pp. 10–11](https://escholarship.org/content/qt4k75b3z7/qt4k75b3z7_noSplash_48ba392d3575ac7fd4d9d970f5b57e4e.pdf#page=10), [preprint v2](https://arxiv.org/html/2501.09904v2#S6). We compared the final paper and preprint. Both identify the logarithmic loss in Theorem 1.1, the corresponding problem for Lemma 4.2, and the difficulty of counting spectra of sparse graphs with long cycles.

* We get $`f(n)\le 2^{n-\Omega(\sqrt n)}`$ for arbitrary simple graphs, improving the saving $`\Omega(\sqrt n/\log^{3/2} n)`$ in Theorem 1.1. We count link sets after excluding spectra with short certificates. The proof does not require a minimum degree assumption.
* For Hamiltonian graphs on $`n`$ vertices with at least $`n+p`$ edges, $`p\ge(\log_2 n)^9`$, we get a covering family of weight $`2^{-\Omega(\sqrt p)}`$, improving the exponent $`\Omega(\sqrt p/\log n)`$ in [Lemma 4.2, p. 5](https://escholarship.org/content/qt4k75b3z7/qt4k75b3z7_noSplash_48ba392d3575ac7fd4d9d970f5b57e4e.pdf#page=5). The exponent is best possible up to absolute factors in the feasible range by the consecutive-block example already noted by Nenadov. This optimality statement applies to the covering problem alone.

The certificate and greedy array arguments build directly on Sections 3–5 of that paper. Our proof uses a median decomposition, pairs disjoint groups of savings, encodes the links at a cut by lists in sum and difference coordinates, and extends the encoding off a longest cycle by a maximal matching. The local encoding deals with the sparse case that would still remain after optimizing Lemma 4.2 alone.

## Bounded search on 27 December 2026 UTC

We searched by the paper, author, arXiv and DOI identifiers, logarithmic and square-root improvements, Hamiltonian graphs, spectra and sets of cycle lengths, the problem number and the proposed bounds. The search included the author's [publication list](https://sites.google.com/view/rajkon/home), arXiv, DataCite records including Zenodo, figshare and ResearchGate, Semantic Scholar citing papers, GitHub repositories, issues and pull requests, and the project and theorem registries below.

* The recent papers of [Chen, Hao and Shan](https://arxiv.org/html/2612.39949v1) and [Li, Yu and Zhou](https://arxiv.org/html/2612.40843v1) concern lower bounds on the number of lengths in an individual graph. An arbitrary collection of many lengths in a graph does not by itself supply a small family of sets with the required total weight.
* [Botsford's first](https://doi.org/10.5281/zenodo.22966207) and [second paper](https://doi.org/10.5281/zenodo.24356011) concern lower bounds and restricted constructions. [The repository's Botsford project](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/botsford-cycle-spectra) treats difference sets and specific families of graphs. [Finite certificates for cycle spectra](https://github.com/rafarq/erdos84-cycle-spectrum-witnesses), [the OEIS history](https://oeis.org/A399654/history) and [the working report](https://erdosproblemaday.com/report/84) do not give the two bounds above.
* We checked project records and indexed materials for Omega, Principia Math, Mathlib, AI Math Results, Formal Conjectures, personal proof repositories, Conjectures.io, Palomar, Hexagon, Open Math Agents, OpenAI's manuscript index and related catalogues, graph-theory proof collections, problem forums and preprint searches. [Formal Conjectures PR 6612](https://github.com/google-deepmind/formal-conjectures/pull/6612) supplies formal problem context. [Justin Sun Prize PR 468](https://github.com/TheJustinSunPrize/awards/pull/468) explicitly distinguishes its proof of the qualitative upper limit from the quantitative estimates. The [Open Math Agents split](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/erdos-84.R2.H2.R1.lean) also concerns the original limits.
* We found no earlier proof of either exact improvement. This is a bounded check of accessible text, metadata and indexed records. Some sites, including the original Erdős discussion forum, the Erdős article and direct Zenodo downloads, were inaccessible in this search. We used alternate sources for the historical statement and DataCite abstracts for the lower bounds. Some follow-up API searches timed out or were rate-limited. These are limits on the priority check. No claim of priority is required for any mathematical deduction.

## Review

OpenAI Codex developed the arguments for Cinna Davis's project. Two separate Codex sessions reviewed all three mathematical drafts. They checked the incidence exceptions, chord tours, greedy arrays, separation and list counts, disjoint interval replacements, median recursion, description costs, matching argument, choice of constants and the changed exponents for the weighted bound. Two further sessions checked the cut lemma in full. They reported no mathematical defect. This was independent written review within the project. There is no claim of external refereeing. The theorems were later [proved in Lean](FORMALIZATION.md).

The SHA-256 digests below identify the drafts those sessions read. Subsequent editing clarified why reflection is valid for paths of length two, excluded the closing rim edge explicitly in the definition of a chord, and limited the sharpness example to feasible edge counts. These changes leave the mathematical argument intact.

| Reviewed argument | SHA-256 of draft |
| --- | --- |
| Cut encoding | `010a13414c3f294b024a3a1cf1f8f4ab0c23d14d4baaa9262a925f36b683d90b` |
| Global count | `7b3230d4e7fdbdd6497e773f325bf219e0bc38d6fa606acb5cd34ee5cef66de4` |
| Weighted bound | `e88bbb2f653019787622e589ff21483f7dd77cf7bdcc72cde5f6f8d0e7ac2e99` |

This is a written combinatorial argument. No search over graphs, numerical experiment or unproved computational certificate enters the proof.
