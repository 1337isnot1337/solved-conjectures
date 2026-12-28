# Sources and checks for Yang’s depth conjecture

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

[Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3459)

## Question and significance

Shi Chun Yang, [*An upper bound for Erdős reciprocal sum of the sum-free sequence*](https://doi.org/10.1360/N012014-00121), Sci. Sin. Math. 45 (2015), 213–232, in Chinese.

* [Pages 216–218](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=4) give the three strengthened families, their greedy recurrences, depth, transformation and non-enlargeability. Definition 2.3 allows every $`k\ge4`$ in the constraints. We check these indices even when $`k\ge n`$.
* [Theorems 3.1–3.3](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=13) exclude depths below 12, 11 and 10, respectively, in non-enlargeable sequences. Yang uses the forced initial segments for upper bounds. [Conjecture 5.1 on page 232](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=20) asks whether the depth must always be infinite.
* The [display (2.7)](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=5) prints $`t_k`$ from (2.6), while the deduction immediately below uses $`w_k`$. Under the self-recursion the third greedy sequence fails even to maximize the reciprocal sum. The proof exhibits a finite perturbation for which every positive iterate loses. Under the literal display the operation need not preserve the class. The supplement proves the stronger numerical comparison for formal iterates as well.

The obstruction to continuing the early-depth argument is the change in slope at 82. Paying for a single unit there permits a much larger total reduction across the next affected interval. Charging only for that reduction would omit all constraints it tightens at greater indices. The two outside lines at 714 and 883 bound the full cost of those constraints. Thus an argument forcing the whole greedy expansion in all three relaxations cannot establish the extremal bound.

The conclusion concerns only the joint conjecture and its third component. It establishes neither of the other components. The sequence in the proof has $`a_5=16`$, $`a_6=24`$ and $`a_4=8`$, so $`a_6=a_4+a_5`$. It gives no improved lower bound for [Erdős 876](https://www.erdosproblems.com/876), where such sums are forbidden.

## Earlier and related results

The [Levine–O’Sullivan result for ordinary κ-sequences](https://github.com/TenLights-Nanxiao/levine-osullivan-kappa/blob/4471c4620fee4413961f851309d344451b58ad42/paper.typ) uses the constraint $`a_n\ge(k+1)(n-a_k)`$. It proves greedy maximality in that larger class. Its optimizer already differs at the fourth term. Restricting the feasible class changes the greedy sequence as well as the maximizing problem. The [real-variable result](https://github.com/TenLights-Nanxiao/real-reciprocal-maxima/blob/be72b73d3c78d396de715fa9b64a866a6b1382e5/paper.typ) also uses different lines. We use the elementary comparison of neighboring slopes, common to such recurrences. Neither maximality result is an input.

The [report on Erdős 876](https://github.com/Puniru01/erdos-876-note/blob/d1e7198a05528409fdef8ccdedf8c413380ba39c/REPORT.md) distinguishes Yang’s **Problem** 5.1 about the numerical upper bound from **Conjecture** 5.1 about depth. It explicitly leaves the latter untreated. The [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/e7ca89fddcf4ca1ade1619601710a620a2f83a6e/FormalConjectures/ErdosProblems/876.lean) and [formal bounds](https://github.com/lefttosolve2/open-math-agents/blob/63e978020c901d8baec6ae2121fb48ce649087b8/proofs/Erdos876.erdos_876.variants.recip_sum_bounds.lean) concern the underlying sum-free sequences.

## Literature search

On 27 December 2026 we checked the Chinese title, the DOI, the English title, Yang, non-enlargeability, the three sequence names, reciprocal sums, depth, the greedy constants and counterexamples in English and Chinese. [OpenAlex](https://api.openalex.org/works?filter=cites:W2326655908) returned [Finch’s addenda](https://arxiv.org/abs/2001.00578), which discuss the bounds. [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1360/N012014-00121?fields=title,citationCount,citations.title), Crossref and OpenCitations supplied no further citing paper. We also searched arXiv, DataCite, the Erdős problem and discussion, [Project Diderot](https://projectdiderot.com/), recent personal proof repositories, GitHub code and issues, both branches and the [repository’s prior-art venues](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md), including Mathlib, Formal Conjectures, Principia, Omega, Open Math Agents, Hexagon, Palomar and the public Conjectures.io catalogue. Some DataCite queries timed out. Narrower queries and retried GitHub code searches returned no match for a resolution of the depth conjecture. This bounded search cannot certify priority.

## Verification

Two independent internal Codex readers checked the complete proof and supplement against the source. They separately recomputed the crossings, the bounds on all later lines, the entry gaps, the weighted reciprocal estimate and the prefix and tail bounds for the literal formula. Both accepted the arguments with the distinction between admissible and formal iteration. The reviewed SHA-256 digests are

* `PROOF.md` — `a612d296276497bafc763262fbbddfa871ab41ed5dd42b61418ce5bea3a3dd95`
* `LITERAL.md` — `d1ed23e41f266bbc5903f20788155e70e22ca22116d7cd4ce1ffc9c98e7c1ebf`

All estimates are given in the texts and can be checked by hand. The proof uses no computer search, numerical approximation or external referee report. A [Lean proof](FORMALIZATION.md) was added later.
