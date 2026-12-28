# Review and sources for Huang–Kitaev–Pyatkin’s de Bruijn graph question

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3246)

## Exact target

Sumin Huang, Sergey Kitaev and Artem Pyatkin, *An embedding technique in the study of word-representability of graphs*, Discrete Applied Mathematics 346 (2024), 170–182, [DOI 10.1016/j.dam.2023.12.017](https://doi.org/10.1016/j.dam.2023.12.017), [arXiv:2312.10377v1](https://arxiv.org/abs/2312.10377v1), Section 5. After listing the criterion for $`n=2`$ and the sufficient conditions for $`n=3`$, $`n=4`$ and $`n\ge5`$, the authors write: "We leave it as an open problem whether or not the 'if' in the last three statements can be replaced by 'if and only if'." The preprint and the journal version agree on this.

The criterion for $`n=2`$ and the condition for $`n=3`$ are used for $`m\ge1`$. For $`m=0`$ the classification comes from Theorem 1 and Petyuk’s theorems.

## What was already known

- **Petyuk’s conjecture was refuted earlier by others.** The first public refutation we know is the [counterexample](https://github.com/kolinhuang0427/open-math-results/blob/main/targets/petyuk-2210.14762-conj1/COUNTEREXAMPLE.md) $`S(4,3)`$ in open-math-results, committed on 27 November 2026. A [Lean disproof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2210.14762.lean) from the same graph followed in open-math-agents on 29 November 2026. We found the orientation without knowing of these records, but we claim no priority for the conjecture.
- The [audit](https://github.com/kolinhuang0427/open-math-results/blob/main/targets/petyuk-2210.14762-conj1/AUDIT.md) of the first record credits Knisley, Nigussie and Pór, [JCMCC 73 (2010)](https://dc.etsu.edu/etsu-works/16830), with 3-colourings of $`S(n,3)`$ for all $`n\ge4`$. It lists $`S(n,k)`$ with $`k\ge4`$ as open. We have not seen the 2010 paper itself.
- [Roy and Hariharasubramanian](https://arxiv.org/abs/2605.02268v2) proved in 2026 that shift graphs are word-representable. For $`n\ge4`$ these are induced subgraphs of $`S(n,k)`$. Their paper does not treat $`S_m(n,k)`$ for repeated or decreasing letters.
- The equivalence with semi-transitive orientations is due to Halldórsson, Kitaev and Pyatkin. The lemma that any vertex can be made a source is due to Kitaev and Sun.

## Proof review

Two OpenAI Codex sessions that took no part in the work each read the whole [first research version](https://github.com/1337isnot1337/solved-conjectures/blob/650e747282279106ee5d2686cca608835d638ff3/research/simplified-de-bruijn/PROOF.md) (Git blob `243742e7553b6bc535ed090cdf36ec183a54aa44`) and found no gap. They checked these points.

- An edge that is a shift in both directions gets one consistent direction.
- A backward arc is never followed by a forward arc, also when an arc fits both descriptions.
- The list of runs in $`P`$ and $`N`$ is complete.
- Every endpoint case holds, including word length exactly four, and the cases exhaust all paths with at least three arcs.
- The periodic sequences are long enough for the arguments that use them.
- The reduction to $`S_1(3,5)`$ and the necessity of its constraints.
- The quoted statements in both source papers.

Neither review reran the finite computation or audited priority. Afterwards the opening section was rewritten, because the first version presented the result as a refutation of Petyuk’s conjecture. The orientation, both lemmas and the case analysis did not change. Both sessions then confirmed that the new opening section is accurate and answers the question in full.

These are internal mathematical reviews by AI systems. The proof has not been refereed. It was [formalized in Lean](FORMALIZATION.md) after these reviews.

## Computation

- The orientation was checked by brute force on 16 graphs, the largest with 2,187 vertices. As a control, the same check was run on $`S(4,3)`$ and $`S(4,4)`$ with all 256 ways to choose $`P`$. It accepts exactly ten, including the one used here, and a separate C++ program accepts the same number.
- The system for $`S_1(3,5)`$ has 310 variables and 6,288 clauses. Glucose 4 produced a refutation, and the separate checker [rup.cpp](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/simplified-de-bruijn/rup.cpp) accepted all 63,970 steps it needed. [DRAT-trim](https://github.com/marijnheule/drat-trim), a standard checker written by others, also verifies it. The refutation is about 6 MB and is not stored here. Its SHA-256 is `9acc6a973e20ce8bf998edc719fc1a0308f8f12a3f2264ad340e4003de495c2f`. Any solver that writes DRUP proofs can regenerate one.
- The repository maintainers found a fault in the first version of the checker. It read a blank or non-numeric line in the formula as the empty clause and could then accept a satisfiable formula. The current version reads and validates both files in full before it checks anything. The formula used here had no such line. The corrected checker accepts the same refutation with the same number of steps.
- [test_rup.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/simplified-de-bruijn/test_rup.py) is the control for the checker. It runs 46 small inputs, most of them malformed, and 1,000 random formulas that are compared with truth tables. Given the real refutation, it also confirms that truncated, false and malformed versions are refused.
- A second encoding uses words instead of the graph and does not assume a source. It has 500 variables and 1,820 clauses. Glucose 4 refuted it too, and both the corrected checker (674,504 steps) and DRAT-trim verified that refutation. It is 84 MB, with SHA-256 `25dd3d0c8dd78b32c41b96dc1262f74d3edfe6af4a545cc32e13d4ace6265a08`.
- CaDiCaL 1.5.3 also reports both systems unsatisfiable.

## Search for earlier resolutions

No earlier answer to the question of Huang, Kitaev and Pyatkin was found on 27 December 2026. The search covered arXiv, DataCite, Crossref, Hexagon, Palomar, OpenAI’s manuscript index, the Omega tracker, Formal Conjectures, open-math-agents, open-math-results, the formal-papers repositories, GitHub code, issues and pull requests by arXiv number and object, general web search, and both branches, issues and pull requests of this repository.

**Limits.** Semantic Scholar and OpenAlex refused our citation queries because of rate limits. Our first search used titles and abstracts and missed the two refutations of Petyuk’s conjecture. A GitHub code search for the arXiv number found them. A bounded search cannot prove that no other solution exists.
