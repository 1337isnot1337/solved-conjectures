# Review of the exact order for distinct set sizes

## Exact question

N. Balachandran, S. Bhattacharya, K. V. Kher, R. Mathew and B. Sankarnarayanan, *On hierarchically closed fractional intersecting families*, Electron. J. Combin. 30(4) (2023), P4.37, [doi:10.37236/11651](https://doi.org/10.37236/11651). The page numbers below refer to the [arXiv version 3](https://arxiv.org/pdf/2211.02540v3).

- [Definition 1.3, page 3](https://arxiv.org/pdf/2211.02540v3#page=3): $`r`$-closed families. The definition starts at $`r=2`$. The paper then takes $`r\ge3`$, since $`r=2`$ is the older notion with a condition only on pairs.
- [Question 4.4, page 17](https://arxiv.org/pdf/2211.02540v3#page=17): is $`|\mathcal F|\le O(\sqrt n)`$ if all sizes are distinct? The authors call this a conjecture that they could not settle in the affirmative.
- [Question 4.5, page 17](https://arxiv.org/pdf/2211.02540v3#page=17): is $`|\mathcal F|\le o(n)`$?
- [Page 16](https://arxiv.org/pdf/2211.02540v3#page=16): the belief that $`|\mathcal F|=O(\sqrt n)`$ if every member is exceptional.

The [proof](PROOF.md) treats every rational $`\theta\in(0,1)`$ and every $`r\ge3`$, for one fixed $`\theta`$ as in the paper. It answers all three statements. It does not treat $`r=2`$ or families with repeated sizes.

## Mathematical readings

Two OpenAI Codex sessions that had no part in the argument read the complete proof, SHA-256 `e1bb1a6ac7694f39b8a17f2dd5283e340a26134f9b02d5cb33d6997577fa1ed9`, in the [research version](https://github.com/1337isnot1337/solved-conjectures/blob/8d87523b848025a3c337cb1c8dda8663b47b6f14/research/distinct-size-fractional-families/PROOF.md). Both found no gap. Each checked:

- the match with Definition 1.3 and Questions 4.4 and 4.5,
- the signed Gram matrix estimate for exceptional sets,
- the cores and petals, which use only intersections of two and three sets,
- the second-moment step in Lemma 2, including the direction of the monotonicity in $`N`$,
- the use of the median and the induction in Lemma 4,
- the single common copy and conditions (T2) and (T3) in Lemma 5,
- the bounds $`0\le\delta\le\Delta_k`$ in Section 6.2 and the closure property 2,
- the distinctness of all sizes and the count of points in (6.4).

Both asked for the word "integers" in Lemma 5, and for the restriction $`r\ge3`$ next to the answer. Both changes are made. The published text also differs from the reviewed one in links, math delimiters and the size commands for brackets.

These are internal readings. There is no external referee report. Theorems 1 and 2 were later [proved in Lean](FORMALIZATION.md).

## Finite check

[check_construction.py](check_construction.py), SHA-256 `80333a5994915c86f775cd7bd637d8905afb1d0cb6a3e0c415ec9bbdbbd65d93`, passed on 27 December 2026. It uses exact integers for all sizes.

| Height | $`R`$ | $`\theta`$ | Sets | Points | Pairs of petals that meet |
| --- | --- | --- | --- | --- | --- |
| 2 | 5 | 1/2 | 100 | 35,152 | 250 |
| 3 | 2 | 1/2 | 264 | 790,035 | 1,408 |
| 3 | 2 | 2/3 | 264 | 1,686,840 | 1,408 |
| 3 | 2 | 2/5 | 264 | 1,382,082 | 1,408 |
| 3 | 3 | 1/3 | 513 | 16,861,008 | 7,695 |

In each family it checked every pair and every triple, 7,500 random tuples of two to six explicit sets, the petal rules, Lemma 2 and inequality (4.1). It also checked conditions (T1) to (T3) for a tower of height 4 with 2,121,856 points, and the numerical bounds of Sections 6.1 and 6.2 for heights 2 to 9. These parameters are far too small to show the $`\sqrt{n\log\log n}`$ growth. That rests on the proof alone.

## Search for earlier results, 27 December 2026

No earlier answer to these questions was found.

- **Citing papers.** Semantic Scholar lists two: [arXiv:2402.14981](https://arxiv.org/pdf/2402.14981v2), which bounds families of small sets and gives better linear bounds for hierarchically closed families, and [arXiv:2401.14015](https://arxiv.org/pdf/2401.14015v5), on matrix ranks. Neither treats distinct sizes. OpenAlex also counts two, but its citation list could not be read because of the daily limit. Crossref and OpenCitations list none.
- **Preprints and deposits.** arXiv and DataCite, including Zenodo and figshare, by title, authors and the terms *fractional intersecting*, *hierarchically closed*, *bisection closed* and *distinct sizes*.
- **Catalogues.** Omega Institute, Open Math Agents, formal-conjectures, Principia Math, AFTD, Palomar, Hexagon, the OpenAI manuscript index and GitHub repositories. [Deng's counterexamples](https://github.com/emerardd/bisection-closed-lean) concern the exact bound for bisection-closed families, which is a different question.
- **This repository.** Both branches, issues and pull requests.
- **Not checked.** conjectures.io returned an error (HTTP 522), and GitHub code search was rate limited.

These searches cannot show that every relevant source was indexed.
