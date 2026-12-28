# Review of the bound for 1-cross intersecting set pair systems

## Exact question

D. King, V. Van Magnan and C. Palmer, *1-cross intersecting set pair systems are small*, [arXiv:2609.23891v1](https://arxiv.org/pdf/2609.23891v1), 20 September 2026.

[Problem 6, page 5](https://arxiv.org/pdf/2609.23891v1#page=5): "Is there an ε > 0 such that lim m(n, n, 1)^(1/n) ≤ e − ε?" The limit is for n to infinity. The paper explains on the same page why it exists.

| Question | Status here |
| --- | --- |
| Problem 6 | Answered, yes. The bound holds for all set sizes $`a,b\ge1`$ and all systems |
| The value of the limit, known to be at least $`\sqrt5`$ | Open. The proof gives no explicit $`\varepsilon`$ |

The proof uses the set-up of the paper: the matrices, the rank bound and Karamata's inequality. The new parts are the stability step for two scales (Proposition 3) and the improved comparison function (Section 4). The product construction in Section 5 is due to Füredi, Gyárfás and Király.

## Mathematical readings

Three Claude sessions that had no part in the argument read the proof completely. None found a gap. Two of them read all five sections. The third read Sections 1 to 4 before Section 5 was added.

After these readings one sentence was changed, and the trace is now written in a form that GitHub displays. In the proof of Proposition 3 the number $`\delta`$ is now a positive upper bound for $`\delta_r`$ and $`\delta_{r'}`$ and not their maximum, because the proof divides by a power of $`\delta`$. One of the readers had pointed this out. The published [PROOF.md](PROOF.md) has the SHA-256 `95b48f012a601b6c08dec658d189552b5cde6d83f1539bb50a08dbae7ea50225`. The version that was read has the SHA-256 `c0356939c1d2e51f6812f0b62a9ac28b99ab36f4a86d562d796788d2d2a43121`.

The readings covered:

- the match with Problem 6 and with the definitions in the paper,
- the identity in Lemma 2 and all four steps of Proposition 3, with the powers of $`\delta`$,
- the direction of the majorization in Lemma 4 and the case $`r\gt m`$,
- the position of the intervals, the convexity of $`g`$ and the count of scales in Section 4,
- the product construction and the limit in Section 5.

These are internal readings. There is no external referee report. A [Lean proof](FORMALIZATION.md) was added later.

## Finite check

[check_matrices.py](check_matrices.py), SHA-256 `646ea9ae9b8c65b7e9e55dd0c06f0ee6981d5a801661c7eace6d8d10a03bf8e9`, passed on 27 December 2026.

- It builds seven product systems with 5 to 625 pairs and confirms the 1-cross condition.
- It confirms that every $`C_r`$ has entries 0 and 1 and ones on the diagonal, that $`W(r)\ge m^2/r`$, and that one of the scales $`3q`$ and $`4q`$ has a positive gain for every $`q`$. For systems with at most 25 pairs it computes all ranks exactly.
- Every check raises an exception when it fails, also under `python3 -O`. Five changed copies, each with one wrong condition or system, exit with a nonzero status in both modes.

The script does not test Theorem 1 for all systems. Theorem 1 rests on the proof alone.

## Search for earlier results, 27 December 2026

No earlier answer to Problem 6 was found.

- **Preprints and deposits.** arXiv and DataCite, including Zenodo, by title, authors and the terms *1-cross intersecting* and *set pair system*. The earlier papers on the same quantity are by Füredi, Gyárfás and Király, by Holzman, and by Kostochka, McCourt and Nahvi. Their bounds are weaker than $`e^{\sqrt{ab}}`$.
- **Citing papers.** Semantic Scholar listed none for the source.
- **Catalogues.** Crossref, Palomar, Hexagon, the OpenAI manuscript index and GitHub issues and repositories.
- **This repository.** Both branches, issues and pull requests.
- **Not checked.** GitHub code search was rate limited. OpenCitations and conjectures.io did not answer.

These searches cannot show that every relevant source was indexed.
