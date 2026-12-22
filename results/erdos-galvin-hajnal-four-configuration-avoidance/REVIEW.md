# Independent review of the four-configuration avoidance results

Reviewed revision: PR #1082 head `d31db13be94af9d33deb6052c14f0f1aa9d97681` (28 November 2026). The reviewer was an independent Claude (Opus 5.5) session that did not write the proofs. This is an internal review of a written proof. There is no external referee report. The CH witness and the reduction of the negative side have since been [proved in Lean](FORMALIZATION.md). [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1059) · [Publication PR](https://github.com/1337isnot1337/solved-conjectures/pull/1082)

## Target

I compared the definitions with the scan of [Erdős–Galvin–Hajnal (1975)](https://www.renyi.hu/~p_erdos/1975-24.pdf#page=58). $`\mathcal T_1`$ (p. 442, Diagram 1) has six vertices and three triples, each pair of triples meeting in one point. $`\mathcal T_3`$ and $`\mathcal T_4`$ (Definition 10.3, p. 467, Diagrams 3–4) are three triples on four vertices, and three triples on five vertices through a common point with two of them meeting only there. That is the three-edge tight path. $`\mathcal T_9`$ (Definition 11.10, p. 479, Diagram 7) is $`\{abx,aby,xyz\}`$. Containment is non-induced, by the convention on p. 431. Problem 9/C is on p. 482. Independence answers the question as posed. Theorem 11.6 already omits $`\mathcal T_1,\mathcal T_3,\mathcal T_4,\mathcal T_7,\mathcal T_8`$ together (in ZFC on $`2^{\aleph_0}`$ points), so the new content is adding $`\mathcal T_9`$.

## What was checked

- **CH-WITNESS.md.** Checked: unique directed paths from the increasing threshold $`h`$, triangle-freeness, the bottom-pair property from the base/top modes and the single pointer, and all four exclusions. Also checked: both steps of the stationary lemma, the branch-following argument, $`|T|=\mathfrak c`$ and the height-colouring upper bound. The selected top edge at stage $`2i+1`$ has colour $`i`$ on all three vertices even when the chosen predecessor is not good, because $`x(\gamma)=g(\gamma)`$ and $`y(\alpha)=g(\alpha)`$. No gap found.
- **ONE-COHEN.md.** Checked: that the forcing is one Cohen real, the acceptance rule, path uniqueness and the exclusions. Also checked the extension at stages $`m,m+1`$ (the bounds $`B_x`$, the ladder bounds and the separation of $`t_b`$ from $`t_c`$), which forces a triple $`abc`$ of a single colour. No gap found.
- **PROOF.md.** Checked: the free-union lemma, precaliber $`\aleph_1`$, the marked-triple extension, the two pressing-down steps, the generic exclusions and CH preservation. No gap found.
- **Negative direction.** Every $`\mathcal T_3,\mathcal T_4`$-free triple has two private pairs, which gives a 2-bounded pair labelling. The cited source is [Todorčević, *Forcing positive partition relations*, Trans. AMS 280 (1983)](https://doi.org/10.1090/S0002-9947-1983-0716846-0): Theorem 1 (relative to Con(ZF)), p. 706, with §1 Remark (4), p. 715. Its hypotheses match: finite colour classes on $`[\omega_1]^2`$ and a countable rainbow decomposition. This direction is also a corollary of the published [link-path result](../erdos-galvin-hajnal-link-path-partition/) (Problem 8/E).
- **Scripts.** All three were run with Python 3 and reproduce the stated counts (2,268 + 5,000; 3,252 + 14,571; 141,480). They check finite local lemmas only. The exhaustive part of `check_path_selection.py` covers every forbidden configuration (each has at most six vertices). The other two checks do not test any stationary-set or forcing step.

## Not checked

- I did not re-verify Todorčević's Remark (4), whose proof is sketched. The 8/D and 8/E reviews accepted the same dependency.
- For COHEN-PRODUCT.md I checked only the amalgamations and the projection union. Identifying the direct limit with $`\mathrm{Add}(\omega,\omega_1)`$ uses a standard fact that the file does not cite.
- Not reviewed: the "Wider finite uniformity" section of CH-WITNESS.md, the σ-linked preservation commit linked from README.md, and follow-ups on the research branch.

## Prior-resolution search

A bounded search of arXiv, web search, hexagonmath.org, DataCite/Zenodo, GitHub repository search and erdosproblems.com (#593, #1177) found no earlier resolution of 9/C. GitHub code search hit its rate limit. The nearest results answer different questions. Hajnal–Komjáth (2008) is on linear systems and separate versus joint omission. Komjáth (2001, 2008, 2020) and Li ([arXiv:2606.24882](https://arxiv.org/abs/2606.24882), 23 June 2026) treat Problems 593 and 1177 with no restriction on vertex set size and one forbidden system at a time. Petkov's hexagonmath.org entry 2611.00563 is about Problem 593.

## Verdict

**Pass.** The direct CH construction together with the rainbow-model reduction proves relative independence of Problem 9/C. The one-Cohen and ccc constructions give independent positive proofs. Citation and labelling fixes were requested separately and do not affect the mathematics.
