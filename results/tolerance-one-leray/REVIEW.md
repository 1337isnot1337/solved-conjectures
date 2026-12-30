# Review of the theorems on tolerance complexes

## Exact statements

M. Kim and A. Lew, *Leray numbers of tolerance complexes*, [arXiv:2109.03030v1](https://arxiv.org/pdf/2109.03030v1), 7 September 2021.

- [Conjecture 1.3, page 3](https://arxiv.org/pdf/2109.03030v1#page=3): if $`K`$ is $`d`$-Leray, then $`T_t(K)`$ is $`(\eta(d+1,t+1)-1)`$-Leray.
- [Conjecture 1.4, page 3](https://arxiv.org/pdf/2109.03030v1#page=3): the same with *collapsible* in place of *Leray* on both sides.
- [Conjecture 5.2, page 13](https://arxiv.org/pdf/2109.03030v1#page=13): $`d`$-collapsible complexes have the Leray bound. "It would be interesting to settle this conjecture, at least in the special case t = 1."

S. Selvaraja, *Tolerance complexes of chordal graphs and squarefree symbolic powers*, [arXiv:2611.14384v1](https://arxiv.org/pdf/2611.14384v1), 10 November 2026.

- [Question 6.2, page 20](https://arxiv.org/pdf/2611.14384v1#page=20): is $`L(R)\le r(e+1-r)`$ for the intersection $`R`$ of links in an $`e`$-Leray complex? The first open case was $`e=r=2`$.

| Statement | Status here |
| --- | --- |
| Question 6.2 of Selvaraja | Yes, for all $`e`$, $`r`$ and every field. The bound is attained for all $`1\le r\le e+1`$ |
| Conjecture 1.3 and Conjecture 5.2 for $`t=1`$ | Proved for all $`d`$ and every field |
| Conjecture 1.3 for $`t\ge2`$ | Open. A weaker bound of the order $`d^{t+1}`$ for fixed $`t`$ is proved |
| Conjecture 1.4 for $`d=1`$ and all $`t`$ | Proved. It was known for $`t\le3`$ and for some classes of chordal graphs |
| Conjecture 1.4 for $`(d,t)=(2,1)`$ | Proved |
| Conjecture 1.4 in the other cases | Open |

## Mathematical readings

One session of OpenAI Codex and three Claude sessions that had no part in the argument read the proofs by hand.

**The bound for tolerance one.** The Codex session and two Claude sessions read the whole [proof](PROOF.md) in its first version and passed it. Section 6 on larger tolerances was then added, and one clarification of the Codex session was included in Section 2. Both Claude sessions read these changes and passed the published version, SHA-256 `d902ca517fa8320c61c43308497c09968a7fb6553f4a29de1ca80c36976f3456`. The Codex session did not read Section 6.

The readings covered:

- the regularity of the complex $`D`$ and the truncation $`D'`$, also for $`r=1`$,
- the maps from the generator of the cohomology and from the facets, the case in which only the larger set lies in $`E_Y`$, and the degree $`r(r-1)`$,
- the inclusion–exclusion sequence and the final maximum,
- the extremal examples,
- the count of sets and the short exact sequences in Section 6, and the use of the theorem of Kalai and Meshulam.

The Codex session also compared the two statements with their sources.

**Collapsibility.** Two of the Claude sessions read the whole [second proof](COLLAPSE.md). The first one found a false sentence in Step 4 of the proof of Theorem A: it described more faces than the step needs, and the description was wrong for some of them. The reader proposed the corrected passage. The second one read the corrected text in full and found no gap. That reader proposed one more sentence in Step 4, which says that a remaining face was not removed earlier. The published file, SHA-256 `8886f10f8d1df7a7f985e9c12b3403fdefe8438773a7911a1f426424a392f508`, contains it.

These are internal readings. There is no external referee report. The results were [verified in Lean](FORMALIZATION.md) afterwards. The theorem of Kalai and Meshulam is used as published, and only for the colourful Helly theorem in Section 7. Known facts on 1-collapsible complexes are used as published in COLLAPSE.md.

## Finite checks

Both scripts use only the Python standard library and passed on 27 December 2026, also with `python3 -O`.

- [check_leray.py](check_leray.py), SHA-256 `ebef6b12d555b4e19f5bde953a9b69885a1877a3d911d669c8d5bec03b8b0655`, computes Leray numbers over the field with two elements for 250 random complexes with at most seven points. It tests the bound of Proposition 6 for every set $`Y`$ and the bound of Theorem 2. It confirms the statements of Section 5 for $`d\le3`$ and all $`r`$.
- [check_collapse.py](check_collapse.py), SHA-256 `35d2e16c900169d77d4d4f2159bfd50ff553d74bbf35fc09f027c44c633f9627`, carries out the collapses of Theorem A for 1360 random chordal graphs with $`t\le4`$ and those of Theorem B for 1477 random 2-collapsible complexes. It tests every single step.

The scripts do not prove the theorems.

## Search for earlier results, 27 December 2026

No earlier proof was found.

- **Preprints and deposits.** arXiv and DataCite with Zenodo, by the terms *tolerance complex*, *Leray number*, *collapsibility number*, *squarefree symbolic powers* and by the arXiv numbers of the two sources. The paper of Selvaraja is the only later work on the conjecture that was found.
- **Theses.** The doctoral thesis of A. Lew could not be downloaded and was not read. The master's thesis of I. Khmelnitsky (Technion, 2018) treats collapsibility numbers of intersections and unions, not tolerance complexes.
- **Catalogues.** Hexagon, public collections of solved problems, and GitHub repositories and issues.
- **Web search.** Two extended searches for the statements.
- **This repository.** Both branches, issues and pull requests.

These searches cannot show that every relevant source was indexed.
