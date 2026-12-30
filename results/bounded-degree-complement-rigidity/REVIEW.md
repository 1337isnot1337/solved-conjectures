# Review of the rigidity theorem for complements of bounded-degree graphs

## Exact questions

J. Haslegrave, P. Michaeli and A. Nixon, *Rigidity of complements of bounded-degree graphs*, [arXiv:2609.05058v1](https://arxiv.org/pdf/2609.05058v1), 4 September 2026.

- [Conjecture 1.7, page 3](https://arxiv.org/pdf/2609.05058v1#page=3): "Let D = D(n) = o(n). Then, uniformly over all n-vertex graphs F with ∆(F) ≤ D, rig(F̄) = (1 − o(1))n." Here F̄ is the complement of F.
- [Conjecture 1.3, page 2](https://arxiv.org/pdf/2609.05058v1#page=2): "Every k-regular n-vertex graph with k ≥ (3n − 6)/4 is Maxwell-sharp."

M. Krivelevich, A. Lew and P. Michaeli, *Minimum degree conditions for graph rigidity*, [arXiv:2412.14364v1](https://arxiv.org/pdf/2412.14364v1), 18 December 2024.

- [Conjecture 1, page 2](https://arxiv.org/pdf/2412.14364v1#page=2): for $`n\gt d\ge1`$, every $`n`$-vertex graph with minimum degree at least $`\max\{\frac{n+d}2-1,2d-\frac{d(d+1)}n\}`$ is $`d`$-rigid.

| Question | Status here |
| --- | --- |
| Conjecture 1.7 | Proved, with an explicit bound |
| Conjecture 1 | Partial. Open for $`n+d`$ even, $`\frac7{16}n\le d\le\frac n2-1`$ and minimum degree exactly $`\frac{n+d}2-1\le n-6`$. The smallest open case is $`n=18`$, $`d=8`$ |
| Conjecture 1.3 | Partial. Open for degree exactly $`\frac{3n-6}4`$ with $`n\ge18`$ |

## Mathematical readings

Two Claude sessions that had no part in the argument read the whole [proof](PROOF.md). Neither found a gap. Three more sessions, one of OpenAI Codex and two of Claude, read Sections 2 and 3 with statement (ii) of Theorem 1, because the [paper on random graphs](../random-graph-rigidity/PROOF.md) uses it. They found no gap in this part.

All readings are of the published file with the SHA-256 `8bdaa72c38bc3ce9b37f94285657abf78e2d6bc2d6d5183d81075b3501e51fbf`. The two complete readings covered:

- the description of the stresses by symmetric matrices and the removal of the condition that the vectors have sum zero (Lemma 6),
- the dimension of the spaces of matrices $`B`$ with $`B^{\mathsf T}WB=0`$ (Lemmas 7 and 8),
- the bound $`D\rho(1-\frac\rho{2n})`$, with the choice of leading parts, the scaling and the trace estimate (Proposition 10),
- the three cases of Theorem 1 in both parities, and Corollaries 2 to 5 with their boundary cases.

These are internal readings. There is no external referee report. The results were [verified in Lean](FORMALIZATION.md) afterwards.

## Finite check

[check_rigidity.py](check_rigidity.py), SHA-256 `559c52b948954e12799c3aeb3417fc155c0a84aca2120dd69f6931dad3c952fb`, passed on 27 December 2026.

- It compares the two dimension counts for all 11,997 parameter triples with $`k\le24`$. The count fails only for 19 triples, and these lie outside Theorem 1.
- It proves independence by an exact rank computation for 300 sample graphs, and for 172 of them also with the rigidity matrix itself.
- It tests the inequality of Proposition 10 on 400 matrices.

The script does not prove the theorem.

## Search for earlier results, 27 December 2026

The search on that date found no earlier proof in the full ranges above. The comparison below adds an earlier special case.

- **Preprints and deposits.** arXiv, and DataCite with Zenodo, by title, authors, arXiv numbers and the terms *generic rigidity*, *Maxwell-sharp* and *complement*. The earlier results on the minimum degree conjecture are by its authors and by [Jordán, Liu and Villányi](https://arxiv.org/abs/2510.25689).
- **Citing papers.** OpenAlex listed none that proves one of the conjectures.
- **Catalogues.** Hexagon, Palomar, the OpenAI manuscript index, the list of files of formal-conjectures, and GitHub repositories and issues.
- **Web search.** Two searches for the statements.
- **This repository.** Both branches, issues and pull requests.
- **Not checked.** GitHub code search was rate limited. The results page of conjectures.io did not answer.

These searches cannot show that every relevant source was indexed.

## Earlier special case

[Haslegrave, Michaeli and Nixon, Theorem 1.4](https://arxiv.org/pdf/2609.05058v1#page=2), treat complements of graphs of maximum degree two with **no** triangle or four-cycle component. [Xiaojian Zeng’s manuscript](https://github.com/ArtificialZeng/AI-Has-Taste/blob/f3ae144b74f238f22c2b84b5283cb14ce912fd33/reproducible_source_code/BigWIN2/BW2-B65-P04/source/manuscript/main.tex#L35-L52), committed on 16 September 2026, treats graphs made **entirely** of those components. For $`F=sC_3\sqcup tC_4`$ on $`n=3s+4t\ge4`$ vertices, his formula is $`n-a-1`$ with $`a`$ the least integer satisfying $`\binom{a+1}{2}\ge n`$.

Corollary 4 gives the same value on this family for $`n\ge6`$. At $`n=6`$ the graph $`F=2C_3`$ falls under its boundary case $`n=4D-2`$ with $`D=2`$. Zeng also covers $`F=C_4`$ at $`n=4`$. The two earlier results alone leave mixtures of exceptional components and longer cycles untreated.

The overlap extends to the method. [Zeng’s argument](https://github.com/ArtificialZeng/AI-Has-Taste/blob/f3ae144b74f238f22c2b84b5283cb14ce912fd33/reproducible_source_code/BigWIN2/BW2-B65-P04/source/manuscript/main.tex#L281-L313) tests linear independence of symmetric products by bounding the dimensions of rank strata for the supported matrix equation and normalizing a Gale matrix. The manuscript [credits OpenAI Codex](https://github.com/ArtificialZeng/AI-Has-Taste/blob/f3ae144b74f238f22c2b84b5283cb14ce912fd33/reproducible_source_code/BigWIN2/BW2-B65-P04/source/manuscript/main.tex#L393-L403). Its theorem concerns the specified degree-two family. The uniform result for $`D(n)=o(n)`$ and the broader regular-graph estimates here require bounds for other support graphs.
