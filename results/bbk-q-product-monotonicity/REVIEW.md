# Review record for Conjecture 5.2 of Banerjee, Bringmann and Keith

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statements checked

| Statement in [arXiv:2601.04014v1, page 16](https://arxiv.org/pdf/2601.04014v1#page=16) | Status here |
| --- | --- |
| Conjecture 5.2, $`G_{k,n}-G_{k+1,n-1}\succeq0`$ for $`n\ge1`$ and $`k\ge n+1`$ | proved in full |
| Conjecture 5.1, $`G_{k,n}\succeq0`$ for all $`k`$ and $`n`$ | follows by Lemma 5.3 of the paper |
| Conjecture 5.4, a decomposition of $`G_{k,n}`$ with nonnegative numerators | not treated, open |

## Mathematical readings

Three sessions that took no part in the work each read a part of the proof or its programs.

* **Sections 1, 2, 3 and 8.** A Claude session read them and found no gap. It read the version with SHA-256 `49bb0e5e307153bb0e8368ec328feff0a0d0a7715f3a2ea21b0b5060a737b08e` and suggested two clarifications in Section 2, which were added.
* **Sections 4 to 7 and `cert.py`.** A Codex session read the same version and asked for changes. The first certificate mixed interval values with ordinary floating-point numbers, and several constants in the text were not checked as stated. `cert.py` was rewritten and the text corrected. The session then passed the version with SHA-256 `637b538938532e4153e7f37f844fc5fd6d10d553927eaad0c56f513ba54b5869`, with `cert.py` `dc4b533ef181caaa001cf7b94e4b999ff2e6d6773aac74d9e48f72279fd12236`.
* **The C++ programs.** Another Codex session read `rect.cpp` and `low.cpp` and passed the recurrences, the ranges and the bounds that make the modular arithmetic exact. It objected that the threshold in `rect.cpp` and the bound for $`\Phi`$ came from ordinary logarithms. The threshold is now computed with integers, and `phi.py` and Lemma 8.1 certify the bound for $`\Phi`$. The session’s own program for $`6\le a\le23`$ gave slightly smaller values, as expected.

The published proof is the [research version](https://github.com/1337isnot1337/solved-conjectures/blob/cb6af1c674f5e0d9edcb903554859e178d98dbf2/research/banerjee-bringmann-keith/proof.md) with SHA-256 `a0e46193368d707f875bedbd159a7ff39ea2d7e71a9c82e30c8befe314127e83`, with a byline, links to the programs and GitHub’s delimiters for formulas.

These are internal readings of the mathematics. They do not judge priority.

## Computations the proof depends on

| Program | Range | Result |
| --- | --- | --- |
| `small.py` | $`2\le a\le5`$, $`a\le b\le2a^2+2`$ | only $`(2,2)`$ has a negative coefficient |
| `rect.cpp` | $`6\le a\le80`$, $`a\le b\le a^2+3a`$ | running in the hosted workflow |
| `low.cpp` | $`81\le a\le b\le2631`$, degrees up to 5264 | `ALL OK`, 3,255,076 pairs |
| `phi.py` | $`6\le a\le24`$, all $`b\ge a`$ | `ALL OK`, largest value 0.3712 at $`a=b=6`$ |
| `cert.py` | constants in Sections 3 and 5 to 8 | `ALL OK`, 84 inequalities |

`small.py` also compares its coefficients with the reflection law and the periodicity in Section 1. As a test of the programs, `low` was run on a range that contains the exceptional pair $`a=b=2`$ and reported a failure, and `cert.py` was run with five thresholds moved past the certified values and stopped with an error each time.

Exact coefficients were also compared with the main term of the saddle point estimate for $`(A,B)=(80,80),(80,100),(80,160),(80,400),(120,120)`$. The ratio was between 1.007 and 1.093. The proof does not use this comparison.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier proof or disproof of Conjecture 5.1 or 5.2.

* **The source.** arXiv has only version 1.
* **The full sum.** [Chern and Wang](https://arxiv.org/abs/2601.19845) prove that $`\sum_nq^nG_{k,n}`$ has positive coefficients. Their summands are different series. [Kumar](https://doi.org/10.5281/zenodo.24829975) proves the other four conjectures of the 2025 paper of Andrews and El Bachraoui, on related series.
* **Later papers on two-colour partitions.** The 30 arXiv papers of 2026 that mention El Bachraoui were listed. Those on related series were searched for both conjectures. [Shen](https://arxiv.org/abs/2612.10649) and [a paper on periodicity](https://arxiv.org/abs/2612.08279) cite the source and do not treat them.
* **Indexes and proof collections.** DataCite, GitHub, the Omega Institute tracker, Open Math Agents, Formal Conjectures, Principia Math, hexagonmath.org, the Palomar registry and OpenAI’s manuscript index gave nothing on either conjecture. Semantic Scholar and OpenAlex refused queries that day because of rate limits.
