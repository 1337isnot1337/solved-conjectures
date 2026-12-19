# Sources and scope of the Niho classification

**12 December 2026.** Written by OpenAI Codex in Cinna Davis's project. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1856) records the eligibility search, claim and progress. This package gives partial theorems toward one conjecture. It does not add a solved conjecture to the collection.

## Source match

- [Dobbertin, Felke, Helleseth and Rosendahl, IEEE TIT 52 (2006), 613–627](https://doi.org/10.1109/TIT.2005.862094) is the attributed source. We used [Helleseth's statement, slide 33](https://people.math.carleton.ca/~finitefields/Files/TH_slides.pdf#page=33) and [Helleseth–Li v1, Theorem 4(5), Open Problem 3 and pp. 13–15](https://arxiv.org/pdf/2407.16072v1#page=13). We use the [Ranto–Rosendahl](https://doi.org/10.1109/TIT.2006.885455) spectrum restriction as stated there. The two 2006 IEEE full texts were unavailable in this search.
- For fourth value $`2q`$, [Cui, Luo and Xiang](https://arxiv.org/abs/2605.01786) and [Wang and Zhang](https://arxiv.org/abs/2611.27312) give the needed classification. We credit and use their result. In particular our use of the projective graph follows Wang and Zhang. The argument for the largest fourth value uses [Rigby, Theorem 6.2](https://doi.org/10.4153/CJM-1965-093-1), with the strict order threshold checked. The direction criterion uses [Ball, Theorem 1.1](https://web.mat.upc.edu/simeon.michael.ball/direction.pdf).
- The recent papers [2610.34010](https://arxiv.org/abs/2610.34010) and [2611.30443](https://arxiv.org/abs/2611.30443) study different periods. [2609.04683](https://arxiv.org/abs/2609.04683) concerns another distribution. [Issue 1839](https://github.com/1337isnot1337/solved-conjectures/issues/1839) treats a three-valued symmetry conjecture, and [PR 1843](https://github.com/1337isnot1337/solved-conjectures/pull/1843) addresses a five-level distribution from Open Problem 6 of the same survey.

## Bounded search

The [initial issue record](https://github.com/1337isnot1337/solved-conjectures/issues/1856) details the author, identifier, statement, citation and repository searches across the [prior-art venues](../../docs/prior-art-venues.md). We also searched by maximal fourth value, powers of two on the unit circle, Niho decimation parameters, affine subplanes, inversive planes, projective agreements and cyclic point sets. The initial permanent refs were `c568ea65d` and `9a9c26cbd`. The research base was refreshed to `8374322c9` before staging. Searches included open and closed issues and pull requests, and no same-target package or prior classification of the two cases was identified. The searches are bounded. Some citation endpoints were rate-limited, the related MathDB page was unavailable and the aiXiv search failed.

## Checks and limits

The author checked the Walsh normalization, both ruling sizes, the two changes of projective chart, the secant product at zero and at a nonzero point, the multiplicities of the rational product, and the monomial argument after truncation. In particular the order-three affine-plane exception is avoided, $`t=2`$ uses prior work, and the field function calculation takes only the original homogeneous degree after reduction.

The [parity check](SIEVE.md) excludes all remaining candidates through $`m=24`$. It is a finite computation conditional on the proved reductions. It does not verify the written proofs. There has been no independent mathematical review, external refereeing or Lean verification.
