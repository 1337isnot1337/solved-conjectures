# Sources and exact scope

[Proof](README.md) · [Coefficient classification](classification.md) · [Checks](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1472)

## Which question is answered

[Dean Menezes, *The Three-Dimensional Erdős Box Problem Has Exponent 11/4*, v2, 7 October 2026](https://arxiv.org/abs/2609.22381v2) settles the order of magnitude of the three-dimensional binary box problem. Theorem 2.1 describes how a permutation sends difference fibers to skew lines. [Construction 3.1, equation (3)](https://arxiv.org/pdf/2609.22381v2#page=3) uses that permutation of the sum of the last two vectors and a trace offset. The paper's [§4.2, question 3](https://arxiv.org/pdf/2609.22381v2#page=4) asks whether there is an analogous construction in odd characteristic.

We take the full affine form of that construction. The vector in one part occurs through a linear functional, the three extra scalar coordinates enter additively, and both the functional and the scalar offset may depend arbitrarily on the other two vector inputs. The trace pairing identifies the original cubic field with the full dual over its base field. Thus (1) covers changes to the power map, to the use of a sum, to the trace coefficient and to the offset. The minus signs in (1) can be changed by negating free scalar coordinates. We assume all three parts are present at full size.

Odd characteristic is impossible within this family. The classification also goes in the other direction, giving every completable coefficient array in dimension three. Neither statement rules out a construction nonlinear in each vector, or irregular subsets of the three parts. We treat this as a structural result on the construction question. The 11/4 exponent and the original even-field construction belong to Menezes.

## Four and higher dimensions

[Erdős, *On extremal problems of graphs and generalized graphs*, Israel Journal of Mathematics 2 (1964), pp. 183–190, Theorem 1 (5)](https://users.renyi.hu/~p_erdos/1964-13.pdf#page=3) gives the classical bounds. [Erdős #1158](https://www.erdosproblems.com/1158) asks for the sharp exponent for all uniformities and part sizes. For the binary four-dimensional box the upper exponent is 31/8. [Menezes, 11 November 2026, Theorem 1](https://arxiv.org/abs/2611.17378v1) gives a lower exponent of 19/5 by pairing two coefficient arrays and using a four-dimensional bilinear form. This use of rectangles motivated our study of (3). The new result makes no improvement to either exponent. In particular (3) here is a local necessity for (1), not a hypothesis one can silently impose on every four-part construction.

## Bounded earlier-work check, 11 December 2026

I checked both author papers, the 1964 scan, the [problem thread](https://www.erdosproblems.com/forum/thread/1158) and [proof claims](https://www.erdosproblems.com/forum/thread/1158/proof-claims). I searched for the two preprint identifiers, the author's name, Erdős and Erdos box problem, box-free, four-dimensional, odd characteristic, skew lines, and Zarankiewicz, including searches without the problem number. Matches on the crossing-number version of Zarankiewicz concern a different problem. Records about two-color grids with 11 sites per side also concern a different parameter.

* Searches covered arXiv and later citations, DataCite, Semantic Scholar, the available OpenAlex metadata, Hexagon, Palomar, aiXiv and the [MathWorld summary](https://mathworld.wolfram.com/ErdosBoxProblem.html). Palomar records formalizations of the two prior exponents.
* Checks included the formal-conjectures statement and PR search, open-math-agents files for 1158, GitHub issue and repository searches, Principia Math solution text, the Omega tracker, Lee Marshall releases, the Justin Sun Prize registry, the OpenAI index, Mathlib and graph-theory repositories, mathdiscoveries, the open-problems catalogue, count-ex-machina, Wikipedia and indexed social results. The open-math-agents files inspected covered smaller uniformities and auxiliary reductions. None supplied an odd-characteristic construction or the classification.
* Both branches and issue inventories in this repository were checked. The screening entry predating the recent construction and unrelated issue number 1158 are not results on this target. The research claim and proof scope are recorded in [#1472](https://github.com/1337isnot1337/solved-conjectures/issues/1472#issuecomment-7635264952).

Several repository checks were limited to filenames or metadata. Some GitHub and OpenAlex queries were rate-limited and some citation records empty. Ulam and the problem-a-day report returned 404. This search does not guarantee priority.
