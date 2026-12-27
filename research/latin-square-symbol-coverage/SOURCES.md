# Source, scope and prior work

## The question

Best, Marbach, Stones and Wanless, [*Covers and partial transversals of Latin squares*](https://doi.org/10.1007/s10623-018-0499-9), *Designs, Codes and Cryptography* 87 (2019), 1109–1136, give a nearly covering submatrix in [Theorem 14](https://d-nb.info/1165856212/34#page=25). Its sides and its number of missing symbols are $O(n^{1/2+\varepsilon})$. They then ask for sharper results on the size needed to cover every symbol and on the number of different symbols guaranteed at prescribed dimensions. See the [journal question](https://d-nb.info/1165856212/34#page=26) and the [2017 preprint](https://arxiv.org/pdf/1712.02460#page=27). The example of White reproduced there already shows why the square-root area bound alone is insufficient.

[Issue 3119](https://github.com/1337isnot1337/solved-conjectures/issues/3119) asks for a sharp first-order answer in the square case. We determine the leading constant. The prescribed-dimensions result covers all pairs of sublinear sides, with an additional estimate of the number missing under an entropy bound. The cover result determines the leading term of the worst deficit from $3n$ for the maximum size of an inclusion-minimal cover. The proof uses the same square for the three lower-bound obstructions.

The source poses an open-ended quantitative question. These asymptotic statements leave the finite extrema, the transition window and the general rectangular profile with linear sides undetermined. The distributions used to construct examples give no typicality assertion for a uniform Latin square.

## Distinct questions

* [Conjecture 1 of the same paper](https://github.com/1337isnot1337/solved-conjectures/pull/3082) concerns a congruence modulo four between the number of transversals and twice the number of covers of size $n+1$. It has no extremal submatrix conclusion.
* [Near-transversals](https://github.com/1337isnot1337/solved-conjectures/issues/2443) require a matching, with no row, column or symbol repeated. Here we take the entire product of the two label sets.
* [Erdős 810 in typical Latin squares](https://github.com/1337isnot1337/solved-conjectures/pull/1784) permits an arbitrary support and requires fully selected rectangles of size two by two to be rainbow.
* A Latin subsquare requires precisely a small set of symbols. Work on [subsquares in random Latin squares and rectangles](https://arxiv.org/abs/2311.04152) and [subsquares in random Latin squares](https://arxiv.org/abs/2409.08446) addresses that different constraint.
* For a group table the problem reads $AB=G$. The [small product sets question on MathOverflow](https://mathoverflow.net/questions/126944/minimal-size-of-subsets-a-b-in-a-finite-group-g-such-that-ab-g) restricts the operation to a group. Our maxima are over all Latin squares.

## Dependencies and related methods

We use [Barber, Kühn, Lo, Osthus and Taylor, Theorem 1.2(i)](https://arxiv.org/pdf/1603.01043#page=2) to complete the construction that works in three orientations. Their [divisibility condition](https://arxiv.org/pdf/1603.01043#page=1) asks for equal degrees into the two other classes at each vertex. We check this, equality of the part sizes and the minimum degree after removing the processed labels.

Choosing successive matchings and rotating edges along cycles are established methods. See [Luria and Simkin, Section 3](https://arxiv.org/pdf/1711.09741#page=5) on the graphs left by a random Latin box procedure, and [Granet and Joos, Section 1](https://arxiv.org/pdf/2301.10131#page=2) on switches for perfect matchings. The prescribed-dimensions proof gives the estimates needed here, including the conditional version after exposing several pairs. It uses Hall's theorem and standard bounds for sums of bounded martingale differences. The all-symbol construction also uses Poisson splitting and the binomial lower-tail inequality.

## Bounded search on 27 December 2026 UTC

The search covered both versions of the source, the authors' names, the identifiers 1712.02460 and 10.1007/s10623-018-0499-9, and formulations in terms of distinct symbols, all-symbol submatrices, smallest covering subarrays, maximum minimal covers, products in quasigroups, thin bases and subgraphs containing every color of a one-factorization. I checked the issue and PR records and both catalogues of the repository. The same-source result and the related Latin-square results above have different statements.

The [earlier forward citation screen of this paper](https://github.com/1337isnot1337/solved-conjectures/blob/3788a15f640543389a46101a072a16cf8531dc32/results/best-marbach-stones-wanless/COVER-SOURCES.md) found seven citations on Semantic Scholar. Six abstracts concerned burning, balanced arrays, domination, near-transversals, lengths of maximal partial transversals and Roman domination. The remaining title concerned maximal partial transversals. OpenAlex indicated nine citations, but its forward list was rate limited. Additional indexed searches included the arXiv full-text index, author pages, GitHub, MathOverflow, Zenodo, ResearchGate, figshare, aiXiv and open-problem sites. Several sources were accessible only through search results.

I repeated the search in the [publication tree](https://github.com/1337isnot1337/solved-conjectures/tree/5b1601ddf9c2a678fc1e33853ee688c4e4812666) and the [earlier research tree](https://github.com/1337isnot1337/solved-conjectures/tree/ed0df4370a9c67fd6c9cf07f59712cace35115c4), then checked both current catalogues and live issue and PR records. The source matches concerned cover parity and exchanges preserving the symbols of a maximum partial transversal. I also searched the indexed records of Mathlib, Formal Conjectures and Open Math Agents by the authors, Latin squares, submatrices and symbol coverage.

I found no earlier proof of the sharp asymptotics in the records examined. This bounded search cannot establish priority over unindexed or inaccessible work.
