# Three variables in the interval conjecture for pure O-sequences

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. OpenAI Codex obtained the construction and argument for Cinna Davis’s project.

## The question and the answer

[Issue 3115](https://github.com/1337isnot1337/solved-conjectures/issues/3115) asks about the case explicitly singled out in [Migliore, Nagel and Zanello’s survey, page 8](https://academicweb.nd.edu/~jmiglior/MNZ5POSexp.pdf#page=8). Among pure O-sequences with $h_1=3$, do two vectors differing only at position $j$ force every intermediate entry to be possible? The [first examples](https://github.com/1337isnot1337/solved-conjectures/issues/3115#issuecomment-8113098881) and the general construction give a negative answer. The socle degree and the number of tops stay fixed within each pair. The variable count is the smallest possible for failure with a fixed number of variables.

* [Boij, Migliore, Miró-Roig, Nagel and Zanello, Conjecture 4.1](https://academicweb.nd.edu/~jmiglior/BMMNZ.pdf#page=25) asks the general question. See also [the preprint](https://arxiv.org/abs/1003.3825) and [the Memoirs monograph](https://doi.org/10.1090/s0065-9266-2011-00647-7). Their [Proposition 4.5](https://academicweb.nd.edu/~jmiglior/BMMNZ.pdf#page=32) establishes the interval property for two variables. In one variable every entry is one.
* The unrestricted conjecture was already refuted by [Constantinescu and Varbaro, Remark 1.10](https://www.matteovarbaro.com/hvectorsmatroids.pdf#page=6). Their two sequences have first entry after the constant equal to four and their nonrealizability test uses four variables. It cannot show failure for three. Their example also uses three top monomials, while ours uses five. We claim no minimum socle degree or minimum number of top monomials.
* The method uses the one missing quadratic to describe all possible realizations in two rows or on two edges. The second differences determine a multiset of lengths which is realizable at both endpoints but violates necessary conditions in the middle. This handles unbounded socle degree without relying on a search through collections of monomials.
* The [shifted-sum problem](https://github.com/1337isnot1337/solved-conjectures/issues/3089), [PS-ear problem](https://github.com/1337isnot1337/solved-conjectures/issues/3097) and [Stanley’s matroid problem](https://github.com/1337isnot1337/solved-conjectures/issues/336) have different hypotheses. One unrealizable vector alone would give no information here. In fact each of our missing vectors can be realized by a level algebra if we drop the monomial restriction.

## Proof checks

Two independent internal Codex readers checked the whole written proof at Git blob `c03f6bf6afd1fb3f26750dc571d6175a9192e05d` (SHA-256 `4ada01d44999055d3303c842a9624cc9ec37b86f82b3ec168f35c36a6554d2c7`) against the original question and the survey.

* The first rederived both window counts including the endpoints of the path, the binary deficit at the top and the count at degree zero. The reader verified the second differences, endpoint parameters and degree-44 example. They checked the seven-part obstruction, both large parts, the maximum run count and all four splits.
* The second recomputed the marked positions and designated splits, checked absorption of the central deficit even with ties and initial length zero, and verified the forced separation of the two large parts and the last parity and isolation arguments.

Neither found a gap. These were mathematical readings, independent of any program. They did not certify priority. The result is a written proof without Lean verification or external refereeing.

## Extension and direct check

The extension treats every fixed type $t\ge6$ in all sufficiently large degrees. A reader of the first proof independently checked this argument at Git blob `78480facfe456abad818581bd0dec1945f03486e`, including the new internal marks, change of deficit, degree threshold and the exclusion of segments containing both extra parts and either isolated original part. No gap was found.

As a separate check of the first example, run `python3 -I -B -O check.py` in this directory. The program constructs all divisors of the two examples for each $7\le r\le30$. For $r=7$ it uses the degree-43 count of 13 to exclude a missing mixed product, since five tops with at most two variables each would give at most ten immediate divisors. It then considers all $\binom{89}{5}=41{,}507{,}642$ possible five-element sets avoiding a fixed square, discarding whole classes when a cardinality bound fails. Its logic was independently checked at Git blob `f153fa45edb0b53b20e7ce1f202b5103be67acb6`.

The verifier splits by the number of tops containing $x$. At the largest degree with all allowed monomials present, each divisor involving $x$ must be covered by these tops. It checks the capacity of the remaining binary tops at each degree before enumerating completions. Accepted for this research checkpoint after static review. The execution receipt is pending. Neither mathematical proof depends on this check.

## Degree seven and the finite threshold

A separate proof gives the failure with degree vector $(1,3,6,10,15,21,a,6)$ and missing $a=17$. One of the two readers checked the argument at blob `6fe8dcd64cea8a8540a0507515bc91af36fdab92`. This included both constructions, the cyclic pairing, all possibilities with one zero and the exclusion of a double zero. This proof also stands independently of any computation.

The same reader examined the degree threshold explanation at `89657d0663fe4309df4d14954dac671dc16ebbb0` and the code at `10a68747f7e083a71553b8e3fe43ecd58518d3cf`. They checked the update from the previous dictionary, agreement of mask indices across degrees, coverage of every coordinate including the top entry and the exhaustive comparisons for two additional examples. No objection was found. The minimum socle degree and the two additional examples require the finite check. Run `python3 -I -B -O check_small.py` in this directory. This research revision records the program after static review. The execution receipt is pending.

## What happens without the monomial restriction

The two questions have different scopes. [Zanello’s Conjecture 1.1(i)](https://arxiv.org/pdf/0705.0806#page=3) concerns all level algebras in characteristic zero. The additional constructions use inverse systems to realize every midpoint considered here in this larger class. They leave Zanello’s question open.

Another independent internal reader checked the two parts of the note at blobs `d618a826fd14dabbe78a6c59211a148d82da542c` and `a243d19843ea4d761c968bb1a1eb509014f24ac5`. They verified the annihilator construction, derivatives in the symmetric example, partial sums, pairing of rows, central contribution and each additional length. They also checked independence of the extra derivative modulo the other columns and preservation of all lower entries in the two finite examples. No objection was raised. This review covered the level constructions only.

## Bounded prior-work search

I checked the source, later versions, the authors’ survey, indexed citing literature and [the MathDB entry](https://mathdb.com/p/319694/the-interval-conjecture-for-pure-o-sequences). The negative result for four variables already answers that broader entry. Searches used the author names, BMMNZ, ICP, Conjecture 4.1, survey and monograph identifiers, interval property, pure order ideals, codimension three, three variables, monomial level Hilbert functions and spelling variants of pure O-sequences.

I inspected the [OpenCitations records for the monograph](https://api.opencitations.net/index/v2/citations/doi:10.1090/s0065-9266-2011-00647-7) and [for the survey](https://api.opencitations.net/index/v2/citations/doi:10.1007/978-1-4614-5292-8_16). The merged list gave 39 distinct metadata records. I checked the titles and the 12 abstracts available from Crossref. I checked the [38 DataCite records](https://api.datacite.org/dois?query=%22pure%20O-sequences%22&page%5Bsize%5D=100) by title after the service recovered, and used narrower searches with interval and author terms. These cover Zenodo, figshare and ResearchGate where indexed. The closest matches concern other properties.

* [Tahar’s paper on three variables](https://zenodo.org/api/records/23484745/files/Pure-O-Sequences-in-Codimension-Three-05E40.tex/content), [Boyle on type three](https://doi.org/10.1215/ijm/1441790389), [Zanello on log-concavity](https://doi.org/10.1216/jca.2024.16.245), [the later type-two paper](https://arxiv.org/abs/2605.22763) and [this type-three result](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/90fc73b245b69b2faff08456727df63197d698ae/results/algebra-and-coding/r229-pure-o-type-two/SHARP-THRESHOLD.md) concern inequalities on single sequences.
* [Two unfortunate properties of pure f-vectors](https://arxiv.org/abs/1211.3708) concerns simplicial complexes, where only squarefree monomials occur. [The level interval conjectures](https://www.sciencedirect.com/science/article/pii/S0021869309001276) allow nonmonomial quotients.

I checked both permanent branches, open and closed issues and PRs, active claims and earlier work on the same objects. Full-text searches included main at `3d77bd0374c455a034f3a5ec6a0f449bc0d0e3be` and research at `c610f37f31c20742cc61d944958063809e863169` with subsequent changes checked through `9127eb70f0baf3d84e8305f0f786e1fc312a3b35` and `fa57e0bb95e8f6456580df68b3a977720b3a2de9` respectively. Related catalogue items used the same authors, matroids, shifted sums or unimodality. None settled this interval question.

Other checks included the Principia problem and solution archives at `a1b33719539381f690f2658716ce496d796bd7c9`, Omega problem files at `8ad6bb3e94bb5eb7db407d39bcaff411e14bf398`, Mathlib at `4d6159699a7cdd40c1a007c7d612ed5ddd164847`, file indices for formal conjectures, AI Math Results and Open Math Agents, and targeted searches of public repositories, Hexagon, Palomar, arXiv and indexed academic and discussion sites. The personal repositories found concerned matroids, log-concavity and unimodality. No prior resolution of the specific three-variable question was located. These checks are bounded. Conjectures.io timed out, Semantic Scholar returned a rate limit and the shared OpenAlex quota was unavailable.
