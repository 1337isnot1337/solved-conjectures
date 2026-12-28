# Sources and checks for prescribed differences

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Tracking issue https://github.com/1337isnot1337/solved-conjectures/issues/3364

## Two questions on the same gap

Neil Hindman, Hedie Hosseini, Dona Strauss and M. A. Tootkaboni, [*Combinatorially rich sets in arbitrary semigroups*](https://doi.org/10.1007/s00233-023-10367-w), Semigroup Forum 107 (2023), 127–143. Page numbers below refer to [the authors' copy](http://www.nhindman.us/research/CRsets.pdf).

* [Question 3.5, page 11](http://www.nhindman.us/research/CRsets.pdf#page=11) asks for a J-set that fails combinatorial richness in an infinite commutative semigroup. Theorem 3.4 on [page 8](http://www.nhindman.us/research/CRsets.pdf#page=8) does this on a free noncommutative semigroup. Our example works in the positive integers under addition. By [Theorem 3.8](http://www.nhindman.us/research/CRsets.pdf#page=12) a multiplicative example follows as well.
* [Theorem 3.9](http://www.nhindman.us/research/CRsets.pdf#page=12) separates fixed column counts $`k`$ and $`k+1`$. Its examples fail the J-set test at $`k+1`$. The point here is to pass the test at **every** finite number of columns, while having no uniform index bound even at two columns.
* We use the commutative formulation in [Lemma 1.3](http://www.nhindman.us/research/CRsets.pdf#page=2), the compact ideal and membership test in [Theorem 2.6](http://www.nhindman.us/research/CRsets.pdf#page=6) and [Corollary 2.7](http://www.nhindman.us/research/CRsets.pdf#page=7), and the nested family characterization in [Definition 3.2](http://www.nhindman.us/research/CRsets.pdf#page=8).

Pintu Debnath and Sourav Kanti Patra, [*Monocromaticity of additive and multiplicative central sets and Goswami's theorem in large Integral Domains*](https://arxiv.org/abs/2405.07019v3), [Question 3.4](https://arxiv.org/pdf/2405.07019v3#page=4).

* Part (b) asks for an $`\mathrm{IP}_r^*`$ difference set for some $`r`$ for every J-set. Theorem 3.5 gives $`\mathrm{IP}^*`$, while [Theorem 3.8 and Corollary 3.9](https://arxiv.org/pdf/2405.07019v3#page=5) give the finite conclusion under the stronger two-column CR hypothesis. We prove a converse to each difference-set condition for **realization** when $`D`$ is thick, and give a negative answer to part (b). All tested sums are positive, so taking just the positive part of $`A-A`$ changes no test. In the separating example even the summands and their nonempty subsums may be chosen distinct within their respective lists.
* Part (c) has a negative answer already for a sufficiently sparse union of long intervals. Our construction keeps this property with exact control of all differences. We leave part (a) about the primes untouched.

## Proof checks

An ordered pair of columns gives a positive difference. Holding that pair fixed on all finite unions of disjoint blocks makes the differences additive. For a finite number of blocks compactness supplies the required bound independently of the input sequences. In the C-set construction different centers have gaps avoiding a whole finite neighborhood of the forbidden differences. Equal centers use only earlier points and their differences.

In the second proof the family of patterns is closed under translation and nonempty subsets. The allowed placements meet every infinite finite-sums set after a fixed translation. This yields bounded gaps, so placements can also satisfy the interval requirement for a thick $`D`$. Extra pairs for exact realization never enter the part used to construct the idempotent. In the obstruction, a power of four determines the label of its band, which is forced to agree with the label of the largest surviving power after subtraction. Divisibility then rules out a sum even with repeated summands.

| File | SHA-256 | Independent internal readings |
| --- | --- | --- |
| `PROOF.md` | `36428532c00f56bb365879fd0186aa8ebfe7a7b530a0e9669cfa4ea2ab362f4f` | One Codex reader and one Claude reader checked all four sections and compared the questions with the primary sources. |
| `PATTERNS.md` | `d429adf701548ba36538ad79d2fc4becba0986dab5dbf8df88710094898d2c8c` | The first Codex reader and another Codex reader checked all four sections. The second used the realization theorem from the first proof as an input. |

The readers used the finite unions theorem and the cited ultrafilter results. One reader had access to indexed text for the definition but limited direct access to the PDF. These were static internal readings. The theorems are [formalized in Lean](FORMALIZATION.md). There is no external referee report.

## Literature search

The [Cartesian product theorem](https://doi.org/10.1007/s00233-024-10449-3) addresses a different question in the same paper, Question 4.2. We also checked [CR sets in partial semigroups](https://doi.org/10.1016/j.topol.2025.109406), [progressions in CR sets](https://arxiv.org/abs/2211.12372), [partition and almost disjoint properties](https://arxiv.org/abs/2501.11334) and [largeness of solution sets](https://arxiv.org/abs/2402.14732). The [equation criterion](https://github.com/1337isnot1337/solved-conjectures/issues/3331) treats realizations of polynomial equations in differences. Its example of a C-set avoiding a parabola is itself CR.

We searched by title, author names, identifiers, question numbers and combinations of *J-set*, *CR-set*, *combinatorially rich*, *difference set*, *finite sums*, *IP star*, *C-set* and *commutative semigroup*. We checked both repository branches, issues and PRs, the [prior work venues](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md), arXiv and public web results, DataCite, OpenCitations, OpenAlex, Semantic Scholar, public proof and problem catalogues, Mathlib, Hexagon and Palomar. The paper on [local dynamics of delta-star sets](https://arxiv.org/abs/2610.10416) uses combinatorial richness descriptively.

The [formal-papers module](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/Ramsey/CombinatoriallyRich.lean) develops the forward implication from CR to J and related ideal results. Its two singleton counterexamples fail CR without giving a J-set. Some GitHub code and citation queries were rate limited, and the search on Conjectures.io had limited access. No earlier solution to this comparison or the inverse problem was found as of 27 December 2026. Search coverage is incomplete and cannot establish priority.
