# Sources and checks for the matrix criterion

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Tracking issue https://github.com/1337isnot1337/solved-conjectures/issues/3373

## What the question says

Pintu Debnath, [*A concept of largeness of combinatorially rich sets*](https://doi.org/10.1007/s00233-025-10504-7), Semigroup Forum 110 (2025). We use the [second arXiv version](https://arxiv.org/abs/2402.14732v2), dated 19 June 2024. We could verify the journal metadata but could not check the full journal text. All numbering and comments about wording below concern this specified preprint.

* On [page 2](https://arxiv.org/pdf/2402.14732v2#page=2), Definition 1.6 gives the bounded array test. Definition 1.7 carries the heading “Essential CR-set” and uses an idempotent in $`\mathrm{CR}(S)`$. The sentence under that heading calls the set a C-set. We use **essential CR** for this property and **C-set** for the analogous one using J-sets.
* Theorem 1.8(b) and Question 1.9 both say CR. With that wording the odd numbers and Schur's theorem already refute the assertion, including the implication from (a) to (b) of the theorem. Throughout we take the target power to have one coordinate per row. A zero column makes the example square if needed.
* The paragraph after Definition 1.7 places essential CR between central and C-set. Theorems 1.4 and 1.5 concern these latter two properties. This suggests asking the question even for essential CR targets. We answer it for **every** finite rational matrix over both the positive integers and the integers. Our counterexample for Schur pairs under the stronger hypothesis has many solutions. The obstruction concerns two-column tests with a uniform bound on the number of rows.
* [Corollary 2.5, page 4](https://arxiv.org/pdf/2402.14732v2#page=4) gives preservation of ordinary CR sets over the integers under the integral condition. An elementary quotient argument gives necessity. The integral and rational conditions differ already for the single form $`2x`$.

## Inputs and related results

Hindman, Hosseini, Strauss and Tootkaboni, [*Combinatorially rich sets in arbitrary semigroups*](https://doi.org/10.1007/s00233-023-10367-w), give the commutative test in [Lemma 1.3](http://www.nhindman.us/research/CRsets.pdf#page=2) and the compact ideal and membership statements in [Theorem 2.6](http://www.nhindman.us/research/CRsets.pdf#page=6) and [Corollary 2.7](http://www.nhindman.us/research/CRsets.pdf#page=7).

Hindman and Strauss, [*Image partition regular matrices and concepts of largeness*, Theorem 1.4(c)](https://nyjm.albany.edu/j/2020/26-12p.pdf#page=3), supply the C-set preimage used in Section 2. Their theorem gives no uniform row bound. The [finite unions theorem](https://people.dm.unipi.it/dinasso/ULTRABIBLIO/Baumgartner%20-%20A%20short%20proof%20of%20Hindman%27s%20Theorem%20%281974%29.pdf#page=1) supplies the finite instance in Section 3 by compactness.

Three earlier problems here concern [other idempotent families](https://github.com/1337isnot1337/solved-conjectures/issues/3218), [positive upper Banach density and J-sets](https://github.com/1337isnot1337/solved-conjectures/issues/3244) and [prescribed differences](https://github.com/1337isnot1337/solved-conjectures/issues/3364). The last construction can prohibit differences altogether. Here the selected differences must still occur in the target to pass the two-column tests. The new construction restricts the residues of **both endpoints** whenever such a difference occurs. This lets a single linear relation among the rows rule out all the required pairs of images.

## Proof checks

Two independent internal readers, one using Codex and one using Claude, checked the entire classification, the criterion over the integers and the counterexamples against SHA-256 `898148e6e31e26dd6d8050d59bd53a5159582c59c5bcecd36bfd72a1bae8a2ca` of `PROOF.md`. They compared Question 1.9, Theorem 1.8 and the C-set theorem with the sources. One reader used indexed text for some background on combinatorial richness because direct access to that PDF was limited.

* The positive correction is chosen after the common subsum. A further choice of indices could lose the required uniformity. The compact intersection used to recover an idempotent is closed under the stated order of addition.
* All unions of the chosen disjoint blocks use one ordered pair of columns, hence one modulus. For offsets inherited from earlier blocks, the new center plus the pattern element is exactly divisible by that modulus. This prevents any increase in the phase error.
* The same index $`j`$ works for every row in the final two-column obstruction. Taking absolute differences allows signs to vary and the bound on the sum of errors is strict. Zero rows and the embedding from the positive integers into the integers are covered separately.

These are internal static readings. There is no external referee report. A [Lean formalization](FORMALIZATION.md) was added later.

## Literature search

We searched by title, identifiers, authors, theorem and question numbers, and combinations of *image partition regular*, *rational matrix*, *solution set*, *essential CR*, *combinatorially rich*, *Schur*, *preimage* and *C-set*. We checked both repository branches, issues and PRs, the [prior work venues](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md), arXiv, public web results, DataCite, OpenAlex, OpenCitations, Semantic Scholar, public problem and proof catalogues, Mathlib, Hexagon and Palomar.

Related papers discuss [Cartesian products](https://doi.org/10.1007/s00233-024-10449-3), [partial semigroups](https://doi.org/10.1016/j.topol.2025.109406), [essential CR near zero](https://arxiv.org/abs/2401.06682) and [partition properties](https://arxiv.org/abs/2501.11334). The [formal-papers module](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/Ramsey/CombinatoriallyRich.lean) includes background on the CR ideal. Some code searches, citation queries and access to Conjectures.io were limited. We found no previous classification as of 27 December 2026. This search cannot establish priority.
