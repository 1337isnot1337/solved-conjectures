# Review and sources for Fremlin’s question on liftings

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3489)

## Exact target

Problem 346Z(a) in D. H. Fremlin, *Measure Theory*, Volume 3, [Chapter 34](https://www1.essex.ac.uk/maths/people/fremlin/chap34.pdf). The [landing page](README.md) quotes the question. The definition of “respects coordinates” is 346A in the same chapter, and products are completed products. The [theorem](PROOF.md) gives a positive answer for all families. Problem EU in the [list of problems](https://www1.essex.ac.uk/maths/people/fremlin/problems.pdf), version of 8 August 2025, is the case of a sequence of spaces.

Problem 346Z(b), on lower densities that are invariant under all permutations of the coordinates, is a different question. It has a [negative answer](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/permutation-invariant-lower-density/README.md).

## Proof review

Claude wrote the proof. Three separate Claude sessions that did not develop it each read the complete argument in the version with SHA-256 `c816d0df74a7f587fe7a6d8f9af457da345902c756fd9a48087e634ede625ce1` and found no gap. One of them had read an earlier version and asked for the condition $`\varphi X=X`$ in the definition of a lower density, which was added in this version. Another one found a misprint in Section 3, where $`\Phi(K)=K`$ stood for $`\Phi(C)=C`$. The published proof corrects this one symbol and is otherwise the version that they read. They checked these points.

- Proposition 1: the conditions are closed and open in the product of ultrafilter spaces, finitely many of them can be satisfied by one ultrafilter on the larger product, and the result is a lifting on a complete space.
- Proposition 2: the successor step, limit steps of countable and uncountable cofinality, and the compatibility of the densities with the maps that repeat or select coordinates.
- Section 3: the density for arbitrary factors, the use of Fubini’s theorem for the exceptional points, and that finitely many arbitrary points can be treated at the same time.

The readers did not check the numbers of the cited theorems, the wording of the question or earlier work.

The proof uses these theorems without proof.

- Infinite powers of a probability space are Maharam-type-homogeneous (334E in [Chapter 33](https://www1.essex.ac.uk/maths/people/fremlin/chap33.pdf)).
- Maharam’s theorem in the form that such a space has a measure preserving map to some $`\{0,1\}^\kappa`$ which induces an isomorphism of the measure algebras, and that these maps can be combined to a map of the products (346E, parts (a) and (b) of the proof, in Chapter 34).
- The martingale convergence theorem and Tychonoff’s theorem.

This is an internal mathematical review by AI systems. The proof has not been refereed. A [Lean formalization](FORMALIZATION.md) was added later. It avoids Maharam’s theorem.

## Earlier work

- Fremlin’s chapter proves the statement if all factors are Maharam-type-homogeneous (346E). For arbitrary factors it gives a lower density that respects coordinates (346G) and a lifting that respects single coordinates and the initial segments of a well-ordering (346H, due to Macheras and Strauss). The step with auxiliary coordinates in Section 3 of our proof is his method in 346F and 346G.
- N. D. Macheras, K. Musiał and W. Strauss, [Linear liftings respecting coordinates](https://doi.org/10.1006/aima.2000.1928), Adv. Math. 153 (2000), prove that linear liftings with this property exist for all families. We know this paper from its abstract.
- M. R. Burke, N. D. Macheras and W. Strauss ask in Question 5.19 of [arXiv:2511.22058](https://arxiv.org/abs/2511.22058) (November 2025) for a vector lifting that respects coordinates on every product and refer to Fremlin’s definition 346A. We do not claim more about this question than what follows from the theorem for completed products.
- K. Musiał has recent papers on liftings of products of two spaces, among them [arXiv:2601.06538](https://arxiv.org/abs/2601.06538) and [arXiv:2612.35265](https://arxiv.org/abs/2612.35265). They treat sections of measurable sets and not this question.

## Search for earlier resolutions

No earlier answer was found on 27 December 2026. The search covered arXiv, DataCite (which includes Zenodo and figshare), the papers that cite the paper from 2000 according to Semantic Scholar, general web search, and the issues of this repository.
