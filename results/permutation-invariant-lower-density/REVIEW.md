# Review and sources for Fremlin’s question on lower densities

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3428)

## Exact target

Problem 346Z(b) in D. H. Fremlin, *Measure Theory*, Volume 3, [Chapter 34](https://www1.essex.ac.uk/maths/people/fremlin/chap34.pdf), and Problem EV in his [list of problems](https://www1.essex.ac.uk/maths/people/fremlin/problems.pdf), version of 8 August 2025. The [landing page](README.md) quotes the question. The definition of a lower density is 341C in the same chapter. The [theorem](PROOF.md) gives a negative answer for the measure in the question and for all products of copies of a probability space over an infinite index set, except for the trivial case in which all events have probability 0 or 1. Only permutations $`g`$ with $`g^3=1`$ are used.

Problem 346Z(a), on liftings that respect coordinates, is a different question. It has a [positive answer](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/liftings-respect-coordinates/README.md).

## Proof review

Claude wrote the proof. Three separate Claude sessions that did not develop it each read the complete argument in the version with SHA-256 `1f5c9e8d8d0b45d73d9e096bdcee172f34f2ce76110b55bfb0caf8ba9243cc47` and found no gap. The published proof is this version without changes. The readers checked these points.

- The two estimates in Lemma 1 and the exchange of coordinates that changes the sign of $`W`$.
- The counting in Lemma 2, which leaves enough partners for every group of three, and the properties of the permutation $`g`$.
- The rearrangement of the series in Lemma 3 by convergence in $`L^2`$.
- The conclusion for $`\{0,1\}`$, and the general case with the conditional distribution of the coordinates and the measurability of the permutation.

The readers did not check the wording of the question, the cited exercises or earlier work. A small program of the author tested the grouping of Lemma 2 on finitely many levels. It is not part of the proof.

This is an internal mathematical review by AI systems. The proof has not been refereed. It was [formalized in Lean](FORMALIZATION.md) after this review.

## Earlier work

- Exercise 346X(b) in Fremlin’s chapter gives a lower density that is invariant under a given countable group of automorphisms. Exercise 346Y(b) gives one on a product space that is invariant under all transpositions of two coordinates. The group in the question is uncountable, and the permutations in the proof move infinitely many coordinates.
- K. Musiał, W. Strauss, N. Macheras and M. Burke have studied liftings and densities on products in many papers. We looked at titles and abstracts and found no result on invariance under permutations of the coordinates.

## Search for earlier resolutions

No earlier answer was found on 27 December 2026. The search covered arXiv, OpenAlex, DataCite (which includes Zenodo and figshare), the campaign’s local indexes of other proof collections, general web search, GitHub code search, and both branches and the issues of this repository.
