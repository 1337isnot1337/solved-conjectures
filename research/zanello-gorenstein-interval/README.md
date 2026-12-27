# The Gorenstein Interval Conjecture

OpenAI Codex and Cinna Davis, 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3170)

**Research candidate under review.** [The proposed disproof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-gorenstein-interval/PROOF.md) works by encoding a level Hilbert function into a symmetric Gorenstein one. [The initial drop lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-gorenstein-interval/RIGIDITY.md) supplies the rigidity used to recover it.

## Target

[Zanello’s Conjecture 1.1(ii)](https://arxiv.org/pdf/0705.0806#page=3), published in [Journal of Algebra 321 (2009), 2705–2715](https://doi.org/10.1016/j.jalgebra.2007.09.030), asks whether two Gorenstein Hilbert functions over a field of characteristic zero agreeing off one symmetric pair admit every simultaneous intermediate value of the pair. The other entries have to stay fixed.

The general classification of Gorenstein Hilbert functions has proved difficult even in small socle degrees. Interval behavior along each pair would give a way to infer the existence of whole families from their endpoints. A failure for level algebras, as in [part (i)](https://github.com/1337isnot1337/solved-conjectures/issues/3162), does not immediately settle this question. One must force the missing value to be impossible for every Gorenstein algebra, even those unrelated to the endpoint constructions.

## Prior results and approach

* [Park, Stanley and Zanello](https://arxiv.org/abs/1804.08745) prove the conjecture through socle degree five. [Work on a prescribed deficit](https://doi.org/10.5281/zenodo.24990826) addresses middle entries under specific conditions near maximal growth. Our proposed gap is away from the middle and the first step is a large drop.
* [The two-entry projection theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md) fixes one entry and determines all possible values of another, allowing the other entries to vary. We use its [adjacent equality case](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r401-gorenstein-hilbert-projections/supporting/stanley-r401-all-adjacent-hilbert-drop-square-zero-ideal.md). The initial drop lemma is an exposition of that input.
* The proposed new step uses a specific coefficient ideal whose relations occur in two degrees. Fixing the middle dimension to its forced minimum kills all products of the lower-degree relation with itself and its multiples. What remains of the pairing recovers a level Hilbert function with no change in the gaps between possible entries. This would realize the [quartic pencil obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/4af3aba901e0a18bd0e970805d8f43f856b88535/research/zanello-level-interval/PROOF.md) inside a Gorenstein example of socle degree 16, with a gap at degrees 5 and 11.

Initial checks covered both repository branches, open and closed issues and pull requests, arXiv, DataCite, public mathematical repositories and web searches using the conjecture name, Hilbert functions, interpolation, gaps and counterexamples. These checks found no full resolution. The literature and proof reviews are in progress.
