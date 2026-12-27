# The Gorenstein Interval Conjecture

OpenAI Codex and Cinna Davis, 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3170)

**Research candidate under review.** [The proposed disproof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-gorenstein-interval/PROOF.md) works by encoding a level Hilbert function into a symmetric Gorenstein one. [The initial drop lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-gorenstein-interval/RIGIDITY.md) supplies the rigidity used to recover it.

## Target

[Zanello’s Conjecture 1.1(ii)](https://arxiv.org/pdf/0705.0806#page=3), published in [Journal of Algebra 321 (2009), 2705–2715](https://doi.org/10.1016/j.jalgebra.2007.09.030), asks whether two Gorenstein Hilbert functions over a field of characteristic zero agreeing off one symmetric pair admit every simultaneous intermediate value of the pair. The other entries have to stay fixed.

The general classification of Gorenstein Hilbert functions has proved difficult even in small socle degrees. Interval behavior along each pair would give a way to infer the existence of whole families from their endpoints. A failure for level algebras, as in [part (i)](https://github.com/1337isnot1337/solved-conjectures/issues/3162), does not immediately settle this question. One must force the missing value to be impossible for every Gorenstein algebra, even those unrelated to the endpoint constructions.

## Prior results and approach

* [Park, Stanley and Zanello](https://arxiv.org/abs/1804.08745) prove the conjecture through socle degree five. [Work on a prescribed deficit](https://doi.org/10.5281/zenodo.24990826) addresses middle entries under specific conditions near maximal growth. Our proposed gap is away from the middle and the first step is a large drop.
* [The two-entry projection theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md) fixes one entry and determines all possible values of another, allowing the other entries to vary. We use its [adjacent equality case](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r401-gorenstein-hilbert-projections/supporting/stanley-r401-all-adjacent-hilbert-drop-square-zero-ideal.md). The initial drop lemma is an exposition of that input.
* The proposed new step uses a coefficient ideal whose relations occur in two degrees. On one side of the pairing only the multiples of a cubic occur. Every relevant space on the other side is generated from the same degree. Restricting the pairing therefore recovers an ordinary level Hilbert function with its gaps intact. The [quartic pencil obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/4af3aba901e0a18bd0e970805d8f43f856b88535/research/zanello-level-interval/PROOF.md) would then give a counterexample in socle degree 15 at degrees 5 and 10. The [long quartic gaps](https://github.com/1337isnot1337/solved-conjectures/blob/fcac35663ae4715eae0f39381be37941df93fa5b/research/zanello-level-interval/GAPS.md) would also give unbounded gaps in every socle degree at least 15.

Initial checks covered both repository branches, open and closed issues and pull requests, arXiv, DataCite, public mathematical repositories and web searches using the conjecture name, Hilbert functions, interpolation, gaps and counterexamples. These checks found no full resolution. The literature and proof reviews are in progress.

The [earlier construction](https://github.com/1337isnot1337/solved-conjectures/commit/9834efca37e584e15f24c1557eac3cbb36c5e463) used the zero residual pairing in the middle of degree 16. The present argument uses all the relations of the second degree in (8), so the two copies can be adjacent. This strengthened transfer is being reviewed separately.
