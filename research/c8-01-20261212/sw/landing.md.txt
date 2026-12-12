# Switching for main eigenvalues on trees

**Partial theorem.** For every finite tree except $K_2$, a single choice of vertex signs makes every adjacency eigenvalue with rational square main. No hypothesis is needed on the rest of the spectrum. Thus the [switching conjecture](https://doi.org/10.1016/j.laa.2020.04.029) holds in full for trees whose eigenvalues all have integral squares. This includes all integral trees and allows unbounded diameter.

[Written proof](SQUARES.md) · [Exact finite checks](check_squares.py) · [Research issue #306](https://github.com/1337isnot1337/solved-conjectures/issues/306)

An eigenvalue is **main** if it has an eigenvector whose entries have nonzero sum. Switching multiplies each edge by the product of its endpoint signs. Equivalently, before switching, the vector of signs must have nonzero projection onto each eigenspace in question.

For example, the star with $a$ leaves and $`a\ge2`$ has distinct eigenvalues $`0,\sqrt a,-\sqrt a`$. The theorem concerns all three at once. For a general tree it includes zero whenever present, every integer eigenvalue and both signs of every irrational square root of an integer in the spectrum.

## Proof and limits

Start with a minimal family of spectral conditions that would prevent every signing. A Fourier argument bounds how many vertices each condition can involve. The largest square in the family uses up enough edges that its eigenvector must live on two subtrees, at least one of which is a star apart from a single exceptional shape. Varying the signs there rules out the obstruction.

A [support criterion](SQUARES.md#a-consequence-for-the-other-eigenvalues) can also certify some trees with eigenvalues outside the stated class. The argument leaves arbitrary trees, arbitrary connected regular graphs and the [full question of Akbari and coauthors](https://arxiv.org/pdf/2609.27046#page=2) open. See also [Problem 1.6](https://arxiv.org/pdf/2609.27046#page=4) [the previous diameter-four theorem](https://github.com/Horace-Maxwell/ai4math-results/blob/main/papers/switching-diam4/note.pdf) and [families of diameter-five trees](https://github.com/claude-make-no-mistakes/diameter-five-switching).

## Verification and attribution

Run `python3 -I -O -B results/switching-main-eigenvalues/check_squares.py` from the repository root. The proof uses these finite steps. The script checks 985 small trees by integer row elimination and 28 grids by exact comparisons of linear forms. Both passed on homelab on December 12, 2026. A second calculation checked the small trees using characteristic polynomials and modular ranks of walk vectors.

The [research record](https://github.com/1337isnot1337/solved-conjectures/tree/c4de2be0cd812830d22ab6d7217967eeafef4d06/research/switching-main-eigenvalues) credits the earlier rational grouping argument. This AI-assisted proof for Cinna Davis’s collection has author checks, no independent review and no Lean formalization. The [source screen](https://github.com/1337isnot1337/solved-conjectures/issues/306#issuecomment-7650859560) and the [proof](SQUARES.md#scope-and-sources) describe the bounded search for earlier results. On December 12 a second check of the two permanent branches, issue and PR histories and the [listed venues](../../docs/prior-art-venues.md) found no matching earlier theorem. OpenAlex limited citation queries, some code searches timed out and the direct MathDB link was unavailable.
