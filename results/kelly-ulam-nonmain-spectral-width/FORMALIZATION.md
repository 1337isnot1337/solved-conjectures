# Lean formalization: the narrow non-main spectrum

Module: [`lean/Conjectures/NonMainSpectralWidth.lean`](../../lean/Conjectures/NonMainSpectralWidth.lean). Namespace: `NonMainSpectralWidth`.

## What is proved

`isomorphic_of_narrow_nonmain` proves the switching part of [Sections 2 and 2a](PROOF.md). Let `G` and `H` be graphs on the same set of `n ≥ 3` vertices with the same walk vectors `A ^ k *ᵥ 1`. Let `K` be the orthogonal complement of the walk vectors. Suppose that for every `z ∈ K` both adjacency matrices satisfy `‖(A - c I) z‖ ≤ r ‖z‖`, where `(n - 1) r ^ 2 < n`. Then `G` and `H` are isomorphic.

With `r = δ / 2` the inequality reads `δ < 2 √(n / (n - 1))`, the written bound.

## What is assumed rather than proved

The theorem takes two facts as hypotheses:

- the two graphs have the same walk vectors, and
- the spectrum of each on `K` lies in the same interval `[c - r, c + r]`.

The written argument obtains both for graphs with the same vertex deck from Tutte's reconstruction of the characteristic polynomials and the rooted walk reconstruction. Neither is formalized here, so the module does not by itself prove that a graph with narrow non-main spectrum is reconstructible from its deck.

## Not formalized

The second variant of Section 2a under `δ < √6`, the pruning criterion of Section 3, and the deck reconstruction of Section 1.

## Differences from the written proof

The written proof connects the two submatrices of each discrepancy cycle by Ryser's interchange theorem. Here every column of `B - A` has at most one entry of each sign. So for any mismatched edge there is a checkerboard in one of the two graphs, and exchanging two vertices there repairs three mismatched edges while creating at most one. Induction on the number of mismatches replaces the appeal to Ryser. The switching lemma also needs no midpoint normalization.

## Existing Lean search

On 31 December 2026 we searched every branch of this repository. We found no Lean for this result. `EdgeReconstructionMinDegree.lean` concerns edge decks and a different question.

## Checks

The module builds under the pinned toolchain. The targeted gate reports only `propext`, `Classical.choice` and `Quot.sound` and replays the module in the kernel. No independent review.

## Credit

The mathematics is by the authors of this result, using the cited work of Tutte, Godsil and McKay, and Ryser. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this formalization with Claude.
