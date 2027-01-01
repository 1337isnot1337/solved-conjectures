# Switching under a common spectral bound

The module [`lean/Conjectures/NonMainSpectralWidth.lean`](../../lean/Conjectures/NonMainSpectralWidth.lean) uses the namespace `NonMainSpectralWidth`.

## What is proved

`isomorphic_of_narrow_nonmain` proves the switching part of [Sections 2 and 2a](PROOF.md). Let `G` and `H` be graphs on the same set of `n ≥ 3` vertices with the same walk vectors `A ^ k *ᵥ 1`. Let `K` be the orthogonal complement of the walk vectors. Fix a common center `c` and a radius `r ≥ 0`. Suppose that for every `z ∈ K` both adjacency matrices satisfy `‖(A - c I) z‖ ≤ r ‖z‖`, where `(n - 1) r ^ 2 < n`. Then `G` and `H` are isomorphic.

Lean uses squared norms and `r ^ 2`, so either sign of its parameter gives the same bound with radius `|r|`. With `r = δ / 2` the inequality reads `δ < 2 √(n / (n - 1))`, the written bound.

## Inputs from the written proof

The switching argument uses two facts.

- the two graphs have the same walk vectors, and
- the spectrum of each on `K` lies in the same interval `[c - r, c + r]`.

The operator bound is the Lean hypothesis. The interpretation in terms of a spectral interval uses the spectral theorem in the written proof. The written argument obtains both facts for graphs with the same vertex deck from Tutte's reconstruction of the characteristic polynomials and the rooted walk reconstruction. Neither is formalized here, so the module does not by itself prove that a graph with narrow non-main spectrum is reconstructible from its deck.

## Not formalized

The second variant of Section 2a under `δ < √6`, the pruning criterion of Section 3, and the deck reconstruction of Section 1.

## Differences from the written proof

The written proof connects the two submatrices of each discrepancy cycle by Ryser's interchange theorem. Here every column of `B - A` has at most one entry of each sign. So for any mismatched edge there is a checkerboard in one of the two graphs, and exchanging two vertices there repairs three mismatched edges while creating at most one. Induction on the number of mismatches replaces the appeal to Ryser. For the checkerboard on `u, v, x, y`, the lemma `switch` assumes equal walk counts for `u` and `v` in the reference graph. It proves that their adjacencies in the graph being switched agree outside those four vertices.

## Existing Lean search

On 31 December 2026 we searched every branch of this repository. We found no Lean for this result. `EdgeReconstructionMinDegree.lean` concerns edge decks and a different question.

## Checks

The pinned build checks the module with warnings treated as errors. The audit checks every declaration against the allowed axioms, and the Lean kernel replays the module. The full deck argument has no independent review.

## Credit

The written proof above cites work by Tutte, Godsil and McKay, and Ryser. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [switching argument](https://github.com/1337isnot1337/solved-conjectures/pull/3969) with Claude Sonnet 5.6.
