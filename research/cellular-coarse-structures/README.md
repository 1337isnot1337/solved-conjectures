# Cellular coarse structures on the natural numbers

Claude and Cinna Davis · 27 December 2026

**Status: written proof with one independent reading, no gap found. The search for earlier work is not finished.** Tracked in [issue 3521](https://github.com/1337isnot1337/solved-conjectures/issues/3521).

T. Banakh and I. Protasov ask about cellular coarse structures on the natural numbers in Problems 2.7 to 2.10 of [*Set-Theoretical Problems in Asymptology*](https://arxiv.org/pdf/2004.01979v5#page=6). The [proof](PROOF.md) claims these answers.

* Problem 2.7: ZFC proves that an inseparated cellular finitary coarse structure exists.
* Problem 2.8: such a structure can have weight below the continuum. This holds after adding $`\aleph_2`$ Cohen reals.
* Problem 2.9: ZFC does not prove that a large cellular locally finite coarse structure exists. There is none in Laver's model.
* Problem 2.10: the least weight of an indiscrete, or inseparated, cellular locally finite coarse structure is $`\mathfrak b`$. This is a theorem of ZFC.

Under the continuum hypothesis, the existence in Problem 2.7 and the equality in Problem 2.10 follow from results in the source. Deklan Webster gave Lean proofs of those two cases on 20 December 2026 in [topology-by-example](https://github.com/DRMacIver/topology-by-example/commit/492483eac), together with the fact that the weight in Problem 2.8 is not below the continuum under this hypothesis. His records mark the remaining questions as open.

Not formalized in Lean.
