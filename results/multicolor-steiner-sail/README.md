# Multicolor Steiner triple system sail problem

**Lean status:** none.

For every fixed number of colors, almost every Steiner triple system has a positive density of monochromatic sails in every vertex subset of fixed positive density, simultaneously for all block colorings.

A deterministic bound also gives nearly spanning disjoint sail packings in systems with a sufficiently small independence number. The arbitrary-host multicolor question remains open. The previously settled two-color question has a [separate proof](../steiner-triple-system-sail/PROOF.md). [Granath, Gyárfás, Hardee, Watson and Wu](https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf)

For every sufficiently large admissible order, some system admits a 45-coloring in which every monochromatic sail meets a small set in at least three points. The fraction of points in that set tends to zero faster than any fixed inverse power of the logarithm of the order. Thus the general multicolor problem cannot be settled by proving a linear packing for all hosts.

## Proofs

- [Uniformly random systems and positive sail density](random-systems.md)
- [Independence bounds and deterministic packings](PROOF.md)
- [Small sets meeting every monochromatic sail](mixed-fields.md) · [Author audit](MIXED-AUDIT.md) · [Finite checks](check_mixed.py)

**Review record.** Independent proof review is pending. [Discussion and checks](https://github.com/1337isnot1337/solved-conjectures/issues/852) · [Original research files](https://github.com/1337isnot1337/solved-conjectures/tree/17fbd24838da0aff7b8081d6338b5e03d601893b/research/multicolor-steiner-sail).

If you use these results, please credit the authors of the original problem and the proof you use, and cite [Cinna Davis’s site](https://itsdavis.com/) and the specific source you use, such as the [random-host proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/multicolor-steiner-sail/random-systems.md) or the [45-color construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/multicolor-steiner-sail/mixed-fields.md).
