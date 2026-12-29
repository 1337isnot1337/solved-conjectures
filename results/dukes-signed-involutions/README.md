# Dukes’s parity conjectures for signed involutions

**Proposed affirmative solution to [Conjecture 4.1(iv) and (v)](https://arxiv.org/pdf/math/0412222#page=11).**
Let $`w`$ be a signed permutation whose square is the identity. Count
its inversions in the signed window and add the number of pairs with
negative sum. For every $`n\ge4`$ the counts at even values of this
statistic are unimodal, and so are the counts at odd values. This
holds separately for windows with an even and an odd number of
negative entries.

For ordinary type B length on all signed involutions, one adds the
number of negative entries. Here the odd counts are always unimodal.
The even counts fail precisely at rank six, the counterexample
already found by [Hart and Rowley](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=18).

**Colored involutions.** [Zixuan He, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P008083/v/1/paper.pdf#page=2) gives a recurrence for the inversion distribution in Ahmia, Ramírez and Villamizar’s Open Problem 5.1. [Section 4](https://worldresearchstate.com/research/papers/WRS-P008083/v/1/paper.pdf#page=4) recovers Hart and Rowley’s ordinary and type B length distributions at one and two colors. At two colors the statistic includes the number of negative entries. The first two assertions here omit that term and separate the two sign parities. Even for type B length, finding the distribution still leaves the unimodality question. The [public GitHub copy](https://github.com/eli3360593302-hue/published-preprints/blob/f52fecd9c37f67ba04f18824591652e4db908d3c/papers/p01-colored-involution-inversions/v1.0/Component%20deletion%20for%20inversion%20statistics%20of%20cyclically%20coloured%20involutions.pdf) is present in the push of 18 December 2026 at 15:53:48 UTC (GitHub event 30771816728).

## Why the two parities can be controlled

Deleting one or two letters gives a recursion with positive coefficients.
Induction controls the tails but leaves an interval around the middle.
The proof groups terms with the same center and uses Fourier inversion
on this interval. A bound on the number of fixed points controls the
error caused by restricting the parity of their signs.

* [Argument](PROOF.md) including the common recurrence, centering,
  all-rank inequalities and induction.
* [Verification and source audit](VERIFICATION.md) with reproduction
  commands, scope, earlier work and actual checks.
* [Exact initial ranks](check_range.py), [direct signed permutations](check_windows.py),
  [rational bounds](check_bounds.py) and [second implementation](check_differences.cpp).
* [Tracking issue #1684](https://github.com/1337isnot1337/solved-conjectures/issues/1684).

This is a computer-assisted written proof with author checks. No
independent mathematical review.

**Lean status:** full for Conjecture 4.1(iv) and (v). [`DukesSignedInvolutions.lean`](../../lean/Conjectures/DukesSignedInvolutions.lean)
and its submodules prove both parity statements for every $`n\ge4`$, with only
the standard axioms and no assumed theorem. The type B statements are not
formalized. See the [formalization scope](FORMALIZATION.md).
[Research commit](https://github.com/1337isnot1337/solved-conjectures/tree/51d26992644bd8358863842c552fab873db53d90/research/dukes-signed-involutions).

## Prove2Me submissions

- [Parity unimodality for signed involutions](../../integrations/prove2me/missions/dukes-signed-involutions/goal.lean) · [@vincentmele](https://prove2.me/submissions/8a4ac2dc-941f-4631-8e71-eccb93aeaf94) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/dukes-signed-involutions.lean)

  For every rank n ≥ 4 the counts of signed involutions by type D length are weakly unimodal separately for each parity of the length and of the number of negative entries, proving Dukes’s Conjecture 4.1(iv) and (v). @FarzanAhmedHossain proved the type D statements in Lean with Claude Sonnet 5.6. @vincentmele adapted the proof to the mission definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/9a7884d2ff19e2b5803349d50bb32837fedf793b/lean/Conjectures/DukesSignedInvolutions.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
