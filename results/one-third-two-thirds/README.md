# 1/3–2/3 conjecture

**Outside results.** [Steven Heilman’s submission](https://hexagonmath.org/2612.02085v2) reports a computer-assisted proof for all finite posets in the conjecture. It credits GPT Astra 6.3 and a strategy suggested by Swee Hong Chan. The bounded-incomparability results here are separate. We have not reproduced the outside computation.

**Status:** Earlier partial result. The papers below place the local comparison and rank-one arguments in context.

**Lean status:** none.

**Earlier comparison theorem.** [Kevin Fathi’s September paper, Theorem 38.9](https://zenodo.org/records/23002022/files/Balanced_Pairs_in_Eight_Thin_Posets%20%281%29.pdf#page=168), [deposited 27 September 2026](https://zenodo.org/records/23002022), already bounds the change in a pair’s comparison probability after deleting distant elements from either or both ends. Its error decays exponentially with the buffer size at fixed incomparability degree. Our reset argument controls total variation for the whole segment of the extension between two ranks. We claim no priority for exponential locality of comparisons.

Fathi also gave an earlier [rank-one constraint](https://zenodo.org/records/23002022/files/Balanced_Pairs_in_Eight_Thin_Posets%20%281%29.pdf#page=109) on exterior weights. See the [comparison of the two factorizations](RANK-ONE-BOUNDARY.md).

When each element is incomparable to at most a fixed number of elements, deleting remote ends of a reference linear extension changes a local comparison probability by an exponentially small amount. The proof gives a sharp local reset probability, an exact finite test that does not require slack above one-third, and a conditional finite-state criterion for a cutoff among posets avoiding a specified list of such local tests. It gives neither a new universal balance constant nor a new result at a particular thinness.

[Rank-one boundaries](RANK-ONE-BOUNDARY.md) constrain the possible mixtures by ideal counts. [One-sided limits](ONE-SIDED-LIMIT.md) show that arbitrarily large connected bounded-range counterexamples would produce a half-line with no strictly balanced comparison.

A [chain-star seam](CHAIN-STAR-SEAM.md) preserves exact one-third balance when one side contains a half-balanced pair, even when the seam breaks the symmetry on that side. [Golden chain-star seams](GOLDEN-CHAIN-STAR.md) obtain Peczarski’s stronger two-comparison property. [Seam chains](SEAM-CHAINS.md) give an exact block transfer, with a canonical chain determined by nonpendant incomparability bridges. [Two-chain interfaces](TWO-CHAIN-INTERFACE.md) have an exact weighted grid and [positive association](INTERFACE-FKG.md). A [connected infinite family](CROSSING-OBSTRUCTION.md) has no balanced cross pair even when crossing is frequent and one side has a half-balanced pair. The [interface threshold criteria](INTERFACE-THRESHOLD-GOLD.md) give fixed two-comparison certificates under conditional fairness or suitable exposed-chain conditions. The [survival-weighted sweep](SURVIVAL-WEIGHTED-SWEEP.md) bounds late jumps, the [exact reinsertion count](INTERFACE-EXACT-JUMP.md) gives a two-sided test, and [survival log-concavity](SURVIVAL-LOG-CONCAVITY.md) constrains realizable weights. A [rank sweep](INTERFACE-RANK-SWEEP.md) bounds the pooled no-crossing tail.

[Proof and written audit](PROOF.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/2255)
