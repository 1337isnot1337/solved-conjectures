# 1/3–2/3 conjecture

**External proofs.** [Steven Heilman’s submission](https://hexagonmath.org/2612.02085v2) credits GPT Astra 6.3 and a strategy suggested by Swee Hong Chan. [Aires, Bai, Chan and Heilman](https://hexagonmath.org/pdf/2612.03278v1#page=1) report a Lean formalization. In their [published archive](https://github.com/sheilman77/one_third_two_thirds_formal/blob/2653622556af6971f11ee0e3304bd5c648eef38e/NOTT-native-decide.zip), `native/NativeTheorem.lean` takes Kahn–Saks log-concavity as an explicit hypothesis and the finite check uses [`native_decide`](https://github.com/sheilman77/one_third_two_thirds_formal/blob/2653622556af6971f11ee0e3304bd5c648eef38e/README.md#L7-L15). [Andres Aguilera](https://arxiv.org/pdf/2612.27594v1#page=1) separately reports a Lean proof including Kahn–Saks. We compared the statements and did not rebuild either development.

**Status:** Earlier partial result. The papers below place the local comparison and rank-one arguments in context.

**Lean status:** none.

**Extremal examples.** [Dolores-Cuenca and Mendoza-Cortés, Theorem 2.1](https://arxiv.org/pdf/2612.29035v2#page=2) give a width-two poset on 23 points with smaller balance constant than every ladder with broken rungs on 23 points. This refutes Peczarski’s proposed extremal family. Their limiting examples approach about $`0.34884346`$, above one third. Peczarski’s two-comparison question is separate.

**Earlier comparison theorem.** [Kevin Fathi’s September paper, Theorem 38.9](https://zenodo.org/records/23002022/files/Balanced_Pairs_in_Eight_Thin_Posets%20%281%29.pdf#page=168), [deposited 27 September 2026](https://zenodo.org/records/23002022), already bounds the change in a pair’s comparison probability after deleting distant elements from either or both ends. Its error decays exponentially with the buffer size at fixed incomparability degree. Our reset argument controls total variation for the whole segment of the extension between two ranks. We claim no priority for exponential locality of comparisons.

Fathi also gave an earlier [rank-one constraint](https://zenodo.org/records/23002022/files/Balanced_Pairs_in_Eight_Thin_Posets%20%281%29.pdf#page=109) on exterior weights. See the [comparison of the two factorizations](RANK-ONE-BOUNDARY.md).

[Tyler B. Hughes’s work on poset balance](https://zenodo.org/records/25404041/files/poset-balance-one-third-v5.pdf#page=1) reports other bounded-degree results. The cited manuscript is version 5.

When each element is incomparable to at most a fixed number of elements, deleting remote ends of a reference linear extension changes a local comparison probability by an exponentially small amount. The proof gives a sharp local reset probability, an exact finite test that does not require slack above one-third, and a conditional finite-state criterion for a cutoff among posets avoiding a specified list of such local tests. It gives neither a new universal balance constant nor a new result at a particular thinness.

[Rank-one boundaries](RANK-ONE-BOUNDARY.md) constrain the possible mixtures by ideal counts. [One-sided limits](ONE-SIDED-LIMIT.md) show that arbitrarily large connected bounded-range counterexamples would produce a half-line with no strictly balanced comparison.

A [chain-star seam](CHAIN-STAR-SEAM.md) preserves exact one-third balance when one side contains a half-balanced pair, even when the seam breaks the symmetry on that side. [Golden chain-star seams](GOLDEN-CHAIN-STAR.md) obtain Peczarski’s stronger two-comparison property. [Seam chains](SEAM-CHAINS.md) give an exact block transfer, with a canonical chain determined by nonpendant incomparability bridges. [Two-chain interfaces](TWO-CHAIN-INTERFACE.md) have an exact weighted grid and [positive association](INTERFACE-FKG.md). A [connected infinite family](CROSSING-OBSTRUCTION.md) has no balanced cross pair even when crossing is frequent and one side has a half-balanced pair. The [interface threshold criteria](INTERFACE-THRESHOLD-GOLD.md) give fixed two-comparison certificates under conditional fairness or suitable exposed-chain conditions. The [survival-weighted sweep](SURVIVAL-WEIGHTED-SWEEP.md) bounds late jumps, the [exact reinsertion count](INTERFACE-EXACT-JUMP.md) gives a two-sided test, and [survival log-concavity](SURVIVAL-LOG-CONCAVITY.md) constrains realizable weights. A [rank sweep](INTERFACE-RANK-SWEEP.md) bounds the pooled no-crossing tail.

[Proof and written audit](PROOF.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/2255)
