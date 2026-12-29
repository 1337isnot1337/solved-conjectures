# Poset balance: the one-sided compactness obstruction

**Extremal examples.** [Dolores-Cuenca and Mendoza-Cortés, Theorem 2.1](https://arxiv.org/pdf/2612.29035v2#page=2) give a width-two poset on 23 points with smaller balance constant than every ladder with broken rungs on 23 points. This refutes Peczarski’s proposed extremal family. Their limiting examples approach about $`0.34884346`$, above one third. Peczarski’s two-comparison question is separate.

[Fathi’s Theorem 38.9](https://zenodo.org/records/23002022/files/Balanced_Pairs_in_Eight_Thin_Posets%20%281%29.pdf#page=168) gives a uniform estimate when one exterior is deleted, including common reweightings of the other side. We use a reset coupling and pass to an infinite limit.

**Scope.** A reduction of arbitrarily large bounded-incomparability-degree counterexamples to a one-sided infinite limit. This does not settle the 1/3–2/3 conjecture in any new thinness class. Written self-audit only; no independent review, formal verification, or priority claim.

The two-sided infinite Fibonacci poset is the classical interior obstruction: its central comparisons can all have balance below one-third, although its finite restrictions have good boundary comparisons. See [Aires–Chan–Pak–Panova, arXiv:2609.30888v2, §§1.3 and 4](https://arxiv.org/abs/2609.30888v2), which credits Brightwell and Brightwell–Felsner–Trotter. This note keeps the left endpoint in the limit. It does not claim that all one-sided limits are strictly balanced.

## One-sided comparison limits exist uniformly

Fix a positive bound D on incomparability degree. A reference extension on the positive integers means a poset in which every strict comparison agrees with the natural order. Consider the uniform extension of its finite prefix of length N. For any fixed event depending only on the first t positions, replace t by at least D. For N≥r≥t, compare its law to the uniform extension of the first r reference elements. The total variation distance of the first t positions is at most

```math
(1-q)^{\lfloor(r-t)/D\rfloor}, \qquad
q={1}/{\binom{2D}{D}} .
```

Indeed, the law on the first r reference elements is the law up to cut r conditioned on the reference prefix ideal there. Couple backward from r with the unconditional extension, using the [common reset atom](https://github.com/1337isnot1337/solved-conjectures/blob/f8e88c384737d9c1daaedf8121ea2d66b6fcc168/research/one-third-two-thirds-bounded-range-window.md) of mass at least q in each D-step. Both backward kernels use the same earlier endpoint, the empty ideal. The final attempted step ends at or above t≥D, so its reverse bridge still has room for the second D-step half. Once the two states meet, couple all earlier steps identically. This proves the estimate. For a comparison of two fixed labels, their ranks are no more than their reference indices plus D, so fix such a t. The probabilities of the two orders have one-sided limits and the estimate is uniform over valid reference posets of that degree bound.

## Extracting a half-line obstruction

Suppose there exist arbitrarily large finite posets of range at most D with connected incomparability graph that violate the conjecture. Pick a reference extension of each and take a diagonal subsequence in which every finite reference prefix has a stable induced order, with size tending to infinity. The resulting half-line order has incomparable degree at most D. Its incomparability graph is connected: every finite cut in each sufficiently large finite poset is crossed by an incomparability edge, and such an edge has reference span at most 2D−1. Thus the existence of an edge crossing any fixed cut is visible in a bounded stable prefix. In an order respecting the reference, distinct incomparability components are intervals: if an outside element lay between vertices of a component, an incomparability path within it would have an edge spanning that outside element, whose two comparable endpoints would then be comparable by transitivity. Hence crossing every cut implies one component.

Fix two labels and an arbitrarily large reference prefix r containing them and the required rank buffer. For large members of the diagonal subsequence this prefix is identical to the half-line prefix. The uniform backward bound controls the difference of both finite and half-line comparison probabilities from the same truncated probability, by an error tending to zero as r grows. Since every pair in each finite counterexample has balance strictly below one-third, every fixed pair in this connected half-line limit has balance at most one-third. Equality can emerge in the limit.

Consequently, if every connected half-line reference poset of degree bound D has a pair with one-sided balance **strictly greater** than one-third, there is a finite upper bound on the sizes of connected finite counterexamples of that degree bound. A remaining finite verification would still be needed; no such half-line premise is proved here. By the same compactness and uniform comparison continuity, the strict premise would give a uniform prefix size and a positive margin for witnesses across all such half-lines, not just an unrelated late witness in each. For the corresponding statement on finite posets with several incomparability components, each component is a consecutive ordinal summand and uniform extension comparison probabilities within it are unchanged. Thus the connected reduction loses no infinite family of distinct connected obstructions but does not rule out padding a fixed small counterexample by arbitrary ordinal summands.

The converse is not valid merely from these arguments: a half-line with all balances at most one-third need not produce finite counterexamples, as the far right boundary can supply a balanced pair. The infinite Fibonacci example cited above is two-sided and does not itself dispose of this one-sided test.
