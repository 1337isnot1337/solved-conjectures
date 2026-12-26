# Realizing every hypertournament by dice

**Every group can have its own ranking.** Give each of $n$ players a fair die. In any group, the players roll once each and the highest roll wins. Prescribe, separately for every group of two through $r$ players, the order of their winning probabilities. Equal probabilities are allowed. There is a single choice of dice that realizes all the instructions at once.

For example, Alice and Bob can be equally likely to win head to head, Alice can be most likely to win when Carl joins, and Bob can be most likely to win when Dana joins instead. This works with arbitrary further instructions for all the other groups.

The [proof](proof.md) resolves [Joel Jeffries's Conjecture 6.27](prior-art.md) for arbitrary group size. It gives exactly $g(r)n!$ faces as in the conjecture, and also gives a polynomial alternative of $O_r(n^r)$ faces per die. Every face has a distinct positive integer label. A tie in the ranking means equal chances of winning. Individual rolls never tie across dice.

## Construction

Start with equal win counts in all games. A finite-field construction assigns each group its own places in a list of layers. A carefully chosen set of swaps moves one win from one player to another in that group and leaves every other game unchanged. Applying one transfer per strictly ranked pair gives the requested orders, including exact ties.

[Proof](proof.md) · [Source and priority check](prior-art.md) · [Review and checks](review.md) · [Integer verifier](verify.py) · [Discovery issue](https://github.com/1337isnot1337/solved-conjectures/issues/1483)

The proof is self-reviewed. There is no independent review. The construction does not determine the minimum number of faces.

**Lean status:** full. [`JeffriesHypertournaments.lean`](../../lean/Conjectures/JeffriesHypertournaments.lean) proves Conjecture 6.27 with exactly $`g(r)\cdot n!`$ faces for every $`n`$ and $`r\ge2`$. [`JeffriesHypertournamentsPolynomial.lean`](../../lean/Conjectures/JeffriesHypertournamentsPolynomial.lean) proves it with $`O_r(n^r)`$ faces for every $`n\ge1`$ and $`r\ge2`$. Only the standard axioms are used. See the [formalization scope](FORMALIZATION.md).

## Citation

If you use this result, please credit the authors, cite [Cinna Davis](https://itsdavis.com/) and the [specific proof or check](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/jeffries-hypertournaments) you used, and cite [Jeffries's original conjecture](https://hdl.handle.net/20.500.12876/Ewpa01Ov). For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

## Prove2Me submissions

- [Polynomial-size dice realizing simultaneous hypertournament scores](../../integrations/prove2me/missions/jeffries-hypertournaments/goal.lean) · [@vincentmele](https://prove2.me/submissions/3b2ebe9a-b652-479e-ac1a-0586c5497b19) · 2026-12-23 · [Lean proof](../../integrations/mission-proofs/live/jeffries-hypertournaments.lean)

  For every 2 ≤ r ≤ n, layered dice with at most C(r) nʳ faces per die satisfy the exact win-count formula for arbitrary rankings, including ties, prescribed separately for every group of two through r players. OpenAI Codex and Cinna Davis used Joel Jeffries’s balanced layers. @vincentmele ported @FarzanAhmedHossain’s Lean proofs with Claude Opus 5.5 and 5.6 and related the layer bounds and win counts to the mission definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/ca359107116653b9a4e8f3fe0fbc7b507a881224/lean/Conjectures/JeffriesHypertournamentsPolynomial.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
