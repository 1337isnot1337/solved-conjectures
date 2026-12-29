# Welton–Khudairi–Tuite lower general position product conjecture

**Prior work.** The conjecture was already refuted by River Zhang, Zenodo, created 15 October 2026, [doi:10.5281/zenodo.23383004](https://doi.org/10.5281/zenodo.23383004), with an unbounded gap. Cite that preprint for the disproof. This page records a different, later counterexample first posted on 26 November 2026. It is unranked and is not counted as a new resolution. [Details](PROOF.md)

**False.** For every integer $M\ge7$, two connected factors can each have lower general position number at least $M$ while their Cartesian product has a six-vertex maximal general position set. The conjectured inequality fails by an unbounded amount, even when one factor is complete and the other has diameter two.

**Lean status:** full. Prove2Me verified [@N3thunt3r69’s proof](https://github.com/1337isnot1337/solved-conjectures/blob/660f80b8aa75a573f1bc283cbe1c57db55e24dbc/integrations/mission-proofs/GOALS.md#L71) of the unbounded gap. For every $`M\ge7`$ it gives a complete factor on $`M`$ vertices, a connected second factor with minimum at least $`M`$, and a maximal general position set of size six in the product. The diameter of the second factor is an extra property of the construction.

- [Written disproof](PROOF.md)
- [Source and proof audit](AUDIT.md)
- [Exact graph checker](verify.py), run with the Python standard library using `python3 verify.py`
- [Discovery issue #854](https://github.com/1337isnot1337/solved-conjectures/issues/854)

This is Conjecture 3 of the journal article and Conjecture 2.10 of the preprint. A [connected graph of diameter four](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/welton-khudairi-tuite-terminal-set/GRAPH.md) disproves the separate conjecture that every graph has a terminal set. The proof does not depend on the checker or on Lean; no external review is claimed.

## Prove2Me submissions

- [A Cartesian product with a six-vertex maximal set and arbitrarily large factor minima](../../integrations/prove2me/missions/welton-khudairi-tuite-lower-gp-product/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_00/hex_56/Sol_Prove2MeWeltonCompleteFactorLowerGP_complete_factor_gap.lean) · [@N3thunt3r69](https://prove2.me/submissions/72d61b67-0ed2-45e6-b90f-c19b0ed8d308) · 2026-12-18. River Zhang first refuted the conjecture with a different construction attaining five. @N3thunt3r69 formalized the repository’s later complete-factor construction. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/welton-khudairi-tuite-lower-gp-product/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
