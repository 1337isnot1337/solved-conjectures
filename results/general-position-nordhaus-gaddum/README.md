# Chandran–Di Stefano–Haritha–Thomas–Tuite general-position conjecture

**True.** For every finite graph on $n$ vertices, the independent general-position chromatic numbers of the graph and its complement sum to at most $n+1$ and multiply to at most $((n+1)/2)^2$. The proof first bounds the sum of the independent general-position chromatic number of the graph and the ordinary chromatic number of its complement by $n+1$. For one orientation of every complementary pair the two chromatic parameters of the complement coincide, giving the asserted sum bound.

- [Complete written proof](PROOF.md)
- [Source, priority and review](AUDIT.md)
- [Independent finite checker](verify.py), run with the Python standard library using `python3 verify.py`
- [Discovery issue #851](https://github.com/1337isnot1337/solved-conjectures/issues/851)

This resolves both general-position assertions of Conjecture 9.3. They use shortest paths, not all induced paths. The [separate monophonic product assertion is false](../monophonic-product-nordhaus-gaddum/). The written proof does not depend on the checker or on Lean. No external refereeing is claimed.

**Lean status:** full. [`GeneralPositionNordhausGaddum.lean`](../../lean/Conjectures/GeneralPositionNordhausGaddum.lean) proves the sum and product bounds and the mixed inequality (1) for every finite simple graph, using only the standard axioms. Gallai’s lower bound for critical graphs, which the written proof cites, is proved as well, so no published result enters as a hypothesis. See the [formalization scope](FORMALIZATION.md).

## Prove2Me submissions

- [Both independent general-position inequalities](../../integrations/prove2me/missions/general-position-nordhaus-gaddum/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_fa/hex_47/Sol_Prove2MeIndependentGeneralPosition_sum_and_product.lean) · [@N3thunt3r69](https://prove2.me/submissions/9fcd81bf-b798-403f-a553-17d195614150) · 2026-12-18. Uses the written construction and gives a Hall’s theorem argument for the critical graph bound.

**Supporting statements**

- [Mixed bound with ordinary complement chromatic number](../../integrations/prove2me/missions/general-position-nordhaus-gaddum/mixed-color-bound.lean) · [@vincentmele](https://prove2.me/submissions/597b67d2-d796-46a5-b6f8-cdc84ce256ef) · 2026-12-21 · [Lean proof](../../integrations/mission-proofs/live/side/general-position-nordhaus-gaddum/mixed-color-bound.lean)

  For every simple graph on n vertices, including disconnected graphs, the independent general-position chromatic number plus the ordinary chromatic number of its complement is at most n+1, proving the mixed inequality used in Conjecture 9.3. Written proof by Cinna Davis. Original Lean by Claude Opus 5.5, integrated by Cinna Davis. @vincentmele ported eight modules, adjusted the Tutte–Berge proof for Lean 4.33.1 and added the colouring bridges. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/GeneralPositionNordhausGaddum.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
