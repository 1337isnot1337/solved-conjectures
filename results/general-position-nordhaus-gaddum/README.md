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

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
