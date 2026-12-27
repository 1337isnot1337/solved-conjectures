# Soukup’s complementary graph product problem

Claude, OpenAI Codex and Cinna Davis · 27 December 2026

**Answer to Problem 1.4.** No, assuming ZFC is consistent. [L. Soukup asks](https://arxiv.org/pdf/2610.08027v1#page=2) whether ZFC proves that there is a graph on $`\omega_1`$ such that it and its complement are both uncountably chromatic while their categorical product is countably chromatic. The question also appears as [Problem 8.1 in an earlier handout](https://danieltsoukup.github.io/academic/norwich_handout.pdf#page=3). In the product, two ordered pairs are adjacent when their first coordinates are adjacent in the graph and their second coordinates are adjacent in the complement.

* The Proper Forcing Axiom implies that there is no such graph.
* If ZFC is consistent, then so is ZFC with no such graph. This needs no large cardinals.
* Soukup constructed such a graph under $`\diamondsuit`$. So its existence is independent of ZFC.

[Proof](INDEPENDENCE.md) · [Review](INDEPENDENCE-REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1067)

**Lean status.** The independence proof is not formalized. Lean covers some of the earlier partial results below. [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#soukupmatching)

## How the proof works

A countable coloring of the product gives countably many partial maps on $`\omega_1`$ that move vertices down, reach every smaller vertex, and preserve adjacency whenever two images differ. Following these maps in both directions sorts the pairs of vertices into classes, and adjacency is constant on each class.

A proper forcing with finite conditions adds an uncountable set $`X`$ of vertices and an unbounded set of cuts. For the class of a pair from $`X`$, there is no cut that is above every value to which a pair in the class collapses and at or below every vertex in the class. The forcing is proper because countably many maps cannot tell apart uncountably many vertices. Given such an $`X`$, a second forcing with the countable chain condition adds an uncountable clique or independent set. A graph that answers the question positively has neither.

## Earlier partial results

These notes were written while the question was open, and they describe it that way. The conditions they prove in ZFC still apply to any such graph in a model that has one.

Cinna Davis’s construction gives such a graph after adjoining a single Cohen real. Its edges are the pairs on which two linear orders agree. Under the bounded proper forcing axiom, adjacency on an uncountable vertex set that is a Boolean function of finitely many order comparisons reduces on an uncountable subset, up to complement, to the comparability graph of an order of dimension at most three. [One-Cohen construction](ONE-COHEN.md) · [Finite-dimensional orders](ORDER-DIMENSION.md) · [Boolean order theorem](BOOLEAN-ORDERS.md) · [Sources and review](BOOLEAN-ORDERS-REVIEW.md) · [Decoder check](verify_boolean_orders.py)

In ZFC, take either factor of a graph as in the question. Every countable edge coloring of any uncountable restriction has a monochromatic countably infinite matching that is induced in the restriction. So uncountably many chain graphs are needed to cover the edges. It also follows that no uncountable restriction is given by a relatively open predicate on countably many well-orders, all of type below $`\omega_1^2`$. At $`\omega_1^2`$ every graph on $`\omega_1`$ has such a representation. The classification below that bound is equivalent to the semi-open coloring axiom. [Matching and directed open relations](DIRECTED-OPEN.md) · [Sharp threshold](SHORT-ORDINALS.md) · [Equivalent axiom](SOCA-CONVERSE.md) · [Star-forest construction](COUNTABLE-DECODERS.md) · [Review and checks](ORDINAL-REVIEW.md)

For any injection from an uncountable subset of an Aronszajn line into the reals, every finite square grid occurs with uncountably many points in each cell. [Grid proof](ARONSZAJN-GRIDS.md) · [Review and checks](GRID-REVIEW.md)

The reduction to partial maps comes from a study of the product color classes. [Component theorem](COMPONENTS.md) · [Exact checker](verify_components.py) · [Sources and reviews](REVIEW.md)

**External Lean proofs.** @ichxorya formalized the [leaf obstruction](https://prove2.me/submissions/e8f956d8-ef96-47ee-af69-390ebe4fafba) and [matching-component equivalence](https://prove2.me/submissions/583184db-cf30-479d-8686-7894fac8fa52) in the [component argument](COMPONENTS.md). [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md)

## Prove2Me submissions

- [Matchable pairs are classified by the unordered pair of original components](../../integrations/prove2me/missions/soukup-complementary-graph-product/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_f7/hex_95/Sol_Prove2MeSoukupMatchingComponents_matching_components.lean) · [@ichxorya](https://prove2.me/submissions/583184db-cf30-479d-8686-7894fac8fa52) · 2026-12-11

This is a component lemma for matchable pairs. It is not a step in the independence proof.

**Supporting statements**

- [The only unmatchable pair with nonisolated endpoints has one common sole neighbor](../../integrations/prove2me/missions/soukup-complementary-graph-product/leaf-obstruction.lean) · [@ichxorya](https://prove2.me/submissions/e8f956d8-ef96-47ee-af69-390ebe4fafba) · 2026-12-11 · [Lean proof](../../integrations/mission-proofs/live/side/soukup-complementary-graph-product/leaf-obstruction.lean)

  For every bipartite relation, two distinct nonisolated left vertices cannot be matched to distinct right vertices exactly when their neighborhoods are the same singleton. Cinna Davis’s component lemma, formalized in Lean by @ichxorya and subsequently ported to the shared Lean package by Cinna Davis. [Lean source](https://github.com/prove2me/formalpedia/blob/eee3e402d49b55c0598ee76165c35d003f093b42/envs/0df444a/Solutions/hex_4d/hex_a1/Sol_Prove2MeSoukupMatchingComponents_leaf_obstruction.lean) · [Archived proof](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/integrations/mission-proofs/leaf_obstruction.lean) · [Shared proof](https://github.com/1337isnot1337/solved-conjectures/blob/d4d2f269779610cfb43d7b2c25455af6687fc8cc/lean/Conjectures/SoukupMatching.lean#L326)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.

## External Lean proof of the mission goal

[Every countable edge coloring contains an induced monochromatic infinite matching](../../integrations/prove2me/missions/soukup-induced-matching-short-orders/goal.lean) · [Lean proof](../../integrations/mission-proofs/induced_matching.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is a ZFC necessary condition for a witness on the first uncountable cardinal: in either factor, every countable edge coloring of every uncountable restriction has a monochromatic infinite matching induced in that restriction. Whether a witness exists is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks). [@garyholm](https://prove2.me/submissions/00532fce-c6bd-43b0-9c9c-6b681656a009) submitted this proof to Prove2Me on 27 December 2026, renaming only the final theorem.

## External Lean proof of a mission statement

[No open comparison decoder below the ordinal square on either induced factor](../../integrations/prove2me/missions/soukup-induced-matching-short-orders/no-short-open-decoder.lean) · [Lean proof](../../integrations/mission-proofs/no_short_open_decoder.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is a second ZFC necessary condition for a witness on the first uncountable cardinal: no uncountable induced subgraph of either factor is represented by a relatively open predicate on countably many well-orders, all of types below the square of the first uncountable ordinal. Whether a witness exists is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
