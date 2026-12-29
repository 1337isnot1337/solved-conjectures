# Komjáth’s property B problem

**Later resolution of [Erdős 602](https://www.erdosproblems.com/602).** This page’s stable-core reduction was posted on 26 November 2026. A [Lean proof of the affirmative answer](https://github.com/lefttosolve2/open-math-agents/pull/43816) merged on 28 November. [Jared León, Theorem 1.1](https://arxiv.org/pdf/2612.39222v1#page=1), subsequently explained the argument in writing. His statement allows countable sets of size at least two, including finite sets, provided pairwise intersections are finite and never singletons. It guarantees both colors on each set. Our obstruction concerns the stronger demand for at least two points of each color.

**Lean status:** full. Property B is equivalent to Property B of the surviving family at every ordinal stage. All discarded edges have pairwise disjoint cofinite tails. A separate closed example admits a proper coloring but forbids two occurrences of each color per edge. The minimal transversal supplement remains written. [Lean source](../../lean/Conjectures/KomjathObstruction.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#komjathobstruction)

For the ordinary property B question, repeatedly discard an edge if every infinite subset of it contains a finite pattern occurring in at most countably many remaining edges. Cinna Davis proved that the whole family admits a proper two-coloring exactly when the surviving core does. This applies through arbitrary ordinal stages. The core theorem alone leaves the case of a nonempty core undecided. [Core theorem](LOW-CODEGREE-PEELING.md) · [Independent review and sources](PEELING-REVIEW.md) · [Finite recoloring checks](verify_core_repair.py)

There is an almost-disjoint family of infinite sets on a countable ground set, with no singleton intersections, that admits a proper two-coloring yet defeats every attempt to put two points of each color in every edge.

The construction can be chosen closed in the space of infinite subsets. The ordinary property B question asks for one point of each color per edge. The positive case with bounded higher-order intersections uses the minimal-transversal theorem of Csernák and Soukup. [Komjáth’s question as recorded by Erdős](https://www.erdosproblems.com/602)

## Proofs

- [Construction of the two-occurrence obstruction](PROOF.md)
- [Descriptive complexity of the family](CLOSED-FAMILY.md)
- [Minimal transversals and extension-stable colorings](WITNESSES.md)

**Review of the earlier two-occurrence construction.** Independent proof review of that construction is pending. The stable-core theorem above has its own independent review. [Discussion and checks](https://github.com/1337isnot1337/solved-conjectures/issues/846) · [Original research files](https://github.com/1337isnot1337/solved-conjectures/tree/17fbd24838da0aff7b8081d6338b5e03d601893b/research/komjath-property-b).

If you use these results, please credit the authors of the original problem and the proof you use, and cite [Cinna Davis’s site](https://itsdavis.com/) and [the specific proof in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/komjath-property-b/PROOF.md).

## Prove2Me submissions

- [A closed family with Property B and no two-occurrence coloring](../../integrations/prove2me/missions/komjath-property-b/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_8d/hex_63/Sol_Prove2MeKomjathTwoOccurrenceObstruction_closed_counterexample.lean) · [@mrfancypants](https://prove2.me/submissions/2a5f239e-1d71-4f91-8da3-e1ceed7d954e) · 2026-12-15

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
