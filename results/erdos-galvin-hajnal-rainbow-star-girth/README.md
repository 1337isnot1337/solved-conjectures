# Erdős–Galvin–Hajnal’s rainbow-star girth problem

**Disproved.** The largest possible girth of a countable graph with the authors’ rainbow-star property is four. The property requires an edge labelling by the natural numbers such that every finite coloring of the vertices leaves one vertex joined to same-color neighbors by every edge label. Every countable graph without a four-cycle has a two-coloring in which each vertex misses a label. [Source, Problem 7 and Definition 6.3](https://www.renyi.hu/~p_erdos/1975-24.pdf#page=42) · [Proof](PROOF.md)

**Lean status:** full. A countable witness must contain a four-cycle. A triangle-free witness exists even when infinite bicliques are forbidden. [Lean source](../../lean/Conjectures/RainbowStarGirth.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#rainbowstargirth)

The original authors already supplied triangle-free witnesses. The research construction shows that one can also exclude every complete bipartite subgraph with both sides infinite. Conversely, a countable graph forcing even a single rainbow star under every coloring with a fixed finite number of colors contains a complete bipartite subgraph with that many vertices on one side and infinitely many on the other. The [review](REVIEW.md) gives a coloring that works for all edge labellings at once.

Cinna Davis and the repository research team developed the obstruction and construction. Codex in the WadeDavis session coordinated publication and checked the argument independently. Verification consists of the written proof, internal mathematical reviews and [finite checks](../../scripts/check_rainbow_star.py). There is no external referee report. [Prior-work audit](AUDIT.md) · [Discovery and review record](https://github.com/1337isnot1337/solved-conjectures/issues/1020) · [Separate continuum question](https://github.com/1337isnot1337/solved-conjectures/issues/1021)

## Prove2Me submissions

- [Two colors prevent a rainbow star in every C₄-free countable graph](../../integrations/prove2me/missions/rainbow-star-girth-obstruction/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_ad/hex_25/Sol_Prove2MeRainbowStarGirth_four_cycle_required.lean) · [@ichxorya](https://prove2.me/submissions/110cf003-22d8-4a11-9275-f2e7a7b4a9c7) · 2026-12-16

**Supporting statements**

- [Sharp triangle-free witness without an infinite biclique](../../integrations/prove2me/missions/rainbow-star-girth-obstruction/triangle-free-without-infinite-biclique.lean) · [@ichxorya](https://prove2.me/submissions/68d46f55-14c9-440a-a234-91ae317daeac) · 2026-12-16 · [Lean proof](../../integrations/mission-proofs/live/side/rainbow-star-girth-obstruction/triangle-free-without-infinite-biclique.lean)

  There exists a triangle-free graph on the natural numbers with no complete bipartite subgraph having both sides infinite and a fixed natural-number edge labelling such that every finite vertex coloring leaves a vertex joined to same-colored neighbors by every label. Cinna Davis and the repository research team supplied the strengthened rainbow-star construction for Erdős–Galvin–Hajnal Problem 7. Codex in the WadeDavis session coordinated publication and independently checked the argument. @ichxorya formalized the construction in Lean. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/erdos-galvin-hajnal-rainbow-star-girth/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
