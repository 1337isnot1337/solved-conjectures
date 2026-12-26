# Erdős–Galvin–Hajnal’s continuum rainbow-star problem

**Lean status:** complete. For each finite odd-girth requirement, a graph on the reals has the required labeled star in every countable coloring. Problem 6 is covered. The stronger connected Cayley constructions are separate. [Prove2Me](https://prove2.me/submissions/42e04af3-77d7-4662-9135-c7ad87b8f976).

For any finite list of odd cycle lengths starting at three, there is a graph on exactly continuum many vertices avoiding all those consecutive odd lengths. Its edges have a fixed palette of continuum many labels. In every countable vertex colouring, some vertex has continuum many neighbours of its own colour along edges of **each** label.

This proves Problem 6 of Erdős, Galvin and Hajnal in ZFC. Their original paper established the triangle-free case, a conditional solution under the continuum hypothesis and an unconditional construction on the successor of the continuum. The new construction reaches the continuum itself by drawing representatives from all incoming fibres of a template vertex. It works for every infinite cardinal of vertex colours. The witnesses may be connected abelian Cayley graphs with translation-invariant edge labels, and the continuum witnesses can avoid the complete bipartite graph with two sides of size $`\aleph_1`$. [Problem 6, p. 462](https://www.renyi.hu/~p_erdos/1975-24.pdf#page=38) · [Proof](PROOF.md) · [Balanced-biclique exclusion](BICLIQUE-TRANSFER.md) · [Cayley witnesses](ABELIAN-CAYLEY.md)

OpenAI Codex and Cinna Davis developed the proof. The written argument received independent mathematical review in the repository. The finite checks replay colour profiles, list-colouring decisions and template invariants. [Independent review](REVIEW.md) · [Prior-resolution audit](AUDIT.md) · [Shared finite checker](../../scripts/check_rainbow_star.py) · [Discovery issue](https://github.com/1337isnot1337/solved-conjectures/issues/1021)

**Shared Lean package.** Lean proves Problem 6, including continuum many same-color neighbors for each label and exclusion of all short odd closed walks. The construction works for every infinite color type with palette and vertex count two raised to its cardinal. The exact chromatic number, biclique and connected Cayley refinements remain written. [Lean source](../../lean/Conjectures/ContinuumStarProblemSix.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#continuumstarproblemsix)

## Prove2Me submissions

- [Countable-color rainbow stars with no short odd cycles](../../integrations/prove2me/missions/continuum-rainbow-stars/goal.lean) · [@vincentmele](https://prove2.me/submissions/42e04af3-77d7-4662-9135-c7ad87b8f976) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/continuum-rainbow-stars.lean)

  For every positive n there is a graph on the reals avoiding odd cycles of lengths 3 through 2n + 1 with a fixed real edge labeling such that every countable vertex coloring gives a vertex with a same-color neighbor for each label. OpenAI Codex and Cinna Davis developed the construction. @vincentmele ported the repository’s ContinuumStar proof and transported the vertices and labels to the reals. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/d4d2f269779610cfb43d7b2c25455af6687fc8cc/lean/Conjectures/ContinuumStarProblemSix.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
