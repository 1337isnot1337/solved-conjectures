# Erdős–Galvin–Hajnal’s half-overlap hypergraph problem

**Lean status:** complete. The mission gives the even uniformities of Problem 11. The shared proof covers every requested width, including odd widths. The separate consistency and nonexistence assertions in the threshold table remain outside this check. [Prove2Me](https://prove2.me/submissions/b4149ef3-2629-40f8-a06e-a514e3cd71c5).

**Affirmative in ZFC for every uniformity in the original problem.** Cinna Davis proved the result by applying a strong coloring of ordinal pairs. The written proof received independent internal review.

**Shared Lean package.** Lean resolves Problem 11 for every width at least two. The entire existence range, including odd uniformities, holds at every successor of an infinite regular cardinal. The separate consistency and nonexistence results in the threshold table remain outside this check. [Lean source](../../lean/Conjectures/EGHHalfOverlap.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#eghhalfoverlap)

[Original Problem 11](https://www.renyi.hu/~p_erdos/1975-24.pdf) · [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1040)

For every $`n\ge2`$ there is a $`2n`$-uniform hypergraph on
exactly $`\aleph_2`$ vertices with chromatic number
$`\aleph_1`$, such that two distinct edges intersect in at
most $`n`$ points. The original question starts at width three. Erdős, Galvin and Hajnal had already established the width-two case. The result uses no assumption on the
continuum or on the generalized continuum hypothesis.

The proof uses Shelah's ZFC strong pair coloring to choose
a single rectangle per row pair. This preserves the overlap
bound yet catches a monochromatic rectangle in any countable
coloring of the vertices. Combined with the original authors'
theorems outside the construction range, it classifies all
finite uniformities and overlap bounds at host size $`\aleph_2`$.

- [Proof](PROOF.md)
- [Full parameter threshold and regular-successor extension](THRESHOLD.md)
- [Primary sources and prior results](PRIOR-ART.md)
- [Independent review](REVIEW.md)
- [Exact finite checks](verify_rectangles.py)

## Prove2Me submissions

- [Uniform hypergraph with bounded edge overlap and exact chromatic number](../../integrations/prove2me/missions/half-overlap-hypergraphs/goal.lean) · [@vincentmele](https://prove2.me/submissions/b4149ef3-2629-40f8-a06e-a514e3cd71c5) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/half-overlap-hypergraphs.lean)

  For every n ≥ 2, Erdős–Galvin–Hajnal Problem 11 has a 2n-uniform example with ℵ₂ vertices, ℵ₂ edges, pairwise intersections of size at most n and chromatic number ℵ₁. @vincentmele ported the Lean formalization by OpenAI Codex and Cinna Davis of Davis’s rectangle construction, using Shelah’s strong coloring via Rinot and Todorčević. Erdős, Galvin and Hajnal had already proved the case n = 2. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/d4d2f269779610cfb43d7b2c25455af6687fc8cc/lean/Conjectures/EGHHalfOverlap.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
