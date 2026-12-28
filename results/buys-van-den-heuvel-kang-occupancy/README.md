# Buys–van den Heuvel–Kang’s average-degree occupancy conjecture

Let $`G`$ be a finite nonempty triangle-free graph of average degree $`d`$. Choose an independent set $`I`$ with probability proportional to $`t^{|I|}`$, where $`0\lt t\le1`$. Write $`W`$ for the nonnegative inverse of $`x\mapsto xe^x`$. The expected fraction of vertices in the set satisfies

```math
\frac{\mathbb E_t|I|}{|V(G)|}\ge\frac{W(td)-W(2t)}{d-2}.
```

At $`d=2`$ the right side has the continuous value $`t e^{-W(2t)}/(1+W(2t))`$. This proves Conjecture 12 redux. At $`t=1`$, a uniformly random independent set therefore contains at least $`(1-o(1))\,|V(G)|\log(d)/d`$ vertices in expectation as $`d\to\infty`$, proving Conjecture 12. More generally, the leading lower bound for the expected fraction is $`(1-o(1))\log(td)/d`$ uniformly as $`td\to\infty`$. [Original questions, p. 10](https://arxiv.org/pdf/2503.10002v2#page=10) · [Pointwise proof](POINTWISE.md)

**Chronology.** The [written pointwise bound](https://github.com/1337isnot1337/solved-conjectures/commit/81e0ac39c37118cb61c83636993dedd9b727509d) appeared here on 27 November. [Antoine Nardone and Codex](https://doi.org/10.5281/zenodo.24625424) released [a Lean proof of Conjecture 12 redux](https://github.com/Antoinend/bvdhk-conjecture-12-redux/blob/c63a87814dac507e038bb5c8b9136fc90ff5e83b/BvdHKConjecture12Redux.lean#L286-L294) on 28 November, including the continuous extension at average degree two. This preceded the project’s December formalization.

**Lean status:** full. [`BuysOccupancyLambert.lean`](../../lean/Conjectures/BuysOccupancyLambert.lean) proves the [pointwise theorem](POINTWISE.md), Conjecture 12 redux, and [`BuysOccupancyAsymptotic.lean`](../../lean/Conjectures/BuysOccupancyAsymptotic.lean) deduces Conjecture 12 from it. Only the standard axioms are used. The separate free-energy proof is not formalized. See the [formalization scope](FORMALIZATION.md).

Cinna Davis recorded the asymptotic result and its variance-and-entropy approach in the research issue. WadeDavis and Codex reconstructed that argument using the authors’ partition-function theorem. The separate pointwise proof developed during this review applies the variance bound directly. The review records the authorship and checks of both arguments. The exact finite calculations supplement it. No external refereeing is recorded. [Original research record](https://github.com/1337isnot1337/solved-conjectures/issues/497) · [Proof](PROOF.md) · [Source and priority audit](AUDIT.md) · [Independent review](REVIEW.md) · [Score checks](verify.py) · [Pointwise certificate](verify_pointwise.py)

## Prove2Me submissions

- [Pointwise Lambert W bound including average degree two](../../integrations/prove2me/missions/hard-core-average-degree-occupancy/goal.lean) · [@vincentmele](https://prove2.me/submissions/25a25fde-dd2a-44ea-bba3-c3d73b41dba5) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/hard-core-average-degree-occupancy.lean)

  For every finite nonempty triangle-free graph at any fugacity in (0, 1], the pointwise Lambert W lower bound on hard-core occupancy in Conjecture 12 redux holds, including the limiting case of average degree two. WadeDavis and OpenAI Codex developed the pointwise proof while reconstructing Cinna Davis’s asymptotic argument. @vincentmele ported @FarzanAhmedHossain’s Lean proofs with Claude Opus 5.5 and 5.6. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/4c876e9873ae51a4802c4c5e3f9b326839586d33/lean/Conjectures/BuysOccupancyLambert.lean) · [Asymptotic form](https://github.com/1337isnot1337/solved-conjectures/blob/aa8251e6070c385403d669674be14430d666ef68/lean/Conjectures/BuysOccupancyAsymptotic.lean)

**Supporting statements**

- [Uniform asymptotic occupancy lower bound](../../integrations/prove2me/missions/hard-core-average-degree-occupancy/uniform-asymptotic.lean) · [@vincentmele](https://prove2.me/submissions/2d7aae10-ca1b-4f93-8d89-c310f7a64414) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/side/hard-core-average-degree-occupancy/uniform-asymptotic.lean)

  For every ε > 0 there is M > 0 such that every finite nonempty triangle-free graph of average degree d has hard-core occupancy at least (1−ε)log(td)/d whenever 0 < t ≤ 1 and td ≥ M, including Conjecture 12 at t = 1. Cinna Davis recorded the asymptotic result. WadeDavis and OpenAI Codex reconstructed the proof and developed the pointwise extension with a collaborating reviewer. @vincentmele ported the repository’s Lean proofs by Claude Opus 5.5 and Claude Opus 5.6. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/aa8251e6070c385403d669674be14430d666ef68/lean/Conjectures/BuysOccupancyAsymptotic.lean) · [Lambert bound](https://github.com/1337isnot1337/solved-conjectures/blob/4c876e9873ae51a4802c4c5e3f9b326839586d33/lean/Conjectures/BuysOccupancyLambert.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
