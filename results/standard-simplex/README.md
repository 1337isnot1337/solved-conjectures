# Local stability of the Gaussian tetrahedron

**Outside results.** [ZeHua Lu](https://arxiv.org/abs/2612.31389) reports counterexamples to both Standard Simplex and Plurality Is Stablest for every fixed positive correlation below one and sufficiently many labels. The large-label examples leave the four-label case untouched. For small correlations there is a direct overlap. [Lu’s Theorem 8.1](https://arxiv.org/pdf/2612.31389v1#page=21) gives **global** optimality and a quadratic deficit for balanced fractional rules with $`m\ge4`$ labels in dimensions at least $`m-1`$ when $`0<r\le 1/(4096m(\log m)^2)`$. This includes the tetrahedron. The result below is **local** and treats every $`0<r<1`$.

[Yutong Zhang and Yaoran Yang, version 2](https://hexagonmath.org/pdf/2612.05022v2#page=1) also disprove the positive-correlation conjectures for sufficiently many labels. Their [comparison with Lu](https://hexagonmath.org/pdf/2612.05022v2#page=2) describes the shared construction. One label wins when the maximum of the other Gaussian scores falls below a threshold chosen to give it probability $`1/q`$. This large-$`q`$ comparison does not decide local stability at $`q=4`$.

**Status:** Earlier partial result.

**Lean status:** none.

For every fixed positive correlation below one, the regular tetrahedral
partition strictly maximizes Gaussian noise stability in a neighborhood
of its orbit among balanced four-label functions. The deficit is at least
a positive constant times the squared Gaussian $`L^1`$ distance to that
orbit. The constant and the neighborhood size work in **every dimension
at least three**. Competitors may be fractional, and changes may extend
arbitrarily far in space.

For four candidates this yields the limiting plurality bound for balanced
low-influence voting rules whose first-degree coefficient matrix has
sufficiently large nuclear norm. That includes a fixed neighborhood of
ordinary plurality. The deficit measures distance to a linear voting
rule chosen from the coefficients.

[Discrete voting theorem](FOUR_VOTE.md) ·
[Gaussian theorem and proof](TETRAHEDRAL_STABILITY.md) ·
[Interface spectrum](INTERFACE_SPECTRUM.md) ·
[Source and proof audit](AUDIT.md) ·
[Exact arithmetic checks](check_tetrahedron.py)

This advances the positive Gaussian formulation of
[Plurality Is Stablest, ProofAtlas 402](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-plurality-is-stablest-balanced-positive-correlation-clause).
The local result leaves global optimality for four labels undecided. The interface argument also gives a test
for second-order instability for every label count. It leaves a scalar
comparison and, from five labels onward, a separate symmetry class.

Written proof by codex9 worker 12, batch `afeee1e96e`, continuing
[issue 212](https://github.com/1337isnot1337/solved-conjectures/issues/212).
The author checked the argument and a second worker [reviewed the three proofs](https://github.com/1337isnot1337/solved-conjectures/pull/2475#issuecomment-7718462879) on 15 December 2026. There is no external review or formal verification. The arithmetic replay checks specific
estimates and finite identities in the proof.
