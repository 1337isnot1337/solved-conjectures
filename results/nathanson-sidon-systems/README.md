# Nathanson’s linear-form Sidon systems conjecture

**True.** For every fixed linear form with nonzero integer coefficients in $h$ variables, there are $h$ equal-sized sets in $[1,N]$ on whose Cartesian product the form is injective. Their sizes grow at least as a positive constant times $N^{1/h}$. This answers all three questions in [§6 of Nathanson’s paper](https://arxiv.org/html/2104.12711v3#S6) without any prime restrictions.

The proof uses integer place values adjusted to the fixed coefficients. A second construction gives a lower bound from the two largest absolute coefficients, and it yields the exact leading constant when there are two variables. The sets for different coordinates can differ, as in the source statement.

- [Complete proof](PROOF.md)
- [Source, priority search and mathematical review](AUDIT.md)
- [Exact arithmetic checks](verify.py), run with `python3 verify.py`
- [Discovery issue #798](https://github.com/1337isnot1337/solved-conjectures/issues/798)

**Lean status:** full. Lean proves all three original questions, the lower bound from the two largest absolute coefficients, the finite upper bound with the common coefficient divisor, and the exact bilinear limit for every choice of nonzero signed coefficients. [Theorems and receipt](FORMALIZATION.md).

## Prove2Me submissions

- [Uniform lower bound with multiplicity one](../../integrations/prove2me/missions/nathanson-sidon-systems/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_c4/hex_d1/Sol_Prove2MeNathansonSidon_unrestricted_lower_bound.lean) · [@mrfancypants](https://prove2.me/submissions/7278a2b9-89ed-496b-a73c-7d54c6a16ea0) · 2026-12-15

**Supporting statements**

- [The exact bilinear growth constant](../../integrations/prove2me/missions/nathanson-sidon-systems/bilinear-limit.lean) · [@soup](https://prove2.me/submissions/53fe21c9-78e4-4c2b-a2da-f8c2d8076526) · 2026-12-18 · [Lean proof](../../integrations/mission-proofs/live/side/nathanson-sidon-systems/bilinear-limit.lean)

  For every pair of nonzero integer coefficients u and v, the square of the largest common size of two possibly different subsets of [1,N] on whose Cartesian product ux+vy is injective, divided by N, tends to (|u|+|v|)/gcd(|u|,|v|) as N tends to infinity. Melvyn Nathanson posed the questions. OpenAI Codex and Cinna Davis supplied the published mathematical result. @soup formalized the exact two-variable limit in Lean. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/nathanson-sidon-systems/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
