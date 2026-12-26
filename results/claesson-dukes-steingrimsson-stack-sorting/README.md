# Claesson–Dukes–Steingrímsson’s stack-sorting conjecture

**Lean status:** complete. For every n at least eight, Lean gives the exact count of permutations sorted by at most n − 5 passes of West’s stack. This proves Conjecture 2.4. [Prove2Me](https://prove2.me/submissions/f75a03d7-cc62-47cd-9d2f-2747ebf2c2a2).

**Proved by exact computation.** For every $n\ge8$, the number of permutations of length $n$ sorted by at most $n-5$ passes through West’s stack is

```math
\frac{(n-5)!}{60}\bigl(60n^5-600n^4+506n^3+11241n^2-38369n+34236\bigr).
```

This proves [Conjecture 2.4](https://arxiv.org/abs/0812.0143v2) in *Permutations Sortable by n − 4 Passes Through a Stack*. The proof reduces the count at every order to eleven marked values, at most six constrained unmarked entries, and an exact polynomial identity.

- [Complete proof and coefficient table](PROOF.md)
- [Review, prior work and attribution](AUDIT.md)
- [Reproduce the enumeration, arithmetic and base cases](verify.ps1)

## External Lean proof of the mission goal

[Exact formula at every order n≥8](../../integrations/prove2me/missions/claesson-dukes-steingrimsson-stack-sorting/goal.lean) · [Lean proof](../../integrations/mission-proofs/count_at_most_n_minus_five.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the form with at most n − 5 passes. The exact-depth form is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

- [Exact formula at every order n≥8](../../integrations/prove2me/missions/claesson-dukes-steingrimsson-stack-sorting/goal.lean) · [@vincentmele](https://prove2.me/submissions/f75a03d7-cc62-47cd-9d2f-2747ebf2c2a2) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/claesson-dukes-steingrimsson-stack-sorting.lean)

  For every n ≥ 8, the number of permutations sorted in at most n−5 passes through West’s stack equals (n−5)! times the conjectured quintic divided by 60. @aadrianvv prepared the written proof with GPT-6.2 Sol using Jerry Zhang’s filtered-prefix reduction. Jaaaayden formalized the count with Claude Opus 5.6. @vincentmele renamed the final theorem for Prove2Me. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/f32cf5c053d911ff4a424daa104203f857d7f378/integrations/mission-proofs/count_at_most_n_minus_five.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
