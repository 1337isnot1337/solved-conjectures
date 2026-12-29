# Sagan–Wilson’s plactic coefficient-mode conjecture

**Disproved.** Disproves the proposed middle mode and determines the asymptotic position of every mode in both natural coefficient rows.

**Lean status:** full. Lean disproves Conjecture 7.3(d) from the insertion tableaux of actual centralizing words. For length ten the fifth and sixth binomial coefficients are 75,095 and 88,704. Lean also proves that every mode of both rows divided by the length tends to 1/(2 log 2), with no assumed theorem, so the conjecture fails for all sufficiently large lengths. [Lean scope](FORMALIZATION.md).

- [Complete proof](PROOF.md)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #479](https://github.com/1337isnot1337/solved-conjectures/issues/479)
- [Exact finite certificate](check.py)

**Later work.** [Jingzhi Chen, Theorem 1.1](https://zenodo.org/records/25438513/files/43-Plactic.pdf#page=1) credits the counterexample and the limiting mode here. Chen compares each of the two counts with the number of unrestricted packed words on the same alphabet. The logarithm of either ratio is $`-(1+o(1))\sqrt n\log n`$, uniformly for $`k/n`$ in compact subintervals of $`(0,1)`$.

## Prove2Me submissions

- [All maximizing indices have the same asymptotic proportion](../../integrations/prove2me/missions/sagan-wilson-plactic-mode/goal.lean) · [@vincentmele](https://prove2.me/submissions/a336ba2f-6610-4fd3-aedc-6acf4f4d38a6) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/sagan-wilson-plactic-mode.lean)

  For words of length n commuting with the letter 1 in the plactic monoid, every mode of the binomial coefficient row and every mode of the packed-word counts, divided by n, tends to 1/(2 log 2). OpenAI Codex and Cinna Davis disproved Sagan and Wilson’s Conjecture 7.3(d). @FarzanAhmedHossain formalized stability and the mode limit with Claude Opus 5.6. @vincentmele combined both proofs and showed that the mission definitions agree on commuting with 1. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/b10147f4bdfeb159f495aa8227182f0b565807c2/lean/Conjectures/SaganWilsonPlacticModeLimit.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
