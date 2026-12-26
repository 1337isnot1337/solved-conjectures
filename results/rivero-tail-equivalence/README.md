# Rivero's tail-equivalence conjecture

**Proposed disproof, with a two-sided replacement.** For a real Lévy
process $X$ drifting to minus infinity, compare its all-time maximum
and its exponential functional by forming
```math
 R(x)=\frac{\mathbb P\!\left(\int_0^\infty e^{X_s}\,ds>e^x\right)}
                 {\mathbb P\!\left(\sup_{s>0} X_s>x\right)} .
```

[Rivero, equation (3)](https://www.numdam.org/item/AIHPB_2012__48_4_1081_0.pdf#page=2)
asks for convergence to a positive constant. It can fail even for a
process with Brownian noise and unbounded positive jumps with a smooth
density. For one explicit process and $`b_n=2^{n^2}`$,
```math
 \lim_{n\to\infty}R(b_n-1)<13,\qquad
 \lim_{n\to\infty}R(b_n+1)>131.
```

The [counterexample](proof.md) puts small amounts of jump probability
near widely separated heights. Near each height the time spent after
the large jump affects the integral differently from the maximum.
The proof derives the limits at **every** fixed offset from these
heights. The [general comparison](comparison.md) shows that for every
process in the stated setting that can reach positive levels, $R$ stays
between two positive finite constants depending on the process.
It also treats independent exponential killing.

This answers the unrestricted conjecture including a nonarithmetic
reading. The [Arista–Rivero regular-variation theorem](https://arxiv.org/pdf/1510.01809v2#page=10)
continues to apply under its own hypotheses.

[Sources, attribution and self-check](audit.md) · [Exact checks of the constants](check.py) · [Issue 195](https://github.com/1337isnot1337/solved-conjectures/issues/195)

Written proofs, without independent review of this work or external
refereeing. The failure of convergence, with the constants 13 and 131, is
[proved in Lean](FORMALIZATION.md) for a simpler compound Poisson process.
The process with Brownian noise and the general comparison are not formalized.

## Prove2Me submissions

- [Oscillation of Rivero’s exponential-functional tail ratio](../../integrations/prove2me/missions/rivero-tail-equivalence/goal.lean) · [@vincentmele](https://prove2.me/submissions/eeb542b0-e8b0-41a9-a565-03a48444e607) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/rivero-tail-equivalence.lean)

  For a compound Poisson process drifting almost surely to minus infinity, the exponential-functional to maximum tail ratio has limits below 13 along 2^(n²) − 1 and above 131 along 2^(n²) + 1, disproving Rivero’s conjecture. OpenAI Codex and Cinna Davis gave a counterexample with Brownian noise. @FarzanAhmedHossain used Claude Sonnet 5.6 to formalize a counterexample for a simpler process with discrete jumps. @vincentmele ported that proof. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/6520012dac663686f43f0b95268d6f29c12eaef4/lean/Conjectures/RiveroTailOscillation.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
