# Two-difference Motzkin density

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

## Result

The exact character formula for any pair in any compact abelian group, including noncyclic finite subgroups. The cyclic maximum-independent-set problem has a prior 2026 solution.

**Related work.** [Pullagurla, 11 December](https://zenodo.org/records/25078174/files/motzkin-three-differences-compact-abelian.pdf#page=1), credits this result for two differences. His extension to three assumes that the generated subgroup is infinite. The two-difference formula here also applies when that subgroup is finite.

## Proof and sources

Read [the proof](PROOF.md) for the original problem, assumptions, argument, and cited sources.

## Verification

Run from the repository root:

```bash
python3 results/two-difference-motzkin/verify.py
```

See [the verification guide](../../docs/verification.md) for dependencies and the distinction between computational checks and formal proofs.

## Formalization

`Motzkin.compact_two_difference_theorem` proves the general compact-group
character formula. Its definitions use actual Borel avoiding sets and actual
continuous circle characters. The group is any compact Hausdorff abelian
group with Borel measurable space and a given invariant probability measure.
The statement includes zero differences and imposes no generation, rank,
closed-subgroup, or second-countability condition.

The complete 34-module closure passed strict source checking, a 664-theorem
standard-axiom audit, and independent kernel replay in
[the hosted job](https://github.com/1337isnot1337/solved-conjectures/actions/runs/44460317093/job/135345252509).
The [exact receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/motzkin-compact-hosted-receipt.json) records the
unchanged sources, gate inputs, and completed checks.

The finite theorem also supplies both an attaining independent set and an
attaining circle character. The formulas for explicitly stated relation bases
and Borel attainment under two independent finite relations are now checked;
their 39-module closure passed a 729-theorem audit and independent replay.
See [the relation receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/motzkin-relations-hosted-receipt.json).
The cyclic formulas for all positive moduli, gcd scaling, generated-case
Hermite basis, odd-cycle sharpness criterion, and stated example are now
checked. Rational-circle density and abstract Borel attainment are included.
The 48-module closure passed strict sources, an 812-theorem axiom audit, and
independent replay; see the [cyclic receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/motzkin-cyclic-hosted-receipt.json).

The literal fixed character-window witness is now checked. Its unshifted
half-open preimage has exactly the minimum of the two character distances as
its measure and avoids both differences, including finite-image and zero-score
cases. The exact five-module closure passed strict sources, a 53-theorem axiom
audit, and independent kernel replay; see the
[character-window receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/motzkin-character-window-fea6cba2.json).

The exact floor-sum evaluator, attaining character, Hermite independence
number, cyclic gcd conversion, and explicit arithmetic complexity bounds
are checked and registered. For positive normalized Hermite inputs, the
formal algorithm uses at most `256*((m*k).log2+1)^2` metered arithmetic
operations, and its recorded integers have at most `6*((m*k).log2+1)` bits.
The 65-module closure passed strict sources, a 1,212-theorem audit, and
independent replay; see the [evaluator receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/motzkin-evaluator-df244bd9.json).

Literal half-open rational interval unions now provide explicit maximizing
sets with proved measure and avoidance. Their 46-module closure passed strict
sources, a 795-theorem audit, and independent replay; see the
[rational-interval receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/motzkin-rational-intervals-ad125705.json).

The exhaustive relation-basis theorem and the resulting compact-density
trichotomy are now checked and registered. Every integer relation subgroup
has either no nonzero relation, one nonzero generator, or a constructed
normalized Hermite basis. No basis-existence premise remains. The final
41-module closure passed strict sources, a 743-theorem standard-axiom audit,
and independent replay; see the
[relation-basis receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/motzkin-relations-244cbd23.json).

This completes the stated result, including the evaluator and explicit
witnesses. [Exact formalized scope](../../docs/lean-checkpoints-1.md#complete-two-difference-motzkin-theorem).

## Supporting files

- [`exact.py`](exact.py)

## Prove2Me submissions

- [Measure supremum equals the character supremum](../../integrations/prove2me/missions/two-difference-motzkin/goal.lean) · [Lean port](../../integrations/mission-proofs/live/two-difference-motzkin.lean) · [@vincentmele](https://prove2.me/submissions/77cec2f0-4b7a-4a08-94b5-d48ec092cc7c) · 2026-12-20. Uses modules by Formal Frontier Agents from restricted-product-duality, group-theory and complex-analysis. OpenAI Codex and Cinna Davis supplied the result and repository formalization, incorporating Formal Frontier Agents’ restricted-product-duality, group-theory and complex-analysis modules. @vincentmele ported the combined Lean proof. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/MotzkinCompact.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
