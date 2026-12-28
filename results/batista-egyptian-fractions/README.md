# Uniqueness of the maximizing triple in Batista’s problem

**Related work.** The Omega Institute’s [10 September pull request](https://github.com/the-omega-institute/trureturing/pull/6765) contains a [Lean proof](https://github.com/the-omega-institute/trureturing/blob/c929024ff5cf3bc0625316f54fae1b0191b0815a/D5/S3/Arith/Congruence/EgyptianFiveFirstMaximum.lean#L629-L641) of Batista’s original congruence. For $`k\not\equiv1\pmod 5`$, no solution has a larger third denominator than the lexicographically first one. The [18 November argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/batista-egyptian-fractions/PROOF.md) adds **uniqueness**. It rules out a second triple tying that maximum. The earlier statement allows a tie.

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

## Result

OEIS A398581: the lexicographically first triple uniquely maximizes the last denominator for admissible `k ≢ 1 (mod 5)`.

## Proof and sources

Read [the proof](PROOF.md) for the original problem, assumptions, argument, and cited sources.

## Verification

Run from the repository root:

```bash
python3 results/batista-egyptian-fractions/verify.py
```

See [the verification guide](../../docs/verification.md) for dependencies and the distinction between computational checks and formal proofs.

## Formalization

The stated result is marked formally verified. See [the status report](../../docs/lean-status.md) for checked scope and remaining dependencies.

## Prove2Me submissions

- [Lexicographic optimum uniquely maximizes the final denominator](../../integrations/prove2me/missions/batista-egyptian-fractions/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_50/hex_69/Sol_Prove2MeBatistaEgyptian_batista_congruence.lean) · [@entmoot](https://prove2.me/submissions/cc408743-af2c-4ffb-b37b-f4d6a3683c05) · 2026-12-12

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
