# Nine lonely runners, unique equality case

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

## Result

The consecutive speeds 1 through 8 are the only primitive set attaining 1/9.

**Bounded speeds.** For $`k\ge8`$ with $`2k+1`$ prime and all speeds at most $`2k`$, [Bonfioli’s October archive, Theorem 3](https://github.com/ElVec1o/lonely-runner-covering/blob/83d7a71467006e4ff6ddf6e4db547ae0bc9a6424/README.md#L61-L64) gives the lower bound $`1/(k+1)`$. [Bettner and Rizzo, 23 December 2026](https://zenodo.org/records/25582774/files/Bettner_Rizzo_2026_Gap_theorem_lonely_runner_v1.1.pdf#page=1) also classify equality in this range and give a sharp lower bound of $`2/(2k+1)`$ outside the two equality sets. Here $k=8$, and the equality argument allows unbounded speeds.

**Related Lean proofs.** [Vico Bonfioli](https://github.com/ElVec1o/lonely-runner-eight-and-nine-runners/blob/2d6ad2ce693e243ce84ac79629228a2319d4964f/README.md#L10-L13) and [Hallllllll](https://github.com/Hallllllll/lonely-runner-nine-lean4/blob/09466bbb2399e34f161f6d94a8fdae42c3366e39/README.md#L11) report formal proofs of the $`1/9`$ lower bound for eight moving speeds. The classification here determines every case of equality.

## Proof and sources

Read [the proof](PROOF.md) for the original problem, assumptions, argument, and cited sources.

## Verification

Run from the repository root:

```bash
python3 results/tight-eight-speeds/verify.py
```

See [the verification guide](../../docs/verification.md) for dependencies and the distinction between computational checks and formal proofs.

## Formalization

Partial formalization. The general pair-sum maximum theorem and the displayed finite examples have checked global loneliness values. Exhaustiveness and the full classification remain open in Lean. See [the status report](../../docs/lean-status.md) for exact scope.
