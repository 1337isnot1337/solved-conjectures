# Ten lonely runners, unique equality case

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

The consecutive speeds 1 through 9 are the only primitive set attaining a loneliness of 1/10. The [proof](PROOF.md) gives the geometric argument, prior results, and finite checks.

**Bounded speeds.** For $`k\ge8`$ with $`2k+1`$ prime and all speeds at most $`2k`$, [Bonfioli’s October archive, Theorem 3](https://github.com/ElVec1o/lonely-runner-covering/blob/83d7a71467006e4ff6ddf6e4db547ae0bc9a6424/README.md#L61-L64) gives the lower bound $`1/(k+1)`$. [Bettner and Rizzo, 23 December 2026](https://zenodo.org/records/25582774/files/Bettner_Rizzo_2026_Gap_theorem_lonely_runner_v1.1.pdf#page=1) also classify equality in this range and give a sharp lower bound of $`2/(2k+1)`$ outside the two equality sets. Here $k=9$, and the equality argument allows unbounded speeds.

[Weston Bettner’s 22 December version](https://zenodo.org/records/25514733/files/Bettner_2026_Two_blocks_never_tight_v3.pdf#page=1) rules out equality for any $`k\ge3`$ speeds forming two blocks of consecutive integers with a gap between them. This covers one family for every such $k$. The classification here allows arbitrary primitive sets of nine speeds.

Run the [exhaustive verifier](verify.py) from the repository root.

```sh
python3 results/tight-nine-speeds/verify.py
```

Lean verifies that the consecutive direction has global value `1/10`, and proves the norm cutoff and prime selection under explicit smaller-dimensional runner bounds. The [exact conditional reduction](../../docs/loneliness-large-norm-lean.md) records the hypotheses and checked evidence. Those runner bounds, the exhaustive modular classification and the uniqueness proof remain open.
