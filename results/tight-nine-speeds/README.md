# Ten lonely runners, unique equality case

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

The consecutive speeds 1 through 9 are the only primitive set attaining a loneliness of 1/10. The [proof](PROOF.md) gives the geometric argument, prior results, and finite checks.

[Weston Bettner’s 22 December version](https://zenodo.org/records/25514733/files/Bettner_2026_Two_blocks_never_tight_v3.pdf#page=1) rules out equality for any $`k\ge3`$ speeds forming two blocks of consecutive integers with a gap between them. This covers one family for every such $k$. The classification here allows arbitrary primitive sets of nine speeds.

Run the [exhaustive verifier](verify.py) from the repository root.

```sh
python3 results/tight-nine-speeds/verify.py
```

Lean verifies that the consecutive direction has global value `1/10`, and proves the norm cutoff and prime selection under explicit smaller-dimensional runner bounds. The [exact conditional reduction](../../docs/loneliness-large-norm-lean.md) records the hypotheses and checked evidence. Those runner bounds, the exhaustive modular classification and the uniqueness proof remain open.
