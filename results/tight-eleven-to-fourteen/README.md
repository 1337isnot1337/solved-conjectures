# Equality cases for eleven through fourteen lonely runners

For eleven, twelve and thirteen runners the consecutive speeds are the unique primitive equality case. For fourteen runners there is one additional set, $`\{1,\ldots,11,13,24\}`$. These classifications use the binary sieve results of Sungkawichai–Trakulthongchai and Allikvere.

**Independent check of a cited computation.** [David M. Thornton’s September audit](https://zenodo.org/records/22974881) reports coverage of all 111 prime cases in Allikvere’s fourteen-runner bound, with a separate check for the missing orbit file at 199. In the same archive, the 25 September mathematics review corrects the previous day’s report on raw file hashes at 199. Using CRLF line endings reproduced all 147 digests. Our [thirteen-speed argument](PROOF.md) uses binary survivors at 62 primes and an additional argument to recover the integer directions. The audit concerns Allikvere’s computation. It does not verify this later classification.

[Xavier Callens, October 2026](https://zenodo.org/records/23726067/files/p5_lonely_runner_ind.pdf#page=1) independently checked the 61-prime calculation of Sungkawichai and Trakulthongchai for eleven runners. That check concerns the input lower bound. The table here classifies the tuples attaining equality.

**One replacement.** [Vico Bonfioli, Theorem 1.1](https://github.com/ElVec1o/lonely-runner-one-entry-values/blob/78f223b4853ae31856ecb1f497fd952275dc2aae/README.md#L8-L9) gives the exact value when a single entry $`r>N/2`$ in $`\{1,\ldots,N\}`$ is replaced by $`mr`$ for $`m\ge2`$. At $`N=13`$, replacing 12 by 24 gives the extra equality case above. Replacing 12 by 36 gives $`3/41`$, outside the shape predicted by the original spectrum conjecture.

[Proof](PROOF.md) · [Verifier](verify.py) · [Catalogue](../../CONTENTS.md)

To replay the new calculations with Python 3.10 or later and a C++20 compiler, run the following from the repository root.

```sh
python3 results/tight-eleven-to-fourteen/verify.py
```

To verify the 44 original first-lift counts as well, download the authors’ immutable log and pass it to the verifier. It checks the file’s SHA-256 before extracting the counts.

```sh
curl -fsSL https://raw.githubusercontent.com/vzsky/13-lonely-runners/29311663c21835d67529b29a4acf6631fcad5c63/result_12 -o /tmp/lonely-runner-first-lifts.log
python3 results/tight-eleven-to-fourteen/verify.py --legacy-log /tmp/lonely-runner-first-lifts.log
```

## Lean scope

The displayed equality directions have their exact global values checked in Lean. The norm cutoffs and prime-selection steps are also checked under explicit smaller-dimensional runner bounds. The [exact conditional reduction](../../docs/loneliness-large-norm-lean.md) records the hypotheses and evidence. Those runner bounds, the exhaustive modular classifications and the uniqueness proofs are outside this Lean verification.
