# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed [this formalization](https://github.com/1337isnot1337/solved-conjectures/pull/4008) with Claude.

**Status: partial.** [`SidonTransfer.lean`](../../lean/Conjectures/SidonTransfer.lean) checks the [triple-relation transfer theorem](TRANSFER.md), including the discrepancy bound, the passage to mean square gaps, and the corollary for images of large Sidon sets. The [gap distribution construction](GAP-TAIL.md) and the [structured subsets](EXPONENTIAL-PATTERNS.md) are not formalized, and the unrestricted question stays open.

## Model

`IsSidon` is the usual uniqueness of sums, up to order. `sumset A` holds all unordered sums including doubles, and `meanSq A` is the sum of squared consecutive gaps divided by the number of sums. `Host` collects the hypotheses on the labels `a`, the majorant `ν` and its Fourier decay.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `SidonTransfer.discrepancy` | Inequality (1): the proportion of labels in an interval of length `h` is at most `ρ + 4KJ(h+Δ)/n² + 2ηΛ + √β`. |
| `SidonTransfer.le_meanSq` | Inequality (2): the mean square gap is at least `log₂(1/(32U)) / (82 (KJ)²)`. |
| `SidonTransfer.sidon_char_bound` | A Sidon set of nearly maximal size in a finite abelian group has small nontrivial character sums. |
| `SidonTransfer.sidon_image` | The corollary for a subset of a Sidon set mapped to an integer Sidon set with exact preservation of three-term relations. |

## Not formalized

- The asymptotic corollary statements (`n → ∞`, `o(k²)` errors, `Q(A) ≫ log n`). Lean gives the explicit finite inequality from which they follow.
- The approximate and modular-target variants.
- The gap-tail construction and the exponential patterns.

## Existing Lean search

On 1 January 2027 we searched for a formalization of this transfer theorem in the shared `lean` package, the upstream branches and recent pull requests, and the pinned Mathlib. We also searched these repositories by file name, and where a name matched, by content. We found none.

| Source | Revision | What it has on this problem |
| --- | --- | --- |
| [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/374e25f/FormalConjectures/ErdosProblems/153.lean) | `374e25f` | The statement of problem 153, with `sorry`. |
| [axololearn/erdos-research-notes](https://github.com/axololearn/erdos-research-notes/tree/9947842/lean/Erdos) | `9947842` | Lean for other partial results, such as near-minimal diameter and gap constructions. No character or three-term transfer argument. |
| [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/tree/HEAD/proofs) | HEAD on that date | Intermediate lemmas of an attempt at the divergence question. No character or three-term transfer argument. |
| [lean4human](https://github.com/lean4human/L4H-20261214-204409-8ECC-MeanSquareGapsInFiniteSidonSumsets) | `10dc570` | A formal statement of the open question. |
| [Formalpedia](https://github.com/prove2me/formalpedia) | `919d330` | Other Sidon-set results. |
| [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/5434c91/TauCeti/Combinatorics/Additive/Sidon) | `5434c91` | General Sidon-set theory, not this bound. |

Lean Pool, Principia Math, OpenAI's collection, LeanAPAP and LeanCamCombi had no file name matching this problem. The search cannot rule out unindexed or private work.

## Checks

The module builds without warnings, and `scripts/verify_lean_target.py` passes on the theorems in the table: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
