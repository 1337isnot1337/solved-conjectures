# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) used Claude Sonnet 5.5 to formalize the finite integer case in [#4008](https://github.com/1337isnot1337/solved-conjectures/pull/4008). The [written transfer argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-153-sidon-gaps/TRANSFER.md) by OpenAI Codex and Cinna Davis concerns [Problem 2 of Erdős, Sárközy and Sós](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=17).

**Status: partial.** [`SidonTransfer.lean`](../../lean/Conjectures/SidonTransfer.lean) checks the finite [triple-relation transfer bounds](TRANSFER.md) for integer labels, including the case of approximate preservation with exceptions. For exact preservation on a subset of a Sidon set, it gives an explicit lower bound. The [gap distribution construction](GAP-TAIL.md) and the [structured subsets](EXPONENTIAL-PATTERNS.md) are not formalized, and the unrestricted question stays open.

## Model

`IsSidon` is the usual uniqueness of sums, up to order. `sumset A` holds all unordered sums including doubles, and `meanSq A` is the sum of squared consecutive gaps divided by the number of sums. For a nonempty set `X` of `n` points in a finite abelian group of order `M`, `Host` requires injective integer labels with additive energy at most `Jn²`. A nonnegative majorant `ν` has mass at most `Kn`, falls below one on at most `ρn` points of `X` and has nontrivial character sums of magnitude at most `ηn`, with `η ≥ 0`.

For any integer tolerance `Δ ≥ 0`, `B` counts ordered sextuples with equal triple sums in the group whose integer totals differ by more than `Δ`. Repetitions count. Write `β = MB/n⁶` and `Λ = ME/n⁴`, where `E` counts ordered additive quadruples in `X`. The lower bound uses `U = 1/n + ρ + 4KJΔ/n² + 2ηΛ + √β`.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `SidonTransfer.discrepancy` | In (1), the proportion of labels in the closed integer interval `[c,c+h]` of diameter `h ≥ 1` is at most `ρ + 4KJ(h+Δ)/n² + 2ηΛ + √β`. |
| `SidonTransfer.le_meanSq` | For `n ≥ 2`, `K ≥ 1` and a Sidon image, (2) gives a mean square gap of at least `max(0, log₂(1/(32U))) / (82 (KJ)²)`. |
| `SidonTransfer.sidon_char_bound` | For a nonempty Sidon set `C` of size `k`, the squared magnitude of each nontrivial character sum on `C` is at most `M − 1 − k(k − 1) + (k − 1)`. |
| `SidonTransfer.sidon_image` | A finite lower bound for `n ≥ 2` when `X ⊆ C`, `C` is Sidon and an injection onto an integer Sidon set preserves equal triple sums exactly. |

## Not formalized

- The asymptotic deductions for exact or approximate preservation, including divergence and the logarithmic rate under the stronger hypothesis on missing differences.
- The variant that tests the label relations modulo a period.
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
