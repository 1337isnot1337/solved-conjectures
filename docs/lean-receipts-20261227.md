# Lean proof notes and verification records

The [status table](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/lean-status.md) records the results with Lean proofs. These notes preserve the proof links and scope from the [27 December report](https://github.com/1337isnot1337/solved-conjectures/blob/a7c3123f4feaaf7847b3f0b0bc627e9d80feaba8/docs/lean-status.md).

## Routing

**Černý’s conjecture for swaps and directed three-cycles**

The [written proof](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/cerny-two-positions) uses a sharp bound for reaching two target states. The [review and finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cerny-two-positions/ROUTING-AUDIT.md) cover the routing argument. The [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cerny-two-positions/FORMALIZATION.md) is complete.

## Votes

**Sample compression and fractional Helly order**

The [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sample-compression-votes/PROOF.md) gives sharp bounds for intersections and for first-representative votes. [Lean covers all but the upper vote bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sample-compression-votes/FORMALIZATION.md), which assumes the ε-net theorem. The [scope audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sample-compression-votes/AUDIT.md) explains why the message-size question remains open.

## Products

**Koiran’s real τ-conjecture for two products**

The [superlinear construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/koiran-real-tau/LOWER.md) has a [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/koiran-real-tau/FORMALIZATION.md). The upper bounds, including the [sharp bound for divisibility chains](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/koiran-real-tau/PROOF.md), are written only. The [exact checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/koiran-real-tau/check.py) cover examples.

## Tutte

**Bencs–Csikvári’s Tutte limit for regular graphs**

Lean proves that the [Tutte growth rate](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/random-cluster-regular) exists, with bridgeless graphs required on the axis $`x=0`$. The explicit formulas have a written proof and [finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/random-cluster-regular/AUDIT.md) only. [Scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/random-cluster-regular/FORMALIZATION.md)

## Cycles

**Féray’s cycle limits for positive non-power words**

Lean proves the [general cycle limits](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/feray-nonpower-words/FORMALIZATION.md), including convergence in the sum norm. The [specific word στσ²τ²](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/feray-conjugate-power-word) has additional mixing and rate theorems. The [joint free-group extension](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/feray-nonpower-words/JOINT-CYCLES.md) has a [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/feray-nonpower-words/JOINT-LEAN.md) for fixed finite families of nonidentity words, including inverses, powers and shared generators.

## Markov

**Markov uniqueness and large prime powers**

The [power bounds](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/markov-uniqueness/power-bounds.md) have a written proof and [internal review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/markov-uniqueness/power-audit.md). The arithmetic checks cover identities and constants. The [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/markov-uniqueness/FORMALIZATION.md) proves both power bounds. Unrestricted uniqueness remains open.

## Reconstruction

**Harary’s edge reconstruction conjecture**

The [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/edge-reconstruction/FORMALIZATION.md) proves the minimum-degree layers and the four-vertex path conditions, including the stripping of isolated vertices. The [spectral conditions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/edge-reconstruction/RESOLVENT.md) have written proofs only.

## Similarity

**Erdős similarity for two summands**

The [written theorem](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-120-similarity) permits arbitrary decay of one summand. The [exact checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-120-similarity/check_sumsets.py) illustrate the argument. It has a [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-120-similarity/FORMALIZATION.md) and no independent review. Erdős 120 remains open.

## Bases

**Erdős–Turán additive basis conjecture**

The [numeral-language and prescribed-subset results](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-turan-additive-basis) have written proofs. The example checks cover grammar substitutions and read-once paths. The [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-turan-additive-basis/FORMALIZATION.md) covers reflected patterns.

## Traces

**Holroyd–Talbot trace limits and signed lifts**

The [near-extremal obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/holroyd-talbot/NEAR-EXTREMAL-TRACE-OBSTRUCTION.md) and the [signed-lift equality theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/holroyd-talbot/SIGNED-LIFT-RIGIDITY.md) for EKR bases are [proved in Lean](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/holroyd-talbot/FORMALIZATION.md). The [recognition theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/holroyd-talbot/TRACE-RECOGNITION.md) is written only. No independent mathematical review.

## Hadamard

The [19 November automorphism report](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/formalization.md#hadamard-automorphism-lane-19-november-2026) uses 37 distinct proof modules. Some modules occur in more than one check. The table gives the original counts for each check.

| Component | Snapshot | Modules replayed | Project theorems audited | Receipt |
| --- | --- | ---: | ---: | --- |
| Arithmetic and integral-basis coefficients | `56cb125e` | 5 | 38 | [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hadamard-automorphism-arithmetic-56cb125e.json) |
| Literal Fourier matrix and determinant quotient | `ee1be6e0` | 6 | 32 | [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hadamard-automorphism-fourier-ee1be6e0.json) |
| Signed normalization and cycle coordinates | `e9a9bb45` | 7 | 100 | [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hadamard-automorphism-permutation-e9a9bb45.json) |
| Quadratic field and constructed-prime class order | `ae7871fc` | 9 | 111 | [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hadamard-automorphism-class-order-ae7871fc.json) |
| Cyclotomic unit descent and norm exclusion | `7098a0e8` | 12 | 128 | [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hadamard-automorphism-cyclotomic-7098a0e8.json) |
| Complete matrix and signed-group assembly | `fb6b6e06` | 28 | 297 | [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hadamard-automorphism-assembly-fb6b6e06.json) |
| Independent relative-ideal-norm proof | `fb6b6e06` | 15 | 164 | [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hadamard-automorphism-class-alternative-fb6b6e06.json) |
| Quadratic-field uniqueness and integer-coordinate iff | `0a1deef7` | 16 | 157 | [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hadamard-automorphism-quadratic-model-0a1deef7.json) |

## Real thresholds

[Lean proves the proper real-threshold case of Conjecture 6](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/SteinkeZakynthinou.lean). For every positive sample size the same measurable learner works for every iid labeled distribution and every fixed sample. Its outputs are finite closed thresholds. Lean bounds original paired-pool CMI by 3.83 nats or 6 bits and expected empirical excess by $`512/\sqrt n`$, including arbitrary ties and label noise. The source statement in bits with the infimum over all thresholds is `SteinkeZakynthinou.properThresholdTheorem_bits`. The written proof supplies separate efficiency and determinism extensions. The original formalization passed pinned kernel replay and a standalone audit of 806 declarations against the standard axiom whitelist. The sharpened source theorem is `SteinkeZakynthinou.properThresholdTheorem_source_sharp`.

## Earlier resolution

Gröchenig’s upper-density result is excluded after a [checked earlier resolution](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/bounty-continuation-2026-11-21/grochenig-prior-resolution/). Its independent proof and verification receipts remain in [immutable Git history](https://github.com/1337isnot1337/solved-conjectures/blob/628270dc5e07d7924de265d2ac1beee4b5634b80/docs/verification/lean-grochenig-20261121/receipt.json). The reused KVZ results remain active.

## Three written proofs

The [Gilboa–Hefetz comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gilboa-hefetz-degree/README.md) has a [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gilboa-hefetz-degree/PROOF.md) and [independent reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gilboa-hefetz-degree/REVIEW.md). A [Python check](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gilboa-hefetz-degree/check.py) covers the first strict example. It has no Lean formalization.

The [rainbow rectangle classification](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cho-rainbow-rectangles/README.md) has a [written review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cho-rainbow-rectangles/AUDIT.md). The Python checks cover a finite range. No part of the proof has been formalized in Lean.

The [congruence for small covers of Latin squares](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/best-marbach-stones-wanless/README.md) has a [written review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/best-marbach-stones-wanless/COVER-REVIEW.md) and direct counts in small orders. Both the square case and the extension to higher dimensions were later [formalized in Lean](../results/best-marbach-stones-wanless/FORMALIZATION.md).

## Marble problem

The [marble problem](https://github.com/1337isnot1337/solved-conjectures/tree/main/docs/xkcd-2529) has a targeted Lean build, declaration audit and kernel replay covering 178 modules and 157 required names. The exact count and the two limiting regimes use the uniform law on completed self-avoiding walks. The [extra quantitative estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/Asides/Xkcd2529Conditional.lean) has two explicit hypotheses.
