# Lonely Runner — inserting two speeds into tight families

**Related earlier work (note added 29 November 2026).** Jaan Allikvere, *Fourteen and fifteen lonely runners*, [arXiv:2609.02604](https://arxiv.org/abs/2609.02604), September 2026, proves the Lonely Runner Conjecture for up to fifteen runners. It gives the loneliness bound below whenever the enlarged speed set is that small, but not the prescribed-interval statement.

**The general conjecture remains open.** Start with any of the Goddyn–Wong simultaneous accelerations of the consecutive speeds $1,\ldots,p-1$, with $p\ge3$. Adjoin any two positive integer speeds. There is a time between $1/(p+2)$ and $1/p$ at which all the speeds are at least $1/(p+2)$ from the nearest integer after multiplication by that time. The two added speeds can be arbitrarily large. A three-speed example shows the limit of this prescribed-interval method. [Proof](PROOF.md) · [Goddyn and Wong, Theorems 2.3 and 3.1](https://www.sfu.ca/~goddyn/Papers/063tight_lonely_runner.pdf)

**Related extensions.** [Jaan Olev, 28 December 2026](https://zenodo.org/records/25719776/files/Olev_2026_LRC_General_AP_Plus_Two.pdf#page=1) treats $`n\ge11`$ distinct speeds consisting of a positive arithmetic progression of length $`n-2`$ and two arbitrary extra speeds. This includes the unaccelerated consecutive base for those sizes. The result here allows simultaneous accelerations and specifies an interval for the witnessing time.

[Alejandro Alvarez’s 13 December registration](https://data.palomar-registry.org/entries/PALOMAR-2026-12-13-000014-v1.json) concerns replacements at a fixed size. His [Lean classification](https://github.com/Gusanidas/lonely-runner-classification/blob/05bdb432f9f07084948ce632e833b5ee309d1049/Reduction/Bridge.lean#L177-L183) characterizes tightness by the Goddyn–Wong condition after $`r`$ replacements in $`\{1,\ldots,N-1\}`$ with $`256r\le N`$. The two insertions here increase the size.

Alvarez’s [version 2 candidate](https://github.com/Gusanidas/lonely-runner-classification/blob/b77cb0f06523976f3d42c71545c3163dce3c2b1d/README.md#L3-L15) allows $`29r\le N`$ at fixed size. The [exported Lean theorem](https://github.com/Gusanidas/lonely-runner-classification/blob/b77cb0f06523976f3d42c71545c3163dce3c2b1d/Solution.lean#L8-L13) has this larger range. We read the declaration and did not rebuild it.

[Luca Pezzullo](https://hexagonmath.org/pdf/2612.11205v1#page=1) treats $r$ replacements in the dilated progression $`D\{1,\ldots,N-1\}`$ for $`700r\le N`$. The two-insertion theorem here allows an accelerated initial set, gives a prescribed interval in the undilated case and includes small sizes.

Run `python3 two_additions.py`. The verifier exhausts the finite cases left by the analytic bound using rational endpoints. It also checks the three-speed obstruction. No priority is claimed.

## Lean verification

**Lean status:** full. Lean verifies the complete statement in [the proof note](PROOF.md).
The proof includes every `p ≥ 3`, both arbitrary positive inserted speeds,
the measure and divisibility arguments, all eight small-parameter
certificates and their proved finite bounds, the Goddyn–Wong arithmetic
criterion, and the common-dilation value bound. The dilation statement is a
bound on the supremum over times; it does not impose the original fixed
interval on the dilated tuple.

The three-insertion obstruction is checked for the literal speeds
`[4,6,10]` throughout `[1/6,1/3]`, where their clearance is at most
`1/7`. The ordinary five-speed tuple `[1,2,4,6,10]` has a checked witness
at `3/8`.

The [exact 27-module gate](https://github.com/1337isnot1337/solved-conjectures/actions/runs/44524198858/job/135562276051)
passed fresh strict source checks, an all-owned declaration audit including
private declarations, and stock-kernel replay of every module.
[Scope and endpoints](../../docs/lean-checkpoints-2.md#complete-unrestricted-two-speed-insertion-theorem) ·
[Raw receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/two-insertions-exact-44524198858/receipt.json) ·
[Verification details](../../docs/two-insertion-component-verification.md).

From the repository root, after installing the pinned Lean toolchain and
Mathlib cache, reproduce the exact component gate with:

```sh
python3 scripts/verify_two_insertions_exact.py
```

## Residue stability with a bounded majority

A separate [written theorem](RESIDUE-STABILITY.md) concerns one stationary runner and $`N-1`$ positive integer speeds. After a common dilation, the model consists of initial segments in residue classes modulo $`m=o(N)`$ with least prime divisor tending to infinity. A fixed majority has height at most $`CN`$ before dilation. The theorem allows a separated set of much faster runners and $`o(N)`$ edits.

If the measure of times when all runners clear $`1/N`$ strictly tends to zero, the speed set differs from the dilated initial interval by $`o(N)`$ elements. A finite consequence uses Ren's local spectrum theorem. The [audit](RESIDUE-AUDIT.md) gives the precise dependence and checks. Both notes are unformalized and outside the two-insertion verification above.

## Prove2Me submissions

- [Common good time for every pair of positive integer speeds](../../integrations/prove2me/missions/lonely-runner-two-insertions/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_bc/hex_d5/Sol_Prove2MeTwoLonelyRunnerInsertions_two_insertions.lean) · [@sakusakushiitake](https://prove2.me/submissions/5c6ed1a7-bb91-4c56-bf8f-460fc283ed85) · 2026-12-10. Reuses Lean code from this repository. @sakusakushiitake ported the repository’s Loneliness Lean modules and proved equivalence with the mission’s floor-based phase distance. [Source](https://github.com/1337isnot1337/solved-conjectures/tree/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures)

**Supporting statements**

- [The same separation after two additions to an accelerated base](../../integrations/prove2me/missions/lonely-runner-two-insertions/simultaneous-acceleration.lean) · [@vincentmele](https://prove2.me/submissions/47d81684-63a8-47ce-b062-bb4358ddc3e2) · 2026-12-20 · [Lean proof](../../integrations/mission-proofs/live/side/lonely-runner-two-insertions/simultaneous-acceleration.lean)

  For every integer p ≥ 3, every Goddyn–Wong simultaneous acceleration of speeds 1 through p−1 satisfying their gcd criterion, and any two positive integer speeds, some time in [1/(p+2), 1/p] gives every speed distance at least 1/(p+2) from the nearest integer. L. Goddyn and E. Wong supplied the tight base family and gcd criterion. OpenAI Codex and Cinna Davis supplied the insertion result and repository Lean development. @vincentmele ported 26 modules and added the phase-distance equivalence and final theorem. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/LonelinessTwoInsertionsAccelerations.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
