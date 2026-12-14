# Lean work on Féray’s positive non-power words

**Partial verification on the research branch, 14 December 2026.** The [written proof](PROOF.md) concerns the two cycle limits for every fixed nonempty positive word in two letters that is not a repetition of a shorter word. The [source and scope audit](AUDIT.md) and [verification issue #2394](https://github.com/1337isnot1337/solved-conjectures/issues/2394) track the same result. The [specific conjugate-power word](../feray-conjugate-power-word/FORMALIZATION.md#unconditional-conclusions) has a separate complete Lean proof.

## What Lean proves

1. The [phase lemma](../../lean/Conjectures/NonpowerWordPhaseLimit.lean) controls all nearly invariant colorings simultaneously. The coloring may be chosen after drawing the two permutations. The [switch identity](../../lean/Conjectures/NonpowerWordSwitch.lean) expresses a transposition of the input as a sequence of transpositions on the evaluated word.
2. Choose a letter occurring r times. Make r independent right transpositions, each with two independent uniform endpoints, allowing coincidences. The [expected change in cycle count](../../lean/Conjectures/NonpowerWordColors.lean) tends to zero. For a used letter, the [mean probability that two vertices share a cycle](../../lean/Conjectures/NonpowerWordSquareMass.lean) tends to one half after averaging over stages zero through r minus one. This average does not identify the initial stage on its own.
3. A [probe transposition](../../lean/Conjectures/NonpowerWordProbes.lean) detects whether two vertices share a cycle. For any fixed number of uniform probes the [induced partition laws](../../lean/Conjectures/NonpowerWordPartition.lean) before and after the switches approach each other in total variation. The claim concerns the sample. There is no total-variation estimate for the full permutation in this generality.
4. The expected sum of squared [sampling errors](../../lean/Conjectures/NonpowerWordVariance.lean) over all cycle proportions is at most the reciprocal of the sample size. [Sorting](../../lean/Conjectures/NonpowerWordRanks.lean) cannot increase the maximum error. Uniform approximation on the compact cube yields [stationarity in the limit](../../lean/Conjectures/NonpowerWordRankedCycles.lean) for continuous tests of the original [normalized ranked list](../../lean/Conjectures/FerayWordRankedTransfer.lean).
5. The [marked-cycle limit follows from the ranked limit](../../lean/Conjectures/NonpowerWordMarkedLimit.lean). Simultaneous conjugation makes the marked label uniform in law. A cycle contributes its own mass to the [probability of seeing its length](../../lean/Conjectures/NonpowerWordSizeBias.lean). Continuous bounds on a threshold event can be chosen constant near zero, so only finitely many leading ranks matter. Comparing with the exact uniform-permutation grid proves the implication at all real thresholds.

## Why the limit retains all the mass

The formal argument obtains this step directly in finite degree. Fix a positive cutoff t and count every cycle with weight equal to the larger of t and its normalized size. This equals t times the cycle count plus the [total excess over t](../../lean/Conjectures/NonpowerWordSurplus.lean). The latter depends continuously on finitely many ranked entries. Both terms have vanishing expected change over the full stack.

Merging a cycle of size at most half the cutoff with any other cycle reduces the statistic by at least half the cutoff. A split can increase it only if a child cycle has normalized size below t. In that event one endpoint lies in a [short forward arc](../../lean/Conjectures/NonpowerWordShortArc.lean) from the other. Averaging the [one-step inequality](../../lean/Conjectures/NonpowerWordFloorMass.lean) over the endpoints and keeping the first step’s contribution [bounds the original small-cycle mass](../../lean/Conjectures/NonpowerWordFloorDrift.lean).

For each positive s and a letter used r times with r positive, the upper limit of the probability that the marked cycle has normalized size at most s is at most 16 times r times s. In particular, this [probability tends to zero at any vanishing cutoff](../../lean/Conjectures/NonpowerWordSmallCycles.lean). A [fixed initial segment](../../lean/Conjectures/NonpowerWordTightness.lean) therefore captures arbitrarily close to unit mass in expectation for all sufficiently large degrees. Every [subsequential law has total mass one](../../lean/Conjectures/NonpowerWordUnitMass.lean) almost surely, independently of the identification of that law.

## Remaining argument

[Compactness](../../lean/Conjectures/NonpowerWordCompactness.lean) supplies a weakly convergent subsequence along any sequence of degrees. When the degrees tend to infinity, [the same subsequence](../../lean/Conjectures/NonpowerWordSubsequences.lean) works before and after each letter’s stack of switches. The [exact split lengths](../../lean/Conjectures/NonpowerWordDistances.lean) and [joint cycle statistics](../../lean/Conjectures/NonpowerWordProfileStep.lean) give a [finite transition formula](../../lean/Conjectures/NonpowerWordFiniteKernel.lean) for arbitrary ranked tests, including the unchanged offset zero.

The hypothesis [`IdentifiesRankLaw`](../../lean/Conjectures/NonpowerWordSubsequences.lean) remains open in Lean. The intended argument passes from the finite switches to the limiting split–merge operator, identifies the phase average with the ranked uniform stick law and removes the phase average even for letters with a common multiplicity factor. The conditional endpoint alone does not prove either general limit.

## Reproduction

From the repository root with the pinned Lean environment and Mathlib cache available, run

```sh
python3 scripts/verify_feray_nonpower_candidate.py
```

The [scoped checker](../../scripts/verify_feray_nonpower_candidate.py) compares the project imports with an explicit module list, builds the root, checks each source with warnings treated as errors, audits every owned declaration and replays the local import closure in the pinned kernel. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. This is a research check. The general theorem has no complete Lean proof, independent mathematical review or external refereeing.

The homelab checks covered the [fixed-sample proof](https://github.com/1337isnot1337/solved-conjectures/commit/e13985c3c5bda41bd3f644e4c46259fd37b1d0bd), [ranked stationarity](https://github.com/1337isnot1337/solved-conjectures/commit/edcbb5df3d5cff05d9974e6f652a0276647159de), the [marked implication](https://github.com/1337isnot1337/solved-conjectures/commit/fae9f673ce6bf969a5b2da3c98025adb71d17c19) and the [unit-mass theorem](https://github.com/1337isnot1337/solved-conjectures/commit/39be3e932629add6b6cbe318037818583b4cfa6c). The expanded checker includes 80 project modules and 332 required theorems. Its 83 proof and toolchain inputs have combined SHA-256 `5e82497aa42b4500eb28257b290724596d62575d8de9276b893c04d1ff42082d`, computed from the sorted JSON encoding of the file hashes returned by `source_hashes` in the [candidate verifier](../../scripts/verify_lean_candidate.py). See [#2394](https://github.com/1337isnot1337/solved-conjectures/issues/2394) for the commit and audit details. These checks run on homelab and do not certify a repository-wide GitHub Actions run.
