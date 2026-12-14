# Lean verification of Féray’s conditional factor counts and cycle bounds

Lean verifies the conditional counting argument for the word $`\sigma\tau\sigma^2\tau^2`$ in Section 1 of the written proof. Take independent uniform permutations $`\sigma,\tau\in S_n`$, put $`X=\sigma\tau`$, and condition on $`X`$ belonging to the conjugacy class of a fixed permutation $`c`$. The two factors $`X^2`$ and $`\tau^{-1}X\tau`$ are then independent and uniform on the conjugacy classes of $`c^2`$ and $`c`$, respectively. [Written proof, Section 1](PROOF.md#1-conditional-independence).

## Lean statements

The three theorems below are in the namespace `FerayConjugatePowerWord.Counting`. They use Mathlib permutations and the bijections in the [fiber module](../../lean/Conjectures/FerayConjugatePowerWordFibers.lean).

- [`word_eq_factor_product`](../../lean/Conjectures/FerayConjugatePowerWordCounting.lean#L141) proves the original word is exactly the product of the two factors in the stated order.
- [`wordFiber_nonempty_iff`](../../lean/Conjectures/FerayConjugatePowerWordCounting.lean#L129) proves that a pair $`(a,b)`$ occurs precisely when $`a`$ belongs to the class of $`c^2`$ and $`b`$ belongs to the class of $`c`$.
- [`conditional_joint_count`](../../lean/Conjectures/FerayConjugatePowerWordCounting.lean#L148) proves that for every $`n\ge 0`$ and every such pair, its number of preimages times the two class sizes equals the total number of conditioned input pairs.

The last theorem gives the conditional probability by division. The conditioned sample contains $`(c,1)`$, and each class contains its representative. Hence every supported pair has probability equal to the reciprocal of the product of the two class sizes. Lean expresses this as an identity between natural-number cardinalities.

## Cycle counts and the exceptional event

Let $`C(g)`$ count the cycles of $`g\in S_n`$, including each fixed point. For every $`n\ge0`$, Lean proves the exact finite sum

```math
\sum_{g\in S_n}2^{C(g)}=(n+1)n!.
```

A subset fixed by $`g`$ is a union of its cycles, giving $`2^{C(g)}`$ fixed subsets. Two subsets lie in the same permutation orbit exactly when they have the same size, giving $`n+1`$ orbits. Burnside’s lemma yields the sum above. Dividing by $`n!`$ gives the expectation $`n+1`$ for a uniform permutation. [Fixed subsets](../../lean/Conjectures/FerayWordCycleFixedSubsets.lean) · [Subset orbits](../../lean/Conjectures/FerayWordSubsetOrbits.lean) · [Moment and uniform cycle bound](../../lean/Conjectures/FerayWordCycleTail.lean).

For $`n\ge1`$, let $`(\sigma,\tau)`$ be uniform on the ordered pairs $`S_n\times S_n`$ and put $`X=\sigma\tau`$. The theorem `uniform_word_factor_tail` in `FerayConjugatePowerWord.Cycles` proves

```math
\Pr\!\left\{ C(X^2)>8\log_2 n
\ \text{or}\ C(\tau^{-1}X\tau)>4\log_2 n \right\}
\le \frac{n+1}{n^4}.
```

Squaring splits each cycle into at most two, and conjugation preserves the number of cycles. The displayed event therefore coincides with $`C(X)>4\log_2 n`$. The map $`(\sigma,\tau)\mapsto(X,\tau)`$ is bijective, so every value of $`X`$ has $`n!`$ input pairs among the $`(n!)^2`$ equally likely pairs. The uniform-permutation tail bound thus applies to the original inputs without conditioning on a conjugacy class. [Factor cycle counts](../../lean/Conjectures/FerayWordFactorCycles.lean) · [Uniform inputs and the two-factor bound](../../lean/Conjectures/FerayWordInputTail.lean) · [Written proof, Section 3](PROOF.md#3-averaging-the-cycle-type).

## Independent scope review

An independent review matched the ordered factors and conditioning event to Féray’s Problem 5 and Section 1 of the written proof. Exhaustive checks of all 15,018 ordered permutation pairs in degrees zero through five verified the word identity, the support and conditional counts, the cycle inequalities, and the number of inputs giving each product. Across all 46,234 permutations in degrees zero through eight, a separate calculation checked the exponential moment and the count bound for the exceptional event. It also counted invariant subsets directly through degree six. [Primary problem, pp. 146–147](https://ems.press/content/serial-article-files/53596?nt=1#page=66) · [Written proof audit](AUDIT.md).

The moment is 1 in degree zero. In degree one, the event in the probability bound has probability 1 and the stated bound is 2. The cutoff is strict. At degree 16 the identity attains the cutoff and there are no exceptions. At degree 17 the identity is the sole exception. An independent calculation using unsigned Stirling numbers checked both boundaries.

At this checkpoint, the general powers, character and Witten-zeta estimates, parity-coset mixing and averaging, the two limiting cycle laws and the sharp total-variation asymptotic remained in the written proofs. The [subsequent conditional mixing theorem](MIXING-REDUCTION.md) formalizes the averaging step, computes the class-product character moment and proves the parity-coset energy bound. Two estimates still enter the rate as hypotheses. [Proof](PROOF.md) · [Sharp rate](SHARP-RATE.md) · [Formalization tracking issue #585](https://github.com/1337isnot1337/solved-conjectures/issues/585).

## Local verification

This seven-module receipt belongs to commit `cfd2bed35`. To reproduce it, use that revision of the sources, configuration and verifier. The [current verification instructions](MIXING-REDUCTION.md#verification) cover the expanded development. [Seven-module verification source](https://github.com/1337isnot1337/solved-conjectures/blob/cfd2bed3559d997ea1de5bfcdfe94c0fb0586200/scripts/verify_feray_word_fibers_candidate.py).

The scoped local verifier strictly compiled seven modules, audited 167 owned declarations including 111 theorems and 53 private declarations, and checked 18 required theorem endpoints. The stock kernel replayed the two modules for the conditional counts and the five modules for the cycle bound. The verifier recorded hashes for all 56 compiled output files. The audit found only `propext`, `Classical.choice` and `Quot.sound`.

The local run used Lean 4.35.0 (compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib v4.35.0 at `56a005855ea17e0b0958f73ec801ae140b0a1679`. With the pinned Lean toolchain and Lake on the path, run these commands from the repository root.

```sh
(cd lean && lake exe cache get \
  Mathlib.Algebra.Group.End Mathlib.Data.Fintype.Perm Mathlib.SetTheory.Cardinal.Finite \
  Mathlib.Algebra.Group.Action.End Mathlib.Data.Fintype.Powerset \
  Mathlib.GroupTheory.GroupAction.FixedPoints Mathlib.GroupTheory.Perm.Cycle.Basic \
  Mathlib.Order.Setoid.Basic Mathlib.Algebra.Group.Pointwise.Set.Card \
  Mathlib.GroupTheory.GroupAction.Quotient Mathlib.Logic.Equiv.Fintype \
  Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Probability.Distributions.Uniform)
python3 scripts/verify_feray_word_fibers_candidate.py
```

| Verification input | SHA-256 |
| --- | --- |
| [FerayConjugatePowerWordFibers.lean](https://github.com/1337isnot1337/solved-conjectures/blob/cfd2bed3559d997ea1de5bfcdfe94c0fb0586200/lean/Conjectures/FerayConjugatePowerWordFibers.lean) | `765495e3450e7956fe70768eb4ac7773363d3930447169bb40e92fb177bc5251` |
| [FerayConjugatePowerWordCounting.lean](https://github.com/1337isnot1337/solved-conjectures/blob/cfd2bed3559d997ea1de5bfcdfe94c0fb0586200/lean/Conjectures/FerayConjugatePowerWordCounting.lean) | `01fac3ce94935ab11b400e05a3eab80ac75f07497b6c551f3fb8e9271ef4bcb6` |
| [FerayWordCycleFixedSubsets.lean](https://github.com/1337isnot1337/solved-conjectures/blob/cfd2bed3559d997ea1de5bfcdfe94c0fb0586200/lean/Conjectures/FerayWordCycleFixedSubsets.lean) | `377ed56eff8b9f777338b06e510a93bc73e77d0c79888fa2800328fe923e3f0c` |
| [FerayWordSubsetOrbits.lean](https://github.com/1337isnot1337/solved-conjectures/blob/cfd2bed3559d997ea1de5bfcdfe94c0fb0586200/lean/Conjectures/FerayWordSubsetOrbits.lean) | `bb74ca8eae2affdcc69e93fea2de6ecf26b00dcfd030bc13ae4a2025abadab22` |
| [FerayWordCycleTail.lean](https://github.com/1337isnot1337/solved-conjectures/blob/cfd2bed3559d997ea1de5bfcdfe94c0fb0586200/lean/Conjectures/FerayWordCycleTail.lean) | `f2f1885c9577f065ccdc5273b0f9548d45b17586bb7bd21dc11c0be921a6e9e9` |
| [FerayWordFactorCycles.lean](https://github.com/1337isnot1337/solved-conjectures/blob/cfd2bed3559d997ea1de5bfcdfe94c0fb0586200/lean/Conjectures/FerayWordFactorCycles.lean) | `eefc08177b1bda611aa46e76b53db356e932843508f48365a1bb50ba949a4cde` |
| [FerayWordInputTail.lean](https://github.com/1337isnot1337/solved-conjectures/blob/cfd2bed3559d997ea1de5bfcdfe94c0fb0586200/lean/Conjectures/FerayWordInputTail.lean) | `2fd741ef5bc66f7b202fcccda4f04603b2d99a89c4419084ade3289b4a835d37` |
| [verify_feray_word_fibers_candidate.py](https://github.com/1337isnot1337/solved-conjectures/blob/cfd2bed3559d997ea1de5bfcdfe94c0fb0586200/scripts/verify_feray_word_fibers_candidate.py) | `179059a541d1f3e9768fb81ff2b85f97e48a994f41cd8b3c195b104a3d410fee` |
| [lean-toolchain](https://github.com/1337isnot1337/solved-conjectures/blob/cfd2bed3559d997ea1de5bfcdfe94c0fb0586200/lean/lean-toolchain) | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
| [lakefile.toml](https://github.com/1337isnot1337/solved-conjectures/blob/cfd2bed3559d997ea1de5bfcdfe94c0fb0586200/lean/lakefile.toml) | `609df590851cb55d2d2c52fd2037e463273a1a69d3c766a00d486cf81163a089` |
| [lake-manifest.json](https://github.com/1337isnot1337/solved-conjectures/blob/cfd2bed3559d997ea1de5bfcdfe94c0fb0586200/lean/lake-manifest.json) | `02e7d705d4ea86c9cfdc22f5eceb2b5bbe5a2c14806c1f3b0f6f1c251c6f2953` |

That revision of the verifier writes `declaration-inventory.json` in `.candidate-artifacts/feray-conjugate-power-word-fibers/`. Its SHA-256 was `47631ef32d81fd83630493a9d0142583da7122f84ea5dd07a88355ddbe21d931` in both the research and publication builds.
