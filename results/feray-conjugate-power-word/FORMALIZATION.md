# Lean verification of Féray’s conditional factor counts

Lean verifies the conditional counting argument for the word $`\sigma\tau\sigma^2\tau^2`$ in Section 1 of the written proof. Take independent uniform permutations $`\sigma,\tau\in S_n`$, put $`X=\sigma\tau`$, and condition on $`X`$ belonging to the conjugacy class of a fixed permutation $`c`$. The two factors $`X^2`$ and $`\tau^{-1}X\tau`$ are then independent and uniform on the conjugacy classes of $`c^2`$ and $`c`$, respectively. [Written proof, Section 1](PROOF.md#1-conditional-independence).

## Lean statements

The three theorems below are in the namespace `FerayConjugatePowerWord.Counting`. They use Mathlib permutations and the bijections in the [fiber module](../../lean/Conjectures/FerayConjugatePowerWordFibers.lean).

- [`word_eq_factor_product`](../../lean/Conjectures/FerayConjugatePowerWordCounting.lean#L141) proves the original word is exactly the product of the two factors in the stated order.
- [`wordFiber_nonempty_iff`](../../lean/Conjectures/FerayConjugatePowerWordCounting.lean#L129) proves that a pair $`(a,b)`$ occurs precisely when $`a`$ belongs to the class of $`c^2`$ and $`b`$ belongs to the class of $`c`$.
- [`conditional_joint_count`](../../lean/Conjectures/FerayConjugatePowerWordCounting.lean#L148) proves that for every $`n\ge 0`$ and every such pair, its number of preimages times the two class sizes equals the total number of conditioned input pairs.

The last theorem gives the conditional probability by division. The conditioned sample contains $`(c,1)`$, and each class contains its representative. Hence every supported pair has probability equal to the reciprocal of the product of the two class sizes. Lean expresses this as an identity between natural-number cardinalities.

## Independent scope review

An independent review matched the ordered factors and the conditioning event to the change of variables in the published proof and to the word in Féray’s Problem 5. An exhaustive cross-check over all 15,018 ordered permutation pairs in degrees zero through five reproduced the word identity, the support and every conditional count. The Lean counting theorem applies in every degree. [Primary problem, pp. 146–147](https://ems.press/content/serial-article-files/53596?nt=1#page=66) · [Written proof audit](AUDIT.md).

The general nonzero powers in Section 1, character estimates for mixing on parity cosets, and averaging over cycle types remain in the written proof. The limits for the cycle through 1 and the ranked cycle lengths, convergence in total variation and its sharp leading term also remain written results. [Proof](PROOF.md) · [Sharp rate](SHARP-RATE.md) · [Formalization tracking issue #585](https://github.com/1337isnot1337/solved-conjectures/issues/585).

## Local verification

The scoped local verifier compiled both Féray modules, audited 144 owned declarations including 91 theorems and 48 private declarations, checked seven public endpoints and replayed both modules with the stock kernel. The audit found only the standard axioms permitted by the repository.

The local run used Lean 4.35.0 (compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib v4.35.0 at `56a005855ea17e0b0958f73ec801ae140b0a1679`. With the pinned Lean toolchain and Lake on the path, run these commands from the repository root.

```sh
(cd lean && lake exe cache get Mathlib.Data.Fintype.Perm Mathlib.Algebra.Group.End Mathlib.SetTheory.Cardinal.Finite)
python3 scripts/verify_feray_word_fibers_candidate.py
```

| Verification input | SHA-256 |
| --- | --- |
| [FerayConjugatePowerWordFibers.lean](../../lean/Conjectures/FerayConjugatePowerWordFibers.lean) | `765495e3450e7956fe70768eb4ac7773363d3930447169bb40e92fb177bc5251` |
| [FerayConjugatePowerWordCounting.lean](../../lean/Conjectures/FerayConjugatePowerWordCounting.lean) | `01fac3ce94935ab11b400e05a3eab80ac75f07497b6c551f3fb8e9271ef4bcb6` |
| [verify_feray_word_fibers_candidate.py](../../scripts/verify_feray_word_fibers_candidate.py) | `602be4d7f97f17283435a15cb4661b514086c65f3ddee839c1e43a7853dbcb1a` |
| [lean-toolchain](../../lean/lean-toolchain) | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
| [lakefile.toml](../../lean/lakefile.toml) | `609df590851cb55d2d2c52fd2037e463273a1a69d3c766a00d486cf81163a089` |
| [lake-manifest.json](../../lean/lake-manifest.json) | `02e7d705d4ea86c9cfdc22f5eceb2b5bbe5a2c14806c1f3b0f6f1c251c6f2953` |

The verifier writes `declaration-inventory.json` in `.candidate-artifacts/feray-conjugate-power-word-fibers/`. Its SHA-256 was `60d57ab0718c984537f9a78836bfd11c665baa5a0b9fa8da253fde2ab3588ccc` in both the research and publication builds.
