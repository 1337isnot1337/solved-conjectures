# From adapted rows to the Rota flag transfer

The [prescribed-block transfer](../rota-flag-prescribed-block-tilings.md#transfer-to-flag-adapted-bases) starts from bases adapted to a common flag. [Farzan Ahmed Hossain’s formalization](https://github.com/1337isnot1337/solved-conjectures/pull/2695) takes rows already enumerated by quotient layer. [RotaAdapted.lean](RotaAdapted.lean) fills the [documented input gap](https://github.com/1337isnot1337/solved-conjectures/blob/3936c8bb676af3bcd0d8f643068239ce7bf85915/results/rota-flag-block-tilings/FORMALIZATION.md#not-covered) and returns permutations of the original row indices.

## Statement

Let $`F_0\subseteq\cdots\subseteq F_r`$ be a flag in a matroid $`M`$, with the empty set a basis of $`F_0`$ and $`F_r`$ the whole ground set. The successive quotients

```math
Q_j=(M\mid F_{j+1})/F_j
```

have finite positive ranks $`d_j`$ summing to $`n`$. There are $`n`$ rows of length $`n`$. For every row with range $`B`$ and every $`i`$, assume $`B\cap F_i`$ is a basis of $`F_i`$.

Retain the hypotheses of `flag_transfer`. Order the layers of rank at least two without repetition. Each such $`d_j`$ divides $`n`$, satisfies $`2d_j\sum_{h\text{ earlier}}d_h\le n`$, and has `SquareRota` for $`Q_j`$. This last hypothesis asks that any $`d_j`$ indexed bases of the quotient can be permuted within rows to give bases in every column.

Then `adapted_flag_transfer` gives a permutation of the original slots in each row so that every column is injective and its range is a base of $`M`$. The ambient ground set may be infinite. The nonunit square cases are explicit hypotheses, so [the general conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/298) remains open.

## Proof

1. **Contract one layer.** For consecutive flag sets $`X\subseteq Y`$, restrict to $`Y`$. The sets $`B\cap X`$ and $`B\cap Y`$ remain bases of $`X`$ and $`Y`$ respectively. The union of $`(B\cap Y)\setminus X`$ with $`B\cap X`$ lies in the independent set $`B\cap Y`$. Mathlib’s `Matroid.IsBasis.contract_isBasis` now gives a base of $`(M\mid Y)/X`$ on $`(B\cap Y)\setminus X`$.
2. **Enumerate the layer.** The base has cardinality $`d_j`$ by `Matroid.IsBase.encard_eq_eRank`. Choose an enumeration by `Fin (d j)`. Its range is exactly the required slice of the original row.
3. **Recover the original slots.** Apply `flag_transfer` to these enumerations. For each selected element choose an original slot in its row. By `layered_row_isBase` distinct layer positions in a row give distinct elements. Thus two columns selecting the same original slot coincide. This injection from the finite column set to itself is a permutation. Substituting the original slots preserves the column bases.

This argument keeps occurrences in different rows separate even when the rows share elements. The [written proof and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/3936c8bb676af3bcd0d8f643068239ce7bf85915/results/rota-flag-block-tilings/PROOF.md) discuss [Ercan’s common-flag work](https://arxiv.org/abs/2612.11136) and the broader context of [Montgomery and Sauermann](https://arxiv.org/abs/2508.05601).

## Reproduction

The [replay script](verify_adapted.sh) uses Lean 4.35.0 and the repository’s pinned Mathlib. It reads [the dependency](https://github.com/1337isnot1337/solved-conjectures/blob/3936c8bb676af3bcd0d8f643068239ce7bf85915/lean/Conjectures/RotaFlagBlockTilings.lean) from Git at `3936c8bb676af3bcd0d8f643068239ce7bf85915`. In a shallow clone, fetch that commit first with `git fetch https://github.com/1337isnot1337/solved-conjectures.git 3936c8bb676af3bcd0d8f643068239ce7bf85915`. With the Mathlib dependencies available, run from the repository root

```sh
cd lean
lake env bash ../research/rota-basis-conjecture/verify_adapted.sh
```

The local run compiled both files in a temporary directory with warnings treated as errors, checked all 3 new theorem and lemma reports for `propext`, `Classical.choice` and `Quot.sound`, and replayed both modules with `leanchecker`. This is a separate research verification.
