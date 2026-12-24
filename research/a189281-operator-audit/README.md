# A189281 and the printed order-thirteen operator

[Spahn and Zeilberger, Challenge 1, p. 12](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimPDF/perms.pdf#page=12)
allows either the Kauers–Koutschan recurrence or Zeilberger's order-thirteen
recurrence. This check covers the latter in its printed normalization.
It addresses the operator comparison in [issue 727](https://github.com/1337isnot1337/solved-conjectures/issues/727).
Sponsor adjudication remains separate.

## Source comparison

The [Formula section of A189281](https://oeis.org/A189281/internal) gives
Doron Zeilberger's expanded recurrence, reformatted by Manuel Kauers, and
Mark van Hoeij's factorization. The [existing Lean operator](../../lean/Conjectures/KauersKoutschanSupplementEvaluation.lean)
clears a denominator in the last factor. Its coefficient of shift 13 is
four. The printed operator is monic.

[Expanded.lean](Expanded.lean) transcribes the fourteen coefficients in
ascending shift order, so `a j` denotes the entry at index `n + j`.
`orderThirteen_eq_four_mul_expanded` proves equality to four times that
transcription for **every** rational index and **every** rational sequence
of inputs. It expands the shifted factors before polynomial normalization.
This checks the lower coefficients as well as the leading term, without
a division by any polynomial in the index.

The repository's [count](../../lean/Conjectures/KauersKoutschanPermutationCount.lean)
uses permutations of `Fin n`. Translating positions and values by one
preserves the forbidden rise of two across positions two apart. The test
is directed. Its domain is empty for lengths zero, one and two.
Applying the identity to the [order-thirteen proof from PR 730](https://github.com/1337isnot1337/solved-conjectures/pull/730)
and cancelling the nonzero constant four gives
`permutationCount_expandedOrderThirteen` at every natural index.
In particular, the specialization loses no initial indices. The
[original counting argument](../../results/kauers-koutschan-recurrence/PROOF.md)
and its Lean proof are reused unchanged.

## Replay

From the repository root with the pinned Lean and Mathlib dependencies,
build the existing proof and check the audit module separately.

```sh
cd lean
lake build Conjectures.KauersKoutschanSupplement
audit=../research/a189281-operator-audit
lake env lean -j1 -DwarningAsError=true -R "$audit" \
  -o .lake/build/lib/lean/Expanded.olean "$audit/Expanded.lean"
lake env leanchecker -v Expanded
```

A separate transcription check compared the fourteen rational coefficient
polynomials to the OEIS formula. That script is not included here. The residual also vanishes on all 288
complete windows of [Rintaro Matsuo's 301 tabulated entries](https://oeis.org/A189281/b189281.txt).
The general result comes from the Lean identity and the existing recurrence proof.
