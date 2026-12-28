# Lean formalization of the small-cover congruence

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3396) with Claude Sonnet 5.6.

This formalizes both theorems of [the written proof](COVER-PARITY.md), including Conjecture 1 of Best, Marbach, Stones and Wanless. The proof uses no unproved published result.

[Lean source](../../lean/Conjectures/BestMarbachStonesWanless.lean). All names below are in the namespace `BestMarbachStonesWanless`.

## Definitions

* `Meets f S`: every value of the labelling `f` occurs on some object in the finite set `S`.
* `IsCover lab S`: `S` meets every label of every class, where `lab e i` is the label of the object `e` in class `i`. `IsMinimalCover lab S` adds that no proper subset is a cover.
* `covers lab k` and `minimalCovers lab k`: the covers, respectively minimal covers, with exactly `k` objects.
* `LineParity lab π`: leave any one class free and fix a label in every other class; the number of objects with those labels is congruent to `π` modulo two.
* `IsLatinSquare L`: for `L : α → α → α`, every row and every column is injective. The square's order is `Fintype.card α`, with `α` finite.
* `entry L`: the objects are the cells, and the three labels of a cell are its row, column and symbol.

## Theorem 1

`latinSquare_covers_congruence` states that for every Latin square of positive even order $`n`$,

```math
t \equiv 2q \pmod 4, \qquad 2q \equiv 2q_{\min} \pmod 4,
```

where $`t`$ and $`q`$ count the covers with $`n`$ and $`n+1`$ cells and $`q_{\min}`$ counts the minimal covers with $`n+1`$ cells.

`card_covers_eq_card_transversals` shows that $`t`$ is the number of transversals in the usual sense: permutations `σ`, choosing a column in each row, for which the chosen symbols are distinct.

Related statements:

* `latinSquare_card_covers_eq`: $`q = q_{\min} + n(n-1)t`$, for every nonempty finite `α` and without the Latin condition.
* `latinSquare_transversals_of_odd`: for a Latin square of positive even order, if $`q`$ is odd then $`t \equiv 2 \pmod 4`$.
* `latinSquare_even_of_no_transversal`: for a Latin square of positive even order without a transversal, $`q`$ and $`q_{\min}`$ are even.
* `isLatinSquare_add`: the addition table of `ZMod n` is a Latin square.

## Theorem 2

`card_covers_modEq` takes at least three classes, all of the same positive even size $`n`$, a finite type of objects, and `LineParity lab π` for some `π`. Different objects may have the same labels. It concludes $`t \equiv 2q \pmod 4`$.

`card_covers_congruence` adds that `lab` is injective and also concludes $`2q \equiv 2q_{\min} \pmod 4`$.

`latinHypercube_covers_congruence` gives both congruences for the graph of a Latin hypercube (`IsLatinHypercube`: changing any one input changes the output) of positive even order with at least two inputs.

## Further statements

- `isMinimalCover_iff_erase`: minimality by removing single entries, as in the source paper, is the same as `IsMinimalCover`.
- `two_mul_card_covers_modEq_minimal`: $`2q\equiv2q_{\min}\pmod 4`$ for every nonzero order.
- `latinSquare_transversals_of_odd_minimal`: for even order, odd $`q_{\min}`$ forces $`t\equiv2\pmod 4`$.
- `isLatinHypercube_sum`: Latin hypercubes exist in every order and dimension.

## How the proof is organized

* `sieve` is inclusion–exclusion over the missing labels of one class; `card_meets_exact` and `card_meets_succ` count the choices meeting the remaining class.
* `pointwise` is the congruence modulo four for $`P - 2Q`$.
* `signed_adm_of_even` and `signed_adm_of_odd` handle the two line parities with the complementation involutions.
* `oddCount_swap` compares two choices of classes using the rank of a binary matrix and its transpose.
* `three_classes` is the three-class theorem. `card_covers_modEq` reduces any number of classes to it.

The finite enumerations reported in [the review](COVER-REVIEW.md), such as the counts for the order-eight example, are not reproduced in Lean.
