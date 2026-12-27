# Nine winning deletions in every one-factorization of order 16

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In every one-factorization of $`K_{16}`$, **at least nine distinct vertices** are winning deletions. Deleting any one of these vertices leaves a colouring of $`K_{15}`$ in which ten wild edges suffice to connect every colour class. The edges may depend on the deletion.

Equivalently, every eight proposed vertices contain a winner. If there were at most eight winners we could choose eight vertices avoiding all of them. This improves the [eight-deletion bound](eight.md) without a symmetry or team assumption. The order-15 case of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) asks whether **every prescribed deletion** works. That question remains open.

## Proof

A collision is an unordered pair of same-coloured edges. Write $`W(S)`$ for the weight of $`S`$, the number of collisions inside it. A seven-set has weight at least six because its 21 edges use at most fifteen colours and each occurrence after the first contributes at least one pair.

Fix any eight proposed vertices $`O`$. Call them ordinary and the other eight exceptional. The [weight lemma](parity.md) guarantees at least one of two configurations.

1. A seven-set of weight at most seven contains at most one exception.
2. A seven-set of weight six contains exactly two exceptions.

The proof counts collisions through one exceptional vertex. If neither configuration exists, the count forces every colour to be either internal to the two teams or entirely crossing. In such a [regular split](regular.md), two rows of the crossing colours give a seven-set as in the second case. This argument needs no information about winning deletions.

Suppose now that all eight ordinary vertices lose.

* Every six-set with at most two exceptions uses at most thirteen colours. Indeed a [fourteen-colour six-set](rootcount.md) contains at least three winners, and a [rainbow six-set](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six) contains at least four. At least one would be ordinary. With at most thirteen colours on fifteen edges, the weight is at least two.
* Every ordinary seven-set has weight at least eight by the [previous seven-set theorem](six.md#locating-a-winner-within-the-seven-set).
* Every seven-set with at most two exceptions has weight at least seven. The new [weight-six theorem](two6.md) supplies three winners in any seven-set of weight six, so at least one would be ordinary.
* Under these bounds the [one-exception argument](one7.md) excludes weight seven on a seven-set with exactly one exception.

This rules out both configurations, proving that $`O`$ contains a winner.

## Prior work and computations

Krystian Boruszewski’s [order-16 theorem](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/exact.md) already implies one winning deletion by the [component argument](four.md). His [rainbow six-set result](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six) is used above. His [order-seven symmetry](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/seven-deletions) and [Klein four-group](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/order-four/README.md#klein-four-group-actions) results give every deletion under their respective hypotheses. The separate [two-team theorem](four-mixed.md) gives every deletion if a balanced split has at most four mixed colours.

Both searches use the [local split tests](rootcount.md#which-seven-sets-supply-a-winning-root) together with the [criterion for four unbalanced doubles](regroup46.md). These tests draw on Boruszewski’s [endgame](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md) and refinements at scores [40](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity40.md), [41](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity41.md) and [42](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity42.md), together with [regrouping at 43](regroup43.md). The new searches adapt the earlier [weight-six checker](one6.cpp) and [spoke search](spokes.cpp). No representative survived among the 2,078 at weight six and 63,056 at weight seven. See the [weight-six replay](two6.md#replay-and-scope) and the [three stages at weight seven](one7.md#replay) for commands and counts.

Clear1nsight used OpenAI Codex to develop these arguments, implement the searches and check the written and Lean reductions. The replays cover the new computations and the indicated Lean modules. We use the earlier written results as cited.

## Conditional Lean reduction

[WildNine.lean](WildNine.lean) proves `winner_of_eight` and `nine_winning_deletions` for the [cut definition of a win](WildSix.lean). For each deletion it requires ten distinct pairs of remaining vertices such that, for every colour, every nontrivial cut is crossed by a matching edge of that colour or by one of the ten pairs.

The conclusions are **conditional on five inputs** for the given factorization.

* [`RichThree`](WildSevenOne.lean) gives three winners in a six-set using at least fourteen colours.
* [`RainbowFour`](WildNineSix.lean) gives four when all fifteen occur.
* [`SevenTests`](WildSix.lean) supplies the prior exclusions for [ordinary doubles](ordinary.md), [a tripled colour](triple.md) and [uniform deletion weights](uniform.md).
* [`SixCandidateTest 5`](WildNineSix.lean) rules out a weight-six seven-set with five specified losing vertices under the stated six-set bounds. Lean proves the spoke count and the reduction to this test. See [two6.cpp](two6.cpp).
* [`OneSevenTest`](WildNineOneSeven.lean) excludes the three stages for a weight-seven seven-set with one exception. Lean proves the [weight bounds](WildNineBounds.lean), the choice of stage, the two-unit excess calculation and the spoke and matching bounds. See [one7.cpp](one7.cpp).

The [weight lemma](parity.md#lean-verification) and [regular split lemma](regular.md#verification) have no external search hypotheses. The five inputs above, including the justification of the searches by the local tests, the C++ implementations, symmetry reductions and output counts, remain outside Lean. The nine-deletion argument does not require the previous eight-deletion searches.

From the repository root run

```sh
cd lean
lake env bash ../research/wild-number-complete-graphs/verify_seven.sh --nine
```

The [verifier](verify_seven.sh) compiles and replays 46 modules with Lean 4.35.0. It checks 14 statements and audits the axioms of 82 public theorems, including 20 in the fifteen new modules. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Run with `--eight` for the earlier eight-deletion verification, or without arguments for seven.
