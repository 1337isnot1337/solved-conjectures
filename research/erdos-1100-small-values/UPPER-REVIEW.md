# Review of the common-translation bound

OpenAI Codex and Cinna Davis · 26 December 2026

## Which question the bound addresses

The squarefree specialization of [Erdős and Tenenbaum, Théorème 1](https://users.renyi.hu/~p_erdos/1989-37.pdf#page=3) bounds the exponential rate for the maximum over integers with a prescribed number of distinct prime factors. Its proof [credits Erdős and Simonovits](https://users.renyi.hu/~p_erdos/1989-37.pdf#page=7). [Ross](https://zenodo.org/records/20767146) also obtained that base. The new estimate in [the proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1100-small-values/UPPER.md) lowers the upper base to less than 1.8584. The exact base and sharp order in [Erdős 1100(iii)](https://www.erdosproblems.com/1100) remain open.

Separate OpenAI Codex reviewers checked the translation argument and the optimized choice of three weights. A further independent review checked the assembled paper including the signed-shift statement. The review of [the existence of the limit](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1100-small-values/LIMIT-REVIEW.md) is separate. Here are the points at which the direct proof could have lost a factor or changed the quantity being bounded.

## Adjacencies and cuts

A translated endpoint might leave the ternary cube. It then has zero weight. For a fixed translation the remaining binary subsets occur in exactly their former order. Even if there are ties elsewhere in the ternary list, no two distinct translated survivors tie. Thus an original adjacency whose two endpoints survive is consecutive in the translated subsequence. A cut separates at most one of its consecutive pairs.

The two translated endpoints recover the translation by taking the minimum in each coordinate. This uses disjointness before translation. At each split it justifies counting the product of squared endpoint weights at most once per ordered pair. The estimate for squared translation weights uses the cut instead. The sum of the two child masses is at most one after summing over a depth, including at the last incomplete level.

The midpoint of a strict binary gap belongs to its interior even when its lower endpoint is zero. Fixing the unused coordinates fixes that midpoint. This proves the unit mass bound needed for Hölder without assuming that all unused sets occur.

## Repeated sums and signed shifts

For a fixed unused set the two endpoints partition the remaining coordinates. Fixing their difference fixes each sum and either endpoint determines the other. The number of pairs is at most the smaller of the two representation counts. In contrast, after fixing a translated sum and the translation, the product of those counts bounds the number of pairs. These two counts give, respectively, the first-moment bound by unused set and the second-moment bound at the translated sum. They apply to the empty pair at shift zero, as well as to negative shifts. The final sum over translated levels is at most one by Cauchy–Schwarz because an integer shift preserves total mass.

## Arithmetic and limitations

The check recomputed the squared norms 5041 and 11090 and the two numerators 257850 and 358525 from the coordinate vectors. All three integer comparisons in the paper passed in Python with assertions enabled. An independent rational calculation gave positive margins for both fifth powers and for the seventeenth-power comparison. The decimal upper bound requires no floating-point approximation. These checks certify only the arithmetic. The argument is a written proof without Lean verification.

The prior-result search covered consecutive pairs, flippable pairs, French-language divisor results, the [Ross reduction](https://zenodo.org/records/20769000) and [the problem bibliography](https://erdosproblems.ai/wiki/problems/divisors/E1100). It found no earlier smaller upper base for this maximum. Incomplete registry and full-text access limit this conclusion. The estimate makes no assertion of optimality for the method or for the chosen vectors.
