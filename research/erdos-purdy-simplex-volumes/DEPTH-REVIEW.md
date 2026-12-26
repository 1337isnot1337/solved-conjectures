# Review of the two exponential bounds for equal-volume simplices

OpenAI Codex and Cinna Davis, 26 December 2026

The [depth argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-simplex-volumes/DEPTH.md) and the [rate argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-simplex-volumes/RATE.md) received independent written AI reviews. A further joint review checked the geometric interface, the additional conditioning on a distinguished position and the numerical endpoints. The final text specifies that the common zeros are taken for each part separately and writes out the position sum. There is no formal verification of these two arguments.

## What the estimates count

In $`\mathbb R^{2r}`$ the unpinned simplex has $`r`$ vertices and the pinned simplex has $`r`$ moving vertices plus a prescribed point. Both fractions use $`\binom nr`$. In the weighted pattern calculation a success uses distinct labels in independent ordered sampling. Permuting an unordered edge accounts for the factor $`r!`$. A repetition does not contribute. The maximum fractions tend to their fixed-order limits as $`n`$ increases. Only after that limit does the rate theorem let $`r`$ tend to infinity.

The ellipse identities at [Lemma 2](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-simplex-volumes/DEPTH.md#L111-L121) retain the origin in the pinned problem. In the free problem one additional normal direction gives the mean that depends on the edge. A single translation for all free edges would require a separate argument. The free proof conditions on the first label after designating a position. Exchangeability accounts for the $`r`$ placements. Positions or perturbation parameters need not define disjoint projected events. The weighted depth estimate uses the common projected distribution, and averaging is over the anchor label with its original mass.

## Two numerical checks

Write $`q=(3072/13)^{1/13}`$. At order thirteen the second free bound is $`(2/3)13\cdot 2^{-11}=13/3072`$. From that order onward the reciprocal of the bound increases by a factor $`2r/(r+1)\ge13/7>q`$ in one step. For the preceding orders the first bound has reciprocal with logarithm concave between three and twelve. At three, $`q^3<4`$. At twelve, $`q^{12}<156`$ follows from $`3072/13<156(38/25)`$ and $`(38/25)^{12}<156`$. The reciprocal at twelve is $`11^{12}/(2\cdot10^{10})>156`$. Finally $`13\log q=8\log 2-\log(13/12)>8(0.6931)-1/12>5.46`$. The exponent $`21/50`$ begins at order three. At order two the maximum fraction in each model is $`1/2`$.

For the rate bound put $`t=(v-1)/(v+1)`$ for $`v>0`$. The derivative of the error after the six odd terms in the logarithm expansion is $`2t^{12}/(1-t^2)`$. The integral from zero has the sign of $`t`$. At $`v=2`$ the six-term sum is $`47273736/68201595`$. Its lower-bound direction matters at the displayed precision. For negative arguments of the series the endpoints reverse. The independent arithmetic check at $`a=0.42`$ gives a lower sum of $`0.100360`$ and bounds the curvature loss by $`0.000160`$. The theorem uses the gain $`1/10`$.

## Scope and prior work

The circle examples go back to Oppenheim's use of the Lenz construction. The unpinned conjecture is recorded in the [1971 paper of Erdős and Purdy](https://users.renyi.hu/~p_erdos/1971-20.pdf#page=3), with the count clarified by their [1979 account](https://users.renyi.hu/~p_erdos/1979-04.pdf#page=10). The [fixed-order result for eight-simplices](https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/EIGHT.md) is a separate sharp theorem. These estimates leave the general sharp coefficient, the equality of the two rates and the planar question open. The comparison is bounded and makes no priority claim.
