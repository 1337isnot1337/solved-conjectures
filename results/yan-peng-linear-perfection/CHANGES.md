# Joint estimates in the sampling process

[Step lemma](STEP.md) · [Primary sampling](PRIMARY.md) · [Next step](LOADS.md)

We use the notation and update rules of [Primary sampling](PRIMARY.md). All estimates for one round are conditional on the past. All polynomial factors below are in $`s`$ with fixed exponents, including those for the moments used below.

## 1. Several exclusions in one round

Take at most $`s^{9A}`$ specified future options in different slots with $`q_a\le\lambda`$ and with no new incompatible pair between them. Also prescribe choices in at most $`s^{9A}`$ different current slots. Conditional on these current choices, of positive probability, we have

```math
\Pr(\text{none of the specified future options hit})
\le (1+D^{-b/32})\prod_a(1-q_a).
\qquad (4)
```

This relative estimate will be used even for very high moments. To prove it, first omit all block events involving any prescribed current slot. Their total unconditional probability is negligible, at most a polynomial times $`u=D^{-b/2}`$, since for each future option a current slot occurs in at most one of its blocks. The remaining probabilities are unchanged. Use intersection of the sets of current variables for the dependency graph of the remaining block events. The sum of probabilities in each neighborhood, including the event itself, is at most a polynomial times $`u`$. The sum of intersection probabilities over all adjacent distinct events is at most a polynomial times $`D^{-b/8}`$ by compatibility. Within a single option the block events are independent and have disjoint supports.

For clarity, if the remaining events are $`B_i`$ of probabilities $`p_i`$, the elementary local lemma induction with bounds $`2p_i`$ gives

```math
\Pr(B_i\mid \text{avoid any subset of the others})\le2p_i.
```

Indeed separate the conditioning into nonneighbors and neighbors. Independence handles the former and the conditional probability of avoiding the latter is at least $`1-2\sum_{j\sim i}p_j\ge1/2`$ by induction. Similarly the intersection of two events, given avoidance of a subset of the rest, has probability at most twice its unconditional probability, using both neighborhoods. For a lower bound on the probability of $`B_i`$ given avoidance of its predecessors, first impose only its nonneighbors as before and subtract the probabilities of its intersections with preceding neighbors, under that conditioning. Dividing by the probability of avoiding these neighbors cannot decrease a nonnegative lower bound. This gives at least

```math
p_i-2\sum_{j\sim i,\ j\text{ earlier}}\Pr(B_i\cap B_j).
```

Multiplying the bounds on avoidance gives at most $`\prod_i(1-p_i)`$ times the exponential of four times the intersection sum. Restoring the omitted factors costs at most the exponential of twice their probability sum. The full product is $`\prod_a(1-q_a)`$ by block independence for each option. This proves (4).

For specified assignments, multiply the weights of their future options and the indicators of their choices already made. Set this product to zero on a declaration between two still future specified options, or if a specified future option has $`q_a>\lambda`$. In each round the conditional mean of the new product is at most its old value times $`(1+D^{-b/32})(1-\zeta)^{-l}`$ where $`l`$ of the specified slots are current. This is (4) after drawing the current choices, with any extra zeroing of weights only decreasing the product. Iterating from $`D^{-h}`$ gives (3), since $`L`$ is polynomial. We use (3) for positive $`h`$ and the empty requirement has probability one.

## 2. Slot totals

Consider a future slot with current total in $`[1-\zeta,1+\zeta]`$ and $`q_a\le\lambda`$ throughout it. The temporary updated total has exactly its old mean. For concentration expose the independent groups of current choices in the blocks incident to the position. For one block the sum of weights $`w_a/(1-q_a)`$ of the options it hits, say $`Y_e`$, is bounded by $`D^{-b/2}`$ in every outcome, by the last-choice count and the bound on a single weight. Also

```math
\sum_e\mathbb E Y_e
=\sum_a\frac{w_a}{1-q_a}\sum_e\Pr(B_{a,e})
\le 6\lambda .
```

The martingale of conditional means of the updated total has differences bounded in absolute value by $`2D^{-b/2}`$, and total conditional variance at most $`24\lambda D^{-b/2}`$. Indeed replacing one block by an independent copy changes the total by at most $`Y_e+Y'_e`$. Average over as yet unexposed blocks and the copy, and use Jensen's inequality and the deterministic upper bound on each $`Y_e`$.

It follows that the probability of an error larger than $`\zeta/(3L)`$ is at most $`\exp(-s^{4A})`$ for large $`s`$. For example apply the exponential moment argument with parameter $`D^{b/8}`$ of either sign. For a centered difference $`X`$ with $`|zX|\le1`$, the conditional moment is at most $`\exp(z^2\mathbb E[X^2\mid\text{past}])`$ by $`e^x\le1+x+x^2`$ in this range. Extra exclusions from current draws at the same position have total weight at most $`2sG D^{-b/2}`$ by the bound on incompatible neighbors, hence cost less than $`\zeta/(3L)`$. Starting from one gives the required interval over all rounds. We test for a one-step error only under the preceding hypotheses at this slot, which are known before the draw.

## 3. Link sums

Fix $`a,l`$ as in (2) and a step $`i\lt l`$. We track the change from $`Z`$ to $`Z'`$. Require that the relevant future options have hit probabilities at most $`\lambda`$ and that no comparison at this step between their different positions gives an incompatible pair. Test the following estimate only under these local hypotheses and $`Z\le\lambda/2`$. Each original block contributes at most $`D^{-b/2}`$ to $`Z'`$ in **every** outcome. It still has a slot in round $`l`$ other than the root. Fixing the other choices and using the last-choice bound on that slot proves the assertion, even allowing the polynomial number of slot sets and factors of $`G`$ for unprocessed weight totals.

Put $`m=\lceil s^{6A}\rceil`$. Consider the sum of ordered products of $`m`$ contributions from **distinct blocks**. Its conditional expectation is at most

```math
(1+D^{-b/32})(1-\zeta)^{-rm} Z^m.
```

To see this expand the products into individual marks. Their slots off the root are at distinct positions, by linearity. Draw any specified current choices and apply (4) to the others exactly as in Section 1. All these comparisons concern different positions. Summing gives the bound.

If $`Z'>Z+\lambda/(4L)`$, the sum of these products is at least $`(Z+\lambda/(5L))^m`$, since avoiding used blocks costs at most $`mD^{-b/2}`$ at each selection. Markov's inequality bounds this failure probability by $`\exp(-s^{4A})`$, using $`\zeta=o(1/L)`$. The initial bound and at most $`L`$ such increases give (2).

All the conditional error tests are ordinary local events, evaluated from the initial independent randomness, with the stated unconditional upper bounds. There is no conditioning on a simultaneous successful outcome in these proofs. After also imposing the comparison tests between different positions, induction on the rounds gives all slot and link estimates. The [deletion argument](CLEANUP.md) imposes the remaining tests in the same local lemma.
