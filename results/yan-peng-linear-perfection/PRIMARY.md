# Sampling the primary choices

[Step lemma and notation](STEP.md) · [Joint estimates and concentration](CHANGES.md) · [Deletion](CLEANUP.md)

We construct a process on the slots in the [step lemma](STEP.md). Its random coordinates are independent, one uniform random number per slot, used to draw from a distribution determined by earlier rounds. The number of rounds is $`L=\lceil s^{100r}\rceil`$. We use two small bounds

```math
\lambda=s^{2r}/L,\qquad \zeta=s^{-300r}.
```

## 1. Scheduling

We can assign each slot to a round so that, through each particular slot assignment $`a`$,

* the sum in (1) restricted to marks having **some other** slot in a specified round is at most $`2k s^r/L`$, for each round,
* the analogous sum for marks with any two slots in one round is at most $`2k^2s^r/L`$.

Indeed give each slot an independent uniform round and for each test condition on the round at $`a`$. The means are at most half the stated bounds. Changing another slot's round has influence bounded by the sum for marks using it, negligible in $`D`$ by the single-block estimate and linearity. Those bounds sum to at most $`ks^r`$. Bounded differences and the local lemma as in the [step lemma](STEP.md) prove the assertion. Fix the schedule.

## 2. Weights and exclusions

Initially every option (a choice of color in a particular slot) has weight $`1/D`$. The total in an unprocessed slot should stay in $`[1-\zeta,1+\zeta]`$. In each round make independent choices for its slots, conditionally on the history, proportionally to weight. For a slot outside this interval use a blank. A blank fits no mark. These conventions on unsuccessful histories make the process local.

During the process we identify pairs of options in distinct slots as incompatible. We describe how these pairs are handled below. Already chosen options, even ones to be discarded later, are used in the tests on marks.

Consider an option $`a`$ whose slot is later than the current round $`i`$. A **hit** on it occurs if some mark through it has every other slot already selected or in round $`i`$, at least one in round $`i`$, and those choices agree with the mark. A hit excludes $`a`$. Its conditional probability $`q_a`$ is computed before sampling the current round, ignoring the extra pair exclusions described below. Use the temporary update

```math
w'_a=w_a\frac{\mathbf1_{\{\text{no hit on }a\}}}{1-q_a}.
```

If $`q_a>\lambda`$ set the weight to zero instead. We will ensure this exception is unnecessary for positive weights. Before any round, a single weight is at most

```math
G/D,\qquad G=\exp(3s^{2r}),
```

since $`(1-\lambda)^{-L}\le G`$. Thus individual draw probabilities are at most $`2G/D`$ even with the blank convention.

## 3. Common hits and incompatible options

For a given future option $`a`$, group its potential hits by original block $`e`$, and write $`B_{a,e}`$ for that block's hit event. Distinct blocks through $`a`$ use disjoint sets of current slots. Each block event has conditional probability at most

```math
u=D^{-b/2}
```

for large $`s`$. Indeed choose the at most $`2^rs^r`$ possible slot sets, condition on all but one of their current slots, and use the last-choice bound after (1) multiplied by $`2G`$. The same bound holds with any one current slot fixed for those marks that still have a further current slot. A block event uses at most $`rs`$ slots.

Before updating the weights, for any pair $`a,a'`$ in distinct future slots compute

```math
I(a,a')=\sum_{e,f}\Pr(B_{a,e}\cap B_{a',f}\mid\text{past}),
```

summing only over pairs with a common current slot in their sets of variables. If $`I(a,a')>D^{-b/8}`$, record the pair as incompatible. Require as a local test that this never happens between **different** positions. Temporary updates in the present round are unchanged.

### Different positions

The test fails with probability at most $`\exp(-s^{4A})`$ for a specified pair and round. Here it is important that the patterns are linear. If $`e=f`$, at most one block can contribute and the bound is $`u`$. Each other pair of blocks meets at just one current position. The graph of these pairs, with the blocks through the two options on the respective sides, has degree at most $`r`$. We can partition the pairs into a bounded number of classes such that in one class the unions of the two blocks are disjoint outside the two root positions. Indeed any other position belongs to at most one block through each root, hence to at most $`2r`$ pairs. A pair of distinct blocks meeting at a current position cannot contain the other root in either block, since this would give an intersection in at least two positions.

For each pair bound its intersection probability by the sum over the possible slot sets for the two marks. In each such term keep the actual previous choices but use independent uniform choices for the current slots, shared on the overlap, multiplying by $`(2G)^{2r}`$. A previous blank makes the term zero if required. This upper bound as a function of the earlier outcomes is at most $`D^{-b/2}`$ for each block pair, by the last-choice estimate on the first block and the polynomial number of slot sets. Under independent uniform choices at the earlier slots, the sum of means of the bounds over all block pairs is at most $`D^{-b/2}`$ as well. In fact, after conditioning on the first block, the second uses at most one of its positions, with at most one common slot in a given mark. Besides the fixed second root there remains a free choice there since $`k\ge3`$. Apply the last-choice bound on that side and (1) on the first, allowing the factor $`r`$ for the number of partner blocks, the polynomial number of second slot sets and the factor $`(2G)^{2r}`$.

For disjoint block pairs in a class the expectation of a product of the bounds is at most the product of their independent means multiplied by $`(2G)^{2r}`$ per pair. This follows simply by exposing the required previous outcomes in chronological order, since each particular choice has probability at most $`2G/D`$. A sum greater than $`D^{-b/8}`$ divided by twice the number of classes gives a sum of ordered products on $`m=\lceil s^{5A}\rceil`$ distinct pairs at least the $`m`$-th power of half that threshold. Indeed at most $`mD^{-b/2}`$ weight is lost in avoiding used pairs. Markov's inequality now gives the claimed failure bound.

### One position

Here many blocks may be common. For a fixed future option $`a`$ with $`q_a\le\lambda`$, sum $`I(a,a')`$ over other slots and their options in the same position. Only identical blocks can contribute. In any outcome a hit in a given block can hit at most $`2^rs^{r+1} D^{1-b}s^{1/4}`$ options there, by fixing all other slots of each possible mark and using the last-choice estimate. The sum of block hit probabilities at $`a`$ is at most $`-\log(1-q_a)\le2\lambda`$ by independence. Thus over all rounds in which $`q_a\le\lambda`$ the option acquires at most $`D^{1-b/2}`$ incompatible neighbors in its own position.

Use declarations within a position as follows. When an option is drawn, zero the weights of its incompatible neighbors in later slots of that position, in addition to the temporary update. For this rule only use declarations made with both hit probabilities at most $`\lambda`$. If two incompatible options are drawn in the **same** round, we will erase at least one in the [deletion procedure](CLEANUP.md). Call such a pair a simultaneous pair. On successful histories all declarations were made with hit probabilities at most $`\lambda`$. Consequently every surviving collection of primary options is compatible. Here compatible means that no pair had a declaration at any time before the earlier draw, including for equal draw times.

## 4. Link and slot tests

For any fixed slot assignment $`a`$ and round $`l`$, let $`Z(a,l)`$ be the sum over marks through $`a`$ with some **other** slot in round $`l`$. The term of a mark is the product of weights at its other slots, with processed weights replaced by the indicators of the actual choices. We ignore the draw or survival of $`a`$ itself. Maintain the test through just before round $`l`$. Its initial value is at most $`2ks^r/L`$. Require throughout

```math
Z(a,l)\le\lambda/2 .
\qquad (2)
```

In particular $`q_a\le(1-\zeta)^{-k}Z(a,i)\le\lambda`$ for any future option at round $`i`$. We use upper bounds only.

The [next note](CHANGES.md) shows that slot totals stay in their required interval and (2) holds, using local tests of failure probability at most $`\exp(-s^{4A})`$. It also proves the following upper bound. For any collection of $`h\le s^{8A}`$ specified choices in distinct slots,

```math
\Pr(\text{drawn and compatible})\le (1+s^{-20r})^h D^{-h}.
\qquad (3)
```

Here we may require, on these options, that before their draw the hit probabilities never exceed $`\lambda`$. This automatic condition on a successful outcome can always be included in local tests using (3). No conditioning on the success of the local lemma is meant.

Each update uses only local information. In particular comparison between options uses original blocks with a common current slot, and new within-position declarations impose only within-position extra exclusions. Thus the radius for the process through round $`i`$ is at most $`6i+6`$ in the graph of the step lemma. This also applies to local tests of compatibility using block probabilities. Tests of tuples far apart need compare only those option pairs close enough to share a current slot in their block events.
