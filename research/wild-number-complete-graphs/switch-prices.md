# Five winning pairs of exchanges from a fixed partition

We keep the labelled one-factorization $`M`$ from [the thirteen-move example](two-exchange.md) of [PR #3943](https://github.com/1337isnot1337/solved-conjectures/pull/3943), using the [same palette](WildExchangeExample.lean). Here we vary the **colouring** and keep a single new starting partition for all of them. The singleton is 33. Number the other points from 0 to 32.

**Theorem.** Let $`N`$ be any one-factorization of the same graph in which every matching uses edges from at most two matchings of $`M`$. The two old colours may vary with the new colour. Start with these block letters in vertex order, including the singleton.

```text
cdikjaeghdbbeggjeckkaidcbfhjaiffhl
```

Of **196 fixed pairs of exchanges**, at least **five** yield winning partitions for $`N`$. They are different even after forgetting the block names. Each pair exchanges points in different triples, using four distinct points and two distinct unordered pairs of triples.

Consequently the wild number is **22** for $`N`$ and for its restriction to the first 33 points. Equivalently, at order 33 test the hypothesis on the completion obtained by joining each point to the singleton in its missing colour. See [the reduction to triples](order-39/README.md#reduction-to-triples) and the [formal transfer](WildExchangeSharp.lean). This is a restricted case of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), tracked as #155 in the [coordination note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056).

The start wins for $`M`$ itself and can fail for $`N`$. For example, exchange the names of colours 22 and 28 on the edges inside $`\{3,8,9,15,20,23\}`$, a common closed set. Consider row 33 of the [table](WildSwitchData.lean), numbering rows from zero.

| Exchanges of points | Failed colours |
| --- | --- |
| none | 28 |
| 4 with 25 | 14 |
| 20 with 27 | 1 |
| both in either order | none |

Thus either order repairs the failure, introduces a different sole failure at the middle step and then wins. The [graph check](switch_prices.py) finds **183** winning outcomes among the 196 for this example. The general theorem allows any intermediate failures. It makes no assertion about the necessity of two exchanges.

## Pricing the edges

For each row of the table the five entries are the two pairs of points and a nonnegative weight $`w_i`$. The weights sum to 1,000,021. The largest is 10,870. Assign a price $`p_{xy}`$ to each undirected edge, stored in increasing endpoint order, with total 7,686,497. For any possible matching $`D`$ let $`L(D)`$ be the sum of the weights of the rows where $`D`$ fails to connect the twelve blocks after contraction. We check

```math
L(D)+204000\le\sum_{xy\in D}p_{xy}.
```

This is a finite test on just **1,373** matchings. There are the 33 original matchings. For any two different old matchings, their union is a disjoint union of even alternating cycles. On each cycle one must take all edges of one of the two matchings. Taking both colours somewhere gives 1,340 further matchings over the 528 pairs. The [Python check](switch_prices.py) enumerates these and verifies distinctness. The [Lean walk proof](WildSwitchWalks.lean) allows repetition and checks that all possibilities are covered.

As $`D`$ runs over the 33 colours of $`N`$, each edge is charged once. So the weight of all losing rows, counting each only once, is at most

```math
7686497-33\cdot204000=954497.
```

This leaves at least $`1000021-954497=45524>4\cdot10870`$ winning weight. Distinct rows give distinct unlabelled partitions. The checker compares the sets of blocks, and Lean distinguishes them by the same-block tests on the short list `tests` in the table file.

For reproducibility, row $`x`$ of `costs` in that file stores the prices as $`\sum_y p_{xy}2^{20y}`$ with zeros for $`y\le x`$. The search used linear programming with SciPy and HiGHS, then rounded the solution and adjusted the prices to enforce every inequality. Adding 12,000 to the signed prices puts them in nonnegative form. Each matching has seventeen edges, explaining the fixed rebate. Verification uses only the displayed integer data and the original palette.

## How often does the start fail?

Count labelled edge partitions up to renaming colours. Different partitions may be isomorphic. The two-old-colour condition gives the following counts.

| Condition on the starting partition | Number of edge partitions |
| --- | ---: |
| Any | 2,703,841,469,316,060,875,906 |
| At least one failure | 635,050,313,935,772,646,786 |
| Exactly one failure | 565,349,258,995,062,043,850 |

Use the [cycle description for recolourings](circle-switches.md#how-many-recolourings-of-the-cyclic-example). The argument with the bipartite incidence graph of new and old colours applies verbatim here. Name each new matching by the old colour of its edge at the singleton. A nontrivial cycle of the permutation of colours acts on one nonempty vertex set that omits the singleton and is closed under every old matching of that cycle.

For every pair of old colours enumerate the nonempty unions of alternating cycles avoiding the singleton. For every such vertex set list **all** old colours that preserve it. The largest list has size three. There are 350 pairs of colours with 670 choices of a common set in total, and six triples with one set each. Each triple has two orientations.

Process the first unused colour in a fixed order. Leave it fixed or choose one of the available pairs or oriented triples through it and a common closed set. Delete the colours used and repeat. The empty set of colours has count one. This recurrence counts every edge partition once, since the cycle and common set can be read from the matching intersections. Choices on disjoint groups of colours are independent even when their vertex sets overlap.

To track the number of failures, weight each choice by $`z^j`$ where $`j`$ of its resulting matchings fail at the centre. The full polynomial evaluated at 1 gives the total. The script evaluates it again at $`2^{80}`$ and reads off its coefficients. No carry is possible, since the separately computed total is smaller than $`2^{80}`$.

## Checks and attribution

Run `python3 -IB switch_prices.py` here to check the graph calculations, or add `--count` for the recurrence. The latter uses more memory. From [lean/](../../lean/) run `lake env bash ../research/wild-number-complete-graphs/verify_two_exchanges.sh`.

* [WildExchangeTickets.lean](WildExchangeTickets.lean) gives the weighted union bound. [WildSwitchPrice.lean](WildSwitchPrice.lean) applies it to the disjoint edge bills of a factorization.
* [WildExchangeCuts.lean](WildExchangeCuts.lean) tests all nonempty sides avoiding the singleton. Bit $`2048i+j`$ represents the subset numbered $`j`$ for layout $`i`$. [WildSwitchCheck.lean](WildSwitchCheck.lean) first verifies its stored block labels against the exchanges and then checks the price inequalities by kernel reduction.
* [WildSwitchWin.lean](WildSwitchWin.lean) proves the guarantee for every permitted factorization and both sharp wild numbers. [WildSwitchSquare.lean](WildSwitchSquare.lean) proves the four failure sets above. The counts of recolourings and the count of 183 in the example are separate exact Python calculations.

The starting point is [Krystian Boruszewski's analysis of one failure](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/one-failure) and the two-exchange work in [#3943](https://github.com/1337isnot1337/solved-conjectures/pull/3943) and [#3957](https://github.com/1337isnot1337/solved-conjectures/pull/3957). For factor-switching see [Kaski, de Souza Medeiros, Östergård and Wanless](https://doi.org/10.37236/3606). Clear1nsight used OpenAI Codex for this extension. The unrestricted problem at both orders remains open.
