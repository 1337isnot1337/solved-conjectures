# A two-chain cut can cross often with no balanced cross comparison

**Scope.** An infinite connected family of finite posets rules out extending the chain-star crossing rule to all two-chain seams, even with a half-balanced comparison on one side. This is not a counterexample to the 1/3–2/3 conjecture or the Golden Partition Conjecture. Worked out from the exact transfer; direct written self-audit, no independent review or priority claim.

For every positive odd integer m, take the left side L to be the disjoint union of a chain of length 3m and a chain of length m, followed by a common top a_2. Let a_1 be the greatest element of the long chain. Then (a_1,a_2) is the interface chain. Under a uniform L-extension, the probability that the last two elements are a_1,a_2 equals 3/4: before the forced common top, the last slot of a uniform interleaving of the two disjoint chains is occupied by the long chain with probability 3m/(4m). The last element alone is always a_2. Also L has a half-balanced comparison: compare the middle element of each odd-length chain. Reversing the shuffle and reversing the labels within each chain is a bijection of the extensions before the common top. It fixes the two labels as chain positions and exchanges their two orders.

For R, first form a four-element poset T with minimum b_1, above which there is a two-element chain b_2<d and an element e incomparable with both. Add one element c incomparable with all of T. The interface chain is b_1<b_2. The probability that b_1 is first in a uniform R-extension is 4/5: the first slot in the interleaving of T and c is occupied by T with that probability. Conditional on b_1 first, the probability that b_2 is next is 1/2. In fact the remaining three T-elements must supply the next slot with probability 3/4, and within those three the probability that the bottom of the two-chain is first is 2/3. Thus the probability of the initial prefix b_1,b_2 is 2/5.

Join the two sides with all cross pairs forward, except for a_1 incomparable with b_1 and a_2 incomparable with b_1 and b_2. These comparisons are transitive: the L interface is a terminal filter, the R interface is an initial ideal, and the two rows of missing pairs are the nested initial prefixes of lengths one and two. The incomparability graph is connected for every m. The disjoint left chains form a connected complete bipartite incomparability graph before the top; a_1 connects it to the right through b_1, a_2 also connects through b_1, and c connects all of R.

Project an extension onto the four interface labels. The [exact transfer formula](TWO-CHAIN-INTERFACE.md) allows exactly the following five interface orders. Relative to the product of the numbers of side extensions, their weights are as follows:

| Order | Weight |
|---|---:|
| a_1,a_2,b_1,b_2 | 1 |
| a_1,b_1,a_2,b_2 | 4/5 |
| b_1,a_1,a_2,b_2 | 3/5 |
| a_1,b_1,b_2,a_2 | 2/5 |
| b_1,a_1,b_2,a_2 | 3/10 |

For example the last order requires both full interface segments to be exposed, and its weight is (3/4)(2/5). The only omitted shuffle of the two two-chains would place b_2 before a_1, which is forbidden. On division by the total 31/10, the three inverted cross comparison probabilities are respectively

```math
\Pr(b_1\lt a_1)=9/31,\qquad
\Pr(b_1\lt a_2)=21/31,\qquad
\Pr(b_2\lt a_2)=7/31.
```

The first and third are less than one-third, and the middle is greater than two-thirds. The probability of any crossing is the middle value, so this is an infinite family with crossing probability above two-thirds, a half-balanced side, and no one-third-balanced cross comparison. In contrast, the chain-star theorem always finds a balanced cross comparison in this regime. These particular full posets even have a golden partition using an **internal first comparison**. Compare the two middle elements of L first, then compare a_1 with b_1. Conditional on a_1 preceding b_1, the L order is uniform: the only L-tail condition in the three corresponding shuffles is that a_2 is last, which is certain. Thus each first branch contains noninverted mass 11/31 from the L half-comparison, and inverted mass at most 9/31. Its first mass plus its larger second mass is at most (11+9+11)/31=1. This explicitly separates failure of every cross comparison from success of an adaptive strategy using one internal comparison.

The construction also explains why monotone survival probabilities, positive association, or total positivity of the crossing envelope cannot alone replace the size-one interface hypothesis in the high-crossing chain-star argument: the two sides here are actual finite posets and satisfy the [log-modular interface theorem](INTERFACE-FKG.md). No numeric search is needed to verify the infinite family.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/d69d5db37fb13489b891a9033d71e4e120e106ac/research/one-third-two-thirds-two-chain-crossing-obstruction.md) · [Supplemental exact replay](https://github.com/1337isnot1337/solved-conjectures/blob/ec1dd2e9db42a6b08ffe367b8cf10b507edd9620/research/check_poset_crossing_obstruction.py).
