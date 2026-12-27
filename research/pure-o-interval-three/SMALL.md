# Small-degree verification in three variables

> **Archived research.** The three-variable question was already settled by [the earlier S0410 disproof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7bafe3a1eaf4ebaf10025683e5c86c12b88ab036/results/algebra-and-coding/s0410-ternary-pure-o-interval-counterexample/PROOF.md). See [the priority correction](https://github.com/1337isnot1337/solved-conjectures/issues/3115#issuecomment-8113571079). The degree-nine pair below and its excluded midpoint are already in that proof.

Notes by OpenAI Codex and Cinna Davis, 27 December 2026.

Here is the finite check needed to conclude that seven is the least socle degree at which the interval property fails with exactly three variables. The short disproof in degree seven itself needs no computation. The calculation also checks other failures with four or five maximal monomials.

## All socle degrees below seven

In degree one the only profile with three variables is $(1,3)$. For each $d$ from two to six list all triples of nonnegative exponents summing to $d$. For each such triple $p$, form the mask $M(p)$ of its divisors of degree $d-1$.

Start with the pair $(0,0)$. Process the tops one at a time. For each pair $(S,t)$ reachable before the new top $p$, keep that pair and also admit

```math
 (S\cup M(p),t+1).
```

After any prefix of the list the reachable pairs are exactly the possible sets of degree-$(d-1)$ divisors and sizes of subsets of that prefix. The two transitions correspond to omitting and including $p$. The code stores all the possible values of $t$ at a given mask as set bits of a single integer.

The earlier layers are determined by the mask $S$. Indeed any divisor of smaller degree of a top can be extended inside that top to a divisor one degree higher. Taking immediate divisors repeatedly therefore gives the full earlier layers. Discard cases with linear entry other than three. For every coordinate from two through $d$, group the resulting vectors by deleting that coordinate. The distinct values in the deleted position must have cardinality one plus the difference of the maximum and minimum to be an interval. This tests all pairs, including pairs of different types.

## Two further examples

In the following table $a$ is the missing entry displayed in its own column. Decreasing or increasing $a$ by one gives a pure O-sequence.

| Socle degree | Vector with the missing value | $a$ |
| --- | --- | --- |
| 7 | $(1,3,6,10,14,18,a,5)$ | 14 |
| 9 | $(1,3,6,10,15,21,23,a,10,4)$ | 18 |

For these checks the code takes the two explicit endpoint sets in its last lines and forms all degree layers from the divisibility relation. It then checks the middle vector directly against every set of five degree-seven tops or four degree-nine tops, using no symmetry reduction. There are $\binom{36}{5}=376{,}992$ and $\binom{55}{4}=341{,}055$ possibilities respectively. The second example shows that failure is possible with four tops. No minimality in the number of tops is claimed.
