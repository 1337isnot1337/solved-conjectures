# A split of score at most 45 and three completion tests

**Partial result for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In any one-factorization of $`K_{16}`$ with **any prescribed root**, some six ordinary vertices admit a legal split of score at most **45**, with no colour tripled on the seven points. At least [six distinct six-sets reach 46 or better](extensions.md). These counts are nested. Neither bound guarantees a completion for the unrestricted order-15 case of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6).

Use the [order-15 reduction](README.md) and [Krystian Boruszewski's endgame](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md). On seven vertices including the root, discard any set with a colour on three edges. A colour on two edges is a double. Each of the $`h`$ doubles meeting the root forbids the split into triples that puts its other three vertices together. On a remaining split the score is $`36+h+3j`$, where $`j`$ counts ordinary doubles with two endpoints on each side.

## Exchanging a vertex of the core

Call the root and five ordinary vertices a **core**. We prove the following local statement. If no colour triples on the core and at most two colours double, there is a start of score at most 45 keeping the root and at least **four** of those five ordinary vertices. Such a core exists by the [weighted count](extensions.md#getting-enough-five-sets), or by [Boruszewski's rooted six-set reduction](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search).

A star consists of the six edges from an exterior vertex to the core. If there are $`d`$ doubles on the core, exactly $`d`$ colours are absent. An old double can become a triple at only two exterior vertices, the mates of its two uncovered core vertices. Thus at least $`10-2d`$ stars give valid seven-sets. A valid star uses old single colours and absent colours, each at most once.

**No old double.** All valid stars attain the target, by the local check below.

**One old double.** At least eight stars are valid. Charge a slot $`(i,e)`$ if the edge to vertex $`i`$ repeats the colour of old edge $`e`$. Each listed slot can occur at most once among all ten stars. Charge one unit also if the absent colour goes unused. This happens in exactly four stars, since the six core vertices have distinct outside mates in that colour. Label the root 0 and encode an edge by the sum of its endpoint bits.

| Old double | Unit slots | Total budget | Minimum charge if all legal splits score at least 46 |
| --- | --- | ---: | ---: |
| (3,12) | (1,9), (3,48) | 6 | 1 |
| (6,24) | The sixteen slots below | 20 | 3 |

In the second row, charge a slot if the three vertices of $`\{i\}\cup e`$ are all in $`\{1,2,3,4\}`$ or if $`i`$ is 0 or 5 and $`e`$ contains the other one. There are eight slots of each kind after removing the two edges of the old double. [WildExtensions.lean](WildExtensions.lean) checks both minimum charges by testing all assignments respecting the matching constraints. At most six valid stars can miss the target, leaving at least two that attain it.

**Two old doubles.** Use the eleven [core representatives](extensions.md#two-old-doubles). Suppose there is no required start even after exchanging one ordinary core vertex. Choose six valid stars. Each absent colour occurs on at least two of them, since only four of the ten stars omit it.

Enumerate the stars with the two absent colours distinguished. Retain only those for which every legal split scores at least 46. For each pair of retained stars use the following tests.

1. Their colours at each core vertex must differ. A potential colour of the edge between their centres must be absent from both stars.
2. For each such colour, omit each of the five ordinary core vertices in turn. This gives five seven-sets, all retaining the root. Reject the colour if any of them avoids a triple and admits a score at most 45.
3. The list of possible colours on each joining edge must be nonempty. At any centre, two incident edges cannot both be forced to the same single colour.

The true joining colours would satisfy every test. This uses the pair compatibility idea from [Boruszewski's search for winning deletions of a rainbow six](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six). Here the root stays fixed, the core has two doubles, and we need only six valid stars. The two lower bounds on absent-colour uses and the forced-edge test are included in the search.

[The C++ checker](exchanges.cpp) finds no such six. In row order the numbers of retained stars are

```text
2098  3113  3429  2826  4460  2462  3854  2751  1850  820  4452
```

For reproducibility, the search sorts by decreasing number of absent colours used and visits increasing subsequences. It keeps only later stars compatible with every selected star. If $`r`$ places remain, a deficit greater than $`r`$ for either colour is impossible. If the next star uses $`b`$ absent colours, the remaining places together can supply at most $`rb`$ uses. Forced conflicts already present persist under further selections. Thus no realizable choice of six is skipped. This proves the local statement and hence the bound at 45.

## Completion tests on the ordinary edges

Here are sufficient conditions that can be checked without knowing which pairs of ordinary edges form each ordinary double. Assume the seven-set is valid and uses **all fifteen colours**. Exactly six colours double. On the six ordinary vertices let $`F`$ consist of the edges left after removing both edges of each ordinary double. This **retains** the ordinary edge of every root double. It has $`3+2h`$ edges.

| Root doubles $`h`$ | Shape of $`F`$ | Additional condition | Guaranteed legal score |
| ---: | --- | --- | ---: |
| 0 | Any three edges except a triangle | None | ≤42 |
| 1 | A triangle and a disjoint path of two edges | The forbidden split separates the two components | ≤40 |
| 1 | Two adjacent centres, each with two leaves | The forbidden split puts the centres together, or separates the two centres with their own leaves | ≤40 |
| 2 | A triangle and a four-cycle sharing just one vertex | None | ≤41 |

**Proof.** Encode the ordinary vertices by bits 0 through 5 for this table. In the complement of $`F`$, recursively pair the first remaining edge with each disjoint partner. Each such pairing represents a possible ordinary double. Its four endpoints meet both sides twice precisely when the other two vertices are separated. Count these crossings on all ten splits.

- For $`h=0`$ the four shapes are a three-edge star, a path of three edges, two adjacent edges plus an isolated edge, and a perfect matching. The 66, 77, 94 and 137 pairings respectively all admit $`j\le2`$. For a triangle, 24 of 66 local pairings have no such split. This last calculation concerns the local test only.
- For $`h=1`$ there are 24 and 16 pairings in the two rows. On the triangle and path label the triangle 0, 1, 2. On the second shape take centres 0 and 1 with leaves 2, 3 and 4, 5 respectively. Represent a forbidden split by its side containing 0. The allowed masks are 7 for the first row and 7, 11, 13, 19, 35 for the second. Every pairing admits $`j\le1`$ after removing the indicated split.
- For $`h=2`$ each of six pairings gives at least three splits with $`j\le1`$. The two root doubles can spoil at most two.

[WildCuts.lean](WildCuts.lean) checks these finite statements. By Boruszewski's [score-39 and score-40 tests](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md#which-starts-of-score-40-finish), a legal score at most 39 suffices, as does score 40 with $`h=1`$. His [score-41 result](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity41.md) applies to $`(h,j)=(2,1)`$ and his [score-42 result](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity42.md) to $`(0,2)`$. In the last two cases the six ordinary vertices may need a different split. Hence **any row suffices for ten wild edges** at order 15. These cited results rest on his written arguments and on Lean certificates checked with the native evaluator. They are not replayed here.

As a check, [Boruszewski's example](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/score40-trap.json) realizes all three score thresholds using its original point labels. For each listed set the Python replay tests all legal splits and all 280 partitions of the other nine points. The last column counts successes over those splits.

| Root | Ordinary vertices | Best legal score | Successful partitions |
| ---: | --- | ---: | ---: |
| 12 | 3, 4, 7, 8, 9, 15 | 40 | 399 |
| 14 | 4, 6, 7, 8, 12, 15 | 41 | 317 |
| 8 | 3, 4, 6, 12, 14, 15 | 42 | 402 |

## Replay and scope

Run from the repository root with Python 3.10 or later, a C++17 compiler and the [pinned Lean environment](extensions.md#verification-and-scope).

```sh
dir=research/wild-number-complete-graphs
python3 "$dir/extensions.py"
work=$(mktemp -d)
c++ -std=c++17 -O3 "$dir/exchanges.cpp" -o "$work/exchanges"
"$work/exchanges"
cd lean
lake env bash ../research/wild-number-complete-graphs/verify_extensions.sh
```

The Python and Lean checks recover the counts of all 32,115 labelled stars independently of the C++ program. The Lean packing counts one assignment without blanks once, and every assignment with one or two blanks twice to label the absent colours. Lean also checks the two one-double price inequalities, the zero-double case, the two-use and forced-edge implications and the small pairing tables. The pair search is a C++ computation. The graph interpretation, the reduction to the search and the use of the cited completion theorems are written arguments. This is partial Lean verification.

I checked the original paper, [the existing campaign](README.md), Boruszewski's endgame and rooted searches, and current upstream branches and pull requests on 24 December 2026. I found the previous guarantee of five starts at 46 in [#2864](https://github.com/1337isnot1337/solved-conjectures/pull/2864). I found no earlier universal 45 bound or these sufficient conditions on the leftover edges. No independent mathematical review is claimed.
