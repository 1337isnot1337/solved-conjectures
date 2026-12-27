# Score at most 44 at any prescribed root

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In every one-factorization of $`K_{16}`$, for every prescribed root, there is a seven-set containing the root with no tripled colour and a legal split of score at most **44**. The [order-15 reduction](README.md) and [Boruszewski's endgame](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md) motivate the score. The theorem gives a start. Completion on the other nine vertices remains open in general.

We strengthen the [score-45 exchange argument](exchanges.md) of [#2868](https://github.com/1337isnot1337/solved-conjectures/pull/2868). Fix a core consisting of the root and five ordinary vertices. Suppose no colour occurs three times there and $`d\le 2`$ colours occur twice. Call an exterior vertex valid when adding it to the core gives no tripled colour. **For any six valid exterior vertices**, one can reach score at most 44 using the root, at least four ordinary core vertices and either one or two of those six exterior vertices.

Such a core exists by the [weighted count](extensions.md#getting-enough-five-sets). Each doubled colour can invalidate at most two exterior vertices, the mates of its two uncovered core vertices. Thus at least $`10-2d\ge 6`$ exterior vertices are valid. This proves the global claim from the local one.

More precisely, $`t`$ valid exterior vertices give at least $`t-5`$ distinct six-sets attaining 44 or better by this argument. Choose one exterior vertex from each such six-set. If six valid vertices were unchosen, applying the local result to those six would give a contradiction. In particular a rainbow core gives at least five such six-sets and a core with one double gives at least three.

## The local test

Label the root 0 and the remaining core vertices 1 through 5. There are fifteen core edges and fifteen colours, so $`d`$ colours are absent. Use the [eleven representatives](extensions.md#two-old-doubles) for $`d=2`$, the two one-double representatives according to whether the double meets the root, and the rainbow core. The doubled colours are labelled first, then the singles, then the absent colours.

Suppose a choice of six valid vertices fails. As in the [pair test at 45](exchanges.md#exchanging-a-vertex-of-the-core), enumerate the stars of six edges joining an exterior vertex to the core. They must use six distinct single or absent colours, each free at its core endpoint. Keep only stars that miss the target. To test a seven-set, first discard it if a colour triples. Each double meeting the root forbids the split putting its other three endpoints together. With $`h`$ such doubles and $`j`$ other doubles meeting each side twice, we need a remaining split satisfying $`h+3j\le 8`$.

For two stars, require distinct colours at each common core vertex. On the joining edge between their centres, try every colour absent from both stars. For each such colour delete each of the five ordinary core vertices in turn. Reject that colour if any resulting seven-set attains the target. Write $`M_{uv}`$ for the remaining list. The actual joining colour must belong to it.

We impose the first two tests on each selection of $`k\le6`$ stars. The third applies to the full six.

1. All lists are nonempty. At a centre, singleton lists must force distinct colours. At most two incident lists can be subsets of $`\{0,1\}`$, since the incident edges have distinct colours.
2. For each colour $`c`$, let $`e_c`$ be its number of core edges, $`s_c`$ the number of selected stars using it, and $`p_c`$ the number of selected pairs with $`c\in M_{uv}`$. Then
   $`e_c+s_c+p_c\ge k-2`$.
   Indeed, at most $`10-k`$ edges of the perfect matching can meet a vertex outside these $`6+k`$ vertices. At least $`8-(10-k)=k-2`$ lie inside. The left hand side is an upper bound for their number, since each list credits every possible colour.
3. Each absent core colour must occur in at least two of the final six stars. Its six mates at the core are distinct exterior vertices, so only four of the ten exterior vertices omit it.

The [C++17 checker](exchanges44.cpp) finds no six passing these tests. In particular the restrictions on pairs use only seven-sets retaining four of the five ordinary core vertices.

## Replay

From the repository root run

```sh
work=$(mktemp -d)
c++ -std=c++17 -O3 research/wild-number-complete-graphs/exchanges44.cpp -o "$work/exchanges44"
"$work/exchanges44"
```

The checker orders the stars by use of the absent colours, both first, then 13 alone, then 14 alone, then neither. In the one-double case only 14 is absent. It enumerates increasing subsequences, intersecting the later compatible neighbours of each chosen star. It stops a branch if a still-needed colour cannot appear later, if its deficit exceeds the remaining places, or if each remaining star can supply at most one use and the total deficit exceeds the places. Every realizable selection meets the first two tests on every prefix and the third on the full selection, so these exclusions are exhaustive.

| Row | Retained stars | Pairs with nonempty lists | Prefixes of length five visited |
| ---: | ---: | ---: | ---: |
| 1 | 5,544 | 3,531,524 | 64 |
| 2 | 7,438 | 6,206,099 | 688 |
| 3 | 8,184 | 8,060,905 | 1,223 |
| 4 | 6,944 | 5,554,493 | 364 |
| 5 | 12,182 | 14,316,431 | 44,751 |
| 6 | 7,340 | 5,817,946 | 2,991 |
| 7 | 8,870 | 9,335,048 | 2,481 |
| 8 | 8,165 | 7,297,678 | 14,061 |
| 9 | 6,006 | 3,833,949 | 68 |
| 10 | 3,412 | 953,384 | 0 |
| 11 | 15,801 | 21,627,237 | 172,361 |
| One root double | 5,480 | 2,849,698 | 196 |
| One ordinary double | 6,104 | 2,627,180 | 1,526 |
| Rainbow | 360 | 9,480 | 0 |

For the pair test the checker packs the ten split scores $`h+3j`$ into six-bit fields, with separate bits for forbidden splits. There are at most ten doubles, so each score is at most 30. Adding 23 to each field never carries and sets its high bit precisely when the score is at least 9. A triple blocks all splits. The checker first scores the graph without the joining edge. Adding that edge can only introduce a double or triple or leave the scores unchanged. The direct split loop checks all individual stars and cross-checks a deterministic sample of pair lists. The program asserts every count in the table and the absence of a compatible six in each row. Together the fourteen rows have 101,830 stars. Of 456,789,994 pairs, 92,021,052 have a nonempty list.

[WildExtensions.lean](WildExtensions.lean) checks all fourteen star counts by kernel reduction. As an independent check, [extensions.py](extensions.py) uses individual assignments and explicitly rescales the counts for the two labelled absent colours. [WildCount.lean](WildCount.lean) proves the matching capacity bound from an injective mate map, the palette bound at a vertex and the counting argument for distinct starts under the local hypothesis. Run both with the [existing verification commands](extensions.md#verification-and-scope). The search for compatible stars at 44 is a C++ computation. The [Lean pair search](exchanges.md#what-lean-verifies-about-the-six-star-search) concerns the earlier threshold 45.

This is a partial result on [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). It uses Cinna Davis's [rooted profiles](rooted-starts.md), Krystian Boruszewski's [rooted searches](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search) and the [earlier extension bounds](extensions.md). I checked these sources, the paper, the upstream branches and related pull requests on 26 December 2026. I found no prior prescribed-root bound of 44 or proof of the two starts at 45. No independent mathematical review is claimed.
