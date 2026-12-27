# Seven colours across two teams

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** Suppose a one-factorization of $`K_{16}`$ has a split into two teams of eight with at least **seven colours running entirely across**. Then after deleting **any prescribed point** the resulting colouring of $`K_{15}`$ admits ten wild edges. If exactly four colours mix internal edges and crossing edges, the proof gives at least **44 distinct winning partitions** for each deletion. This does not settle the unrestricted order-15 question in [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6).

Call a mixed colour exceptional. A partition of the fifteen remaining points into five unordered triples is winning if adding a tree on each triple connects every surviving colour class. The five trees use ten edges in all.

## Earlier results and the new case

[Krystian Boruszewski (NOELOO6)](https://doi.org/10.5281/zenodo.24764105) gave the [two-team layouts and their counts](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/Teams.lean), the [two-exception argument](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/trade.md) and the [prescribed-deletion result for up to three exceptions](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/three-exceptions/README.md#what-if-the-deleted-point-is-chosen-in-advance). His last argument already counts overlapping failures. It exposes the exceptional colours and bounds the remaining losses on the layouts that survive them. His [checker for prescribed deletions](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/three-exceptions/EveryDeletion.lean) covers the 212,976 case-and-root choices described there. We use his result as stated. The replay below covers the new computation only.

Here and in [the six-internal case](six-inside.md), we treat two patterns with **four** exceptional colours. We first choose a quartet that allows us to expose one entirely crossing colour. We then bound the additional losses of every other matching using its incidences on the quartet. The partition criterion is Boruszewski’s [two-block cut argument](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md#why-it-works), also given [in this project](README.md#the-test). Clear1nsight used OpenAI Codex for the two quartet constructions, the overlap bounds, the C++ checker, the Lean reductions and their verification.

## Choosing the first triple

Remove seven entirely crossing colours. Exactly eight crossing edges remain, one at each point. A perfect matching with $`r`$ edges inside one team has $`8-2r`$ crossing edges, so each exceptional colour uses at least two. There are at most four exceptions. If there are at most three, the prior theorem applies. Otherwise each exception crosses twice and has three edges inside each team. The other four colours are entirely internal.

Call the team containing the prescribed root $`z`$ red and the other team blue. Let $`f`$ send each red point to its remaining blue neighbour after removing the seven crossing colours. Label each point by the exceptional colour on this remaining crossing edge. Each label occurs twice on each team.

Let $`b=f(z)`$. Among the three red exceptional neighbours of $`z`$ choose $`a`$ whose label differs from that of $`z`$. At most one of the three has the label of $`z`$, so at least two choices work. Write $`Z,A`$ for the labels of $`z,a`$ and $`E`$ for the colour of $`za`$. These three colours are distinct, since $`Z,A`$ already occur on crossing edges at the endpoints of $`za`$. Name the fourth exception $`D`$.

Five blue points remain after removing the two labelled $`Z`$ and the point $`f(a)`$ labelled $`A`$. Discard the at most three exceptional blue neighbours of $`b`$ and the at most one point whose edge to $`z`$ has the colour of $`ab`$. Choose a remaining point $`c`$.

The quartet $`zabc`$ cannot be closed in any colour. Indeed $`za`$ is exceptional and $`bc`$ entirely internal in its colour. The edge $`zb`$ is exceptional while $`ac`$ has a crossing colour since $`c`$ differs from $`f(a)`$. Finally the colours of $`zc`$ and $`ab`$ differ by choice. Thus its six edges have distinct colours. The crossing colours represented there are those of $`ab,ac,zc`$.

## Charging only new failures

Use the singleton $`z`$ and the triple $`abc`$. Pair the six remaining red points in any way, add distinct blue points to these three pairs, and group the other three blue points together. There are $`5\cdot3=15`$ pairings, by matching the least remaining red point at each step. Assigning three distinct blue points to their pairs gives $`15\cdot6\cdot5\cdot4=1800`$ layouts. A colour spoils a layout if it pairs the union of two blocks internally. With no such union, two tree edges per triple suffice by the [closed-pair reduction](README.md#the-test).

Expose first the crossing colour $`F`$ of $`ab`$. It spoils 300 layouts. For every other colour count only those of its spoiled layouts that survive $`F`$. This gives the following maxima over perfect matchings avoiding the edges of $`F`$. Here $`r`$ counts edges inside red, $`q`$ is the set of quartet points paired within the quartet, and $`s`$ is the set of quartet points matched across teams. Encode sets by adding $`1,2,4,8`$ for $`z,a,b,c`$ respectively.

| Colour | $`r`$ | $`q`$ | $`s`$ | Maximum new failures |
| --- | ---: | ---: | ---: | ---: |
| Internal without $`bc`$ | 4 | 0 | 0 | 88 |
| Internal with $`bc`$ | 4 | 12 | 0 | 180 |
| Crossing without a quartet edge | 0 | 0 | 15 | 60 |
| Crossing with $`zc`$ | 0 | 9 | 15 | 0 |
| Crossing with $`ac`$ | 0 | 10 | 15 | 300 |
| $`Z`$ | 3 | 5 | 5 | 88 |
| $`E`$ | 3 | 3 | 0 or 8 | 88 |
| $`A`$ | 3 | 0 | 2 or 10 | 150 or 88 |
| $`D`$ | 3 | 0 | 0 or 8 | 168 or 128 |

For example, $`A`$ crosses at $`a`$ and possibly at $`c`$, but cannot use $`ac`$ since $`c\ne f(a)`$. Only $`E,Z`$ use quartet edges among the exceptions. Thus at most

```math
300+(3\cdot88+180)+(4\cdot60+0+300)+(88+88+150+168)=1778
```

layouts are lost. Choose 22 surviving layouts for each of at least two choices of $`a`$. They are distinct because $`abc`$ is the unique triple with exactly one red point.

## Replay

The [C++20 checker](two-teams.cpp) labels $`z,a,b,c`$ by $`0,1,2,3`$ and the remaining red and blue points by $`4,\ldots,9`$ and $`10,\ldots,15`$. Relabel within these last two groups to give $`F`$ the edges $`ab,0\text{-}10,4\text{-}3`$ and $`i\text{-}(i+6)`$ for $`5\le i\le 9`$. This is possible because $`F`$ runs across and uses only $`ab`$ within the quartet.

For every union of two blocks the program records the layouts containing it. The lost layouts of a matching are obtained by taking these lists over all unions of two matching edges containing the root and three matching edges avoiding it. Pairing the least unused point with each available partner outside $`F`$ enumerates all 1,190,672 perfect matchings disjoint from $`F`$. The program removes layouts already lost to $`F`$ and checks each table maximum, separating the alternatives for $`s`$. It also checks the additional rows in [the six-internal case](six-inside.md). The output columns are $`r,q,s`$, the number of matchings of that type and the maximum additional loss. Run this from the repository root for the finite computation alone.

```sh
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 "$dir/two-teams.cpp" -o "$work/two-teams"
"$work/two-teams"
```

As a cross-check, a separate Codex implementation generated all 2,027,025 perfect matchings before removing those sharing an edge with the exposed colour. It assigned ordered red pairs to three blue points in increasing order and tested connectivity on the six contracted blocks. It recovered the 1,500 layouts surviving the exposed colour and all 23 row counts and maxima.

## What Lean checks

[The partition proof](WildTeamsPartition.lean) builds two edges per triple and checks the [original cut definition](WildSix.lean) of a win. A cut missing the tree edges respects whole triples. If it also misses a colour, take the side avoiding the mate of the root. This side is closed and has even size, so it contains two or four triples. With four triples its complement is a closed pair consisting of the root and the remaining triple. Either possibility contradicts survival.

[The team counts](WildTeamsCounts.lean) give the two possible patterns under the separate hypotheses of these notes. The [anchor proof](WildTeamsAnchor.lean) selects two distinct red choices. The [single-type charges](WildTeamsPure.lean) and [mixed-colour estimates](WildTeamsSeven.lean) prove that at least 22 layouts survive each choice. The two families are disjoint since the triples containing $`b`$ have different red points.

There are two external inputs.

* [`TeamTables 6`](WildTeamsTable.lean) is the overlap calculation for the pattern with **six red endpoints of internal edges** per mixed colour. For each eligible quartet it supplies 1,800 distinct layouts of the specified form, exactly 300 losses to the exposed colour and an upper bound on every additional loss. The table leaves unlisted rows at the trivial bound of 1,800. [`seven_across_layouts`](WildTeamsSeven.lean) uses this input to obtain 44 partitions per root in the four-exception case.
* [`FewMixedWins`](WildTeamsSeven.lean) is Boruszewski’s earlier result with at most three exceptions. The [prescribed-deletion theorem](WildTeamsSeven.lean) uses both inputs.

[The verification script](verify_teams.sh) covers both notes. It runs the C++ checker, compares all 23 reported maxima with the Lean table, checks five explicit statements, audits the axioms of all 54 public theorems in eleven new modules and runs kernel replay including fourteen supporting modules. The Lean checks verify the stated implications. The C++ enumeration and its correspondence with the table hypotheses remain a computer-assisted written argument.

Run from the repository root with the pinned Lean dependencies built and a C++20 compiler available.

```sh
cd lean
lake env bash ../research/wild-number-complete-graphs/verify_teams.sh
```
