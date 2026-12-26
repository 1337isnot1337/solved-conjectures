# Completing a fixed split by counting marked pairs

**Partial result for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** At any legal start with at most 45 distinct blocked triples, two tests below guarantee completion **without changing either starting triple**. The first uses just 36 pair counts. The [score bound](exchanges44.md) supplies a start with at most 44 marks at every prescribed root. It remains open whether every colouring has a start passing one of the tests.

## The tests

Use the [five-triple reduction](README.md) and [Krystian Boruszewski's nine-point endgame](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md). A legal start fixes a root $`z`$ and disjoint triples $`A,B`$ on a seven-set with no colour occurring three times and neither $`zA`$ nor $`zB`$ closed. Concatenation denotes union. Write $`W`$ for the other nine points. **Mark** a triple $`T`$ of $`W`$ when at least one of $`zT, AT, BT, W\setminus T`$ is closed in some colour. Keep each marked triple only once. The number $`b`$ of distinct marks is at most the score $`36+h+3j`$. The tests also apply when repetitions at a higher score bring $`b`$ down to 45.

For each point $`x`$ and each pair $`e`$ in $`W`$, let $`d_x,d_e`$ count marks containing it. Define

```math
D=\max_x d_x,\qquad Q=\max_{|S|=4}\sum_{e\subset S,\ |e|=2}d_e.
```

Each mark meeting $`S`$ in zero or one point adds zero to this sum, in two points adds one, and in three adds three. The pair counts recover $`2d_x=\sum_{e\ni x}d_e`$ and $`3b=\sum_e d_e`$. For the second test let $`P`$ be the largest number of marks meeting any five-set oddly, and $`Y`$ the largest number contained in any seven-set. Equivalently, $`P`$ counts even intersections with a complementary four-set, maximised over that set. Also $`Y=\max_{x\ne y}(b-d_x-d_y+d_{\{x,y\}})`$.

**Theorem.** Any row of the following table guarantees a partition of $`W`$ into three unmarked triples. Consequently the two fixed triples extend to ten wild edges.

| Maximum $`b`$ | Maximum $`D`$ | Maximum $`Q`$ | Maximum $`P`$ | Maximum $`Y`$ |
| ---: | ---: | ---: | ---: | ---: |
| 44 | 27 | 29 | unrestricted | unrestricted |
| 45 | 27 | 28 | unrestricted | unrestricted |
| 45 | 21 | 34 | 30 | 34 |

The first two rows together are the pair test. The last row is the second test. In any row, if the bounds still hold after increasing $`b,D,P,Y`$ by $`k`$ and $`Q`$ by $`3k`$, then **at least $`k+1`$ partitions** succeed, for every nonnegative integer $`k`$.

## Proof

A blocker meets all 280 partitions of nine points into three triples. Any failed start has a blocker as its marked family. Conversely an unmarked partition excludes every remaining closed pair of blocks, since each pair of new triples is the complement in $`W`$ of the third one. The fixed pair $`AB`$ cannot be closed in a legal start. The [graph argument](README.md#the-test) now gives the wild edges.

It suffices to check inclusion-minimal blockers. All the statistics in the table are monotone under adding marks. The following exhaustion uses Boruszewski's [maximum-degree pivot and vertex-cover method](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/blocker-catalog.md). His pair moments and [catalogue through size 43](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md#how-the-nine-point-catalogue-was-checked) are related tests. Here we maximise a sum on **six pairs from the same four points** and check through size 45 directly.

1. Fix a point $`v`$ of maximum degree $`d`$. Record a graph on the remaining eight points by joining $`x,y`$ exactly when $`vxy`$ is marked. It has $`d`$ edges. Every triple belongs to ten partitions, so $`b\ge28`$. Also $`3b=\sum_x d_x\le9d`$, hence $`d\ge10`$.
2. Order the eight points by nonincreasing graph degree. At point $`i`$, choose every subset of the later points as its later neighbours. This fixes its degree. Discard an increase in degree. Among relabellings preserving the degree sequence retain the lexicographically largest lower triangle, read by rows. To compare with any such permutation, the checker extends a tied prefix by every unused vertex of the required degree. The first unequal entry decides, so a largest representative survives.
3. Form a graph on the 56 triples avoiding $`v`$. Two are adjacent when disjoint and the two points left over among the eight are a nonedge of the first graph. The corresponding partition has an unmarked triple through $`v`$. Hence the other marks must form a vertex cover, and every such cover gives a blocker with the prescribed first graph. At most $`\min(45,3d)-d`$ triples may be selected, and at most $`d-\deg(x)`$ of them can contain $`x`$.
4. In the residual graph choose a vertex of maximum positive degree. Select it, or exclude it and select every remaining neighbour. Delete decided vertices. Prune when any point exceeds its capacity or a greedy matching has more edges than the remaining budget. Each matching edge requires a different selected endpoint. When no edges remain the current set is a cover. Along the branch consistent with any minimal blocker there can be no further marks, since they could be removed while keeping a cover.

[The C++20 checker](completion.cpp) generates 568,540 degree-ordered graphs with at least ten edges, retaining 11,508 representatives. The cover search visits 2,183,715 nodes and checks 176,849 leaves, including 30,046, 49,797 and 83,732 of sizes 43, 44 and 45 respectively. These counts include repetitions and nonminimal families. At every leaf the checker tests all 280 partitions, recomputes $`D`$, and checks that all three rows fail. Thus no minimal blocker satisfies a row.

For the quantitative claim, suppose at most $`k`$ partitions succeed. Add one mark from each such partition. This gives a blocker. Each addition increases $`b,D,P,Y`$ by at most one and $`Q`$ by at most three. The blocker would still satisfy the row, which is impossible.

**Sharpness for abstract marked families.** All 28 triples through a point give $`D=28,Q=24`$. All 35 triples on seven points give $`D=15,Q=30`$. Both are blockers. [WildCompletion.lean](WildCompletion.lean) checks a blocker of size 45 with $`D=19,Q=29`$ by testing that every two disjoint unmarked triples have marked complement. Thus the change at 45 in the pair test is necessary. The C++ checker also requires a blocker witnessing each of the four individual limits $`D,Q,P,Y`$ in the last row when relaxed by one with the others fixed. These examples establish sharpness in the nine-point problem alone. They need not be mark sets of one-factorizations.

## Examples

[The Python check](completion.py) takes the cyclic colouring and [Boruszewski's score-40 example](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/score40-trap.json) from [anchor.py](anchor.py). It validates both one-factorizations, fixes root 0, and tests every legal unordered starting pair at each displayed score. It computes marks from the four closed-set tests and checks the score with multiplicities. The second test passes for every row's full set of starts. The last two columns sum the margin guarantee from the second test and the direct count over all 280 partitions for each start. A full layout may have several starts.

| Colouring | Score | Starts | Pass pair test | Guaranteed completions | Actual completions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Cyclic | 43 | 2,040 | 2,040 | 7,080 | 84,240 |
| Cyclic | 44 | 1,140 | 1,140 | 4,020 | 52,080 |
| Cyclic | 45 | 960 | 840 | 3,000 | 34,920 |
| Score-40 example | 43 | 1,638 | 1,633 | 6,338 | 84,737 |
| Score-40 example | 44 | 1,538 | 1,528 | 5,788 | 76,109 |
| Score-40 example | 45 | 1,661 | 1,645 | 6,080 | 77,824 |

For comparison the original trapped split $`\{1,2,3\},\{4,5,6\}`$ of the second example has $`(b,D,Q,P,Y)=(38,28,31,22,22)`$ and no successful completion. Neither test passes there.

## Trapped splits at all three scores

The score alone cannot certify the prescribed split at **any** of 43, 44 and 45. Start afresh in each row from [Boruszewski's score-40 example](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/score40-trap.json), with colours numbered from 1 as in [anchor.py](anchor.py). Read a move $`(c,d,v)`$ as exchanging colours $`c,d`$ on the alternating cycle through vertex $`v`$ in their current union. This leaves a perfect matching of each colour. Apply the moves from left to right.

| Score | $`(h,j)`$ | $`b`$ | Moves | Completions after regrouping |
| ---: | --- | ---: | --- | ---: |
| 43 | (4,1) | 41 | (3,11,0), (5,11,0) | 49 |
| 44 | (5,1) | 41 | (2,3,1), (2,7,0), (2,5,0), (2,11,0), (7,8,1) | 44 |
| 45 | (3,2) | 40 | (2,3,1), (2,7,0), (7,9,0), (3,7,0), (2,15,1) | 46 |

In each case fix root 0 and the legal split $`\{1,2,3\},\{4,5,6\}`$. **All 28 exterior triples containing vertex 15 are marked.** Every partition needs one such triple, so no partition completes this split. The same seven-set works after exchanging 3 and 4. For example, the following five triples work in all three colourings.

```math
\{1,2,4\},\quad\{3,5,6\},\quad\{7,8,9\},\quad\{10,12,13\},\quad\{11,14,15\}.
```

[WildTraps.lean](WildTraps.lean) records each switched cycle by the bit mask of its vertices. For each resulting colouring the kernel checks that all 120 edges occur in fifteen perfect matchings, that the original split is legal with the stated score, that all 28 triples are marked, and that no pair of blocks in the displayed regrouping with the singleton root is closed. The [Python replay](completion.py) reconstructs the cycles from the starting vertices and counts completions among all 280 partitions before and after the exchange. The graph conclusion uses the same written cut reduction as above.

## Replay

Run from the repository root with Python 3.10 or later, a C++20 compiler and the [pinned Lean environment](extensions.md#verification-and-scope).

```sh
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 "$dir/completion.cpp" -o "$work/completion"
"$work/completion"
python3 "$dir/completion.py"
cd lean
lake env bash "../$dir/verify_extensions.sh"
```

Lean checks the two cover branches, the matching lower bound, the quantitative implication given a blocker exclusion, the size-45 witness and the three trapped splits. The exhaustive exclusions are C++ computations. The reduction and search coverage are written arguments. This is partial Lean verification.
