# Score at most 43 at a prescribed root

**Partial result for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** Fix a one-factorization of $`K_{16}`$ and any root. There are six ordinary vertices such that no colour occurs three times on the seven vertices and some legal split of the six has score at most **43**.

The [previous bound of 44](exchanges44.md) uses pairs of exterior vertices. Here we test triangles of exterior vertices and rule out six-vertex cores in a fixed order. The proof keeps the root throughout. It gives no guarantee on how many other vertices of an initial core the witness retains.

We use the [order-15 reduction](README.md) of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) and [Krystian Boruszewski's endgame](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md). The [examples and completion tests](completion.md) include a trapped split at score 43. The unrestricted order-15 question remains open.

## Reducing a counterexample to one of fourteen rows

Suppose every seven-set through this root has a tripled colour or misses the target. On a seven-set without triples, a colour repeated twice is a double. A split partitions the six ordinary vertices into two triples. Each double meeting the root rules out the split putting its other three vertices together. For each remaining split, count the doubles meeting the root ($`h`$) and ordinary doubles meeting both triples twice ($`j`$). Missing the target means $`36+h+3j\ge44`$ for each such split. A score of 43 requires $`(h,j)=(1,2)`$ or $`(4,1)`$.

Take a **core** consisting of the root and five ordinary vertices, with no triple and $`d\le 2`$ doubles. Existence follows from [Boruszewski's rooted searches](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md) or from the [weighted count](extensions.md#getting-enough-five-sets) based on Cinna Davis's [rooted profiles](rooted-starts.md). Use the eleven [two-double rows](extensions.md#two-old-doubles), followed in the numbering by the one-double types meeting and missing the root (12 and 13) and the rainbow type (14). **Choose the earliest occurring row in the order of the table below.** No other core through the prescribed root can be in an earlier row.

An exterior vertex gives a star of six edges to the core. Call it valid if adding it does not triple a colour. Each doubled colour can invalidate at most two exterior vertices, the mates of its two uncovered core vertices. Choose $`10-2d`$ valid stars. They are distinct because their colours at any fixed core vertex are distinct. We will show that no such choice survives the following tests.

### Individual stars and pairs

The fifteen core edges leave $`d`$ colours absent. Enumerate all assignments to one star of six distinct single or absent colours, each free at its core endpoint. Keep it only if the resulting seven-set misses the target. Replacing any one ordinary core vertex by the centre of this star must avoid all earlier rows.

Two selected stars must differ at each core vertex. For their joining edge, try every colour absent from both stars. Delete each of the five ordinary core vertices in turn. Reject a joining colour if any resulting seven-set attains the target. When $`d=2`$, also delete each pair of ordinary core vertices in turn. Reject a joining colour if any resulting six-set is in an earlier row. Write $`M_{uv}`$ for the remaining list on the joining edge $`uv`$.

### Capacities and triangles

For any $`k`$ chosen stars and each colour $`c`$, let $`e_c`$ count its core edges, $`s_c`$ the stars using it and $`p_c`$ the joining lists containing it. These counts give the [matching bound](exchanges44.md#the-local-test)

```math
e_c+s_c+p_c\ge k-2.
```

Indeed at most $`10-k`$ edges of its perfect matching can meet an outside vertex. The left side bounds the number of internal edges from above. At equality **every joining edge listing the colour must use it**. Reject conflicting demands, and remove a forced colour from the other lists at either endpoint. No list may be empty, and at most two lists at a centre can be confined to colours 0 and 1. For $`k>6`$ it is enough for this test to retain only the weaker lower bound four.

For the two-double rows we test any three centres together. Their three joining edges need distinct colours from their current lists. These joins must supply every colour still missing from the core and the three stars, by the matching bound at $`k=3`$. For every such assignment consider all ten choices of the root and three ordinary core vertices. Adjoining the three centres gives ten seven-sets. Discard the assignment if any one attains the target.

The actual joining colours pass this triangle test. Thus an empty assignment set is impossible. We can also shrink each of the three lists to the colours used there by some surviving assignment. For speed the checker makes this reduction only when the product of the list sizes is at most 20. Otherwise it stops at the first surviving assignment and leaves all three lists unchanged. At every stage all actual joining colours remain in the lists.

### Exhaustion

Each absent colour is used on exactly six of the ten stars, so at least $`6-2d`$ of the chosen stars must use it. The [C++ checker](exchanges43.cpp) orders stars by decreasing number of absent colours used. It enumerates increasing subsequences. After each choice it intersects the remaining candidates with the later stars having a nonempty joining list to the new one. It tracks both outstanding absent-colour demands. A demand greater than the remaining places is impossible, and if each later star can supply at most one use then the sum of the demands cannot exceed the places.

Within each group the order uses the degree of the star, then the least star in its orbit, then the star itself. Compute degrees in the induced graph on stars using at least one absent colour and set the degree to zero elsewhere. Adjacency here uses the pair score test before checking the replacements of two vertices. The permutations fix the root and preserve the doubled pairs as a collection. They act on core colours by their edges, and the absent colours can be permuted freely. The number of absent colours used, this degree and the orbit minimum are all invariant under these permutations. Consequently the lexicographically first image of any realizable sequence, sorted again after applying a permutation, starts with an orbit minimum. The checker may restrict the first choice to those minima.

For a fixed first pair, possible third members are visited in reverse order. A star rejected by the three-star tests cannot occur later with that pair either. The three lists obtained for a surviving choice also apply when the star occurs later. The checker caches those lists just for the current pair. A failure of the ordering or demand tests alone never causes a star to be removed from later positions.

| Row | Stars | Retained | Pairs |
| ---: | ---: | ---: | ---: |
| 14 | 7,680 | 7,680 | 2,817,300 |
| 12 | 14,822 | 14,766 | 27,016,714 |
| 13 | 16,844 | 15,364 | 24,517,984 |
| 10 | 7,216 | 6,504 | 5,502,960 |
| 9 | 15,000 | 13,932 | 29,399,272 |
| 1 | 20,020 | 18,728 | 53,589,948 |
| 6 | 18,514 | 16,196 | 40,486,250 |
| 8 | 19,584 | 16,140 | 40,511,610 |
| 11 | 31,408 | 19,536 | 48,632,274 |
| 5 | 26,623 | 17,141 | 45,179,811 |
| 7 | 26,893 | 18,647 | 57,104,655 |
| 4 | 23,462 | 16,120 | 43,320,525 |
| 2 | 23,997 | 14,629 | 35,823,820 |
| 3 | 25,593 | 14,061 | 32,502,939 |

The star column counts all labelled valid stars missing the target before any replacement. The next column applies the one-vertex replacements. The final column counts unordered pairs with nonempty lists after all pair tests. No row has a surviving selection of the required size. This contradicts the existence of the earliest core in a counterexample and proves the bound.

## Replay and verification scope

Run from the repository root with a C++20 compiler.

```sh
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native "$dir/exchanges43.cpp" -o "$work/exchanges43"
"$work/exchanges43"
```

An optional argument from 1 to 14 replays just that row, taking the earlier exclusions in table order as hypotheses. For a full check run every row. Each row is deterministic and uses one thread. In a local replay the elapsed times of the fourteen separate rows summed to about 28 minutes. Peak memory for one row was under 450 MiB.

The checker labels edges by the two endpoint bits, and generates all permutations of the five ordinary core vertices. It checks that exactly $`1+45+765`$ labelled patterns occur, with each assigned to one row. It uses the [packed score calculation](exchanges44.md#replay) with 24 added to each six-bit field. This detects $`h+3j\ge 8`$ with no carry. In the triangle test the first 18 edges are shared by all assignments. A tripled colour blocks all splits. Otherwise each joining edge can only leave the scores unchanged, make a double or triple a colour. The three colours are distinct, so their contributions can be added independently. The pair tests are cross-checked on a deterministic sample by direct split enumeration and direct classification of the replaced cores.

[Wild43.lean](Wild43.lean) reuses [WildExtensions.lean](WildExtensions.lean) to check the first star column independently by kernel reduction. It marks a legal split as missing the target exactly when $`j\ge3`$, or $`j\ge2`$ and $`h\ge2`$, or $`j\ge1`$ and $`h\ge5`$. Here $`h\le6`$. Use the [pinned Lean environment](extensions.md#verification-and-scope).

```sh
cp "$dir/WildExtensions.lean" "$dir/Wild43.lean" "$work/"
toolchain=$(cat lean/lean-toolchain)
cd "$work"
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD"
for m in WildExtensions Wild43; do
    elan run "$toolchain" lean -j1 -s64000 -M4300 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
elan run "$toolchain" leanchecker -v Wild43
```

The graph interpretation, replacement argument and reduction to the finite tests are written arguments. The search on pairs and triangles is checked in C++. The Lean checks concern individual stars. I compared the statement with [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155), the earlier start results through [#2961](https://github.com/1337isnot1337/solved-conjectures/pull/2961), Boruszewski's rooted and endgame results, the source paper and related repository searches on 26 December 2026. I found no prior prescribed-root guarantee at score 43 in these sources. No independent mathematical review is claimed.
