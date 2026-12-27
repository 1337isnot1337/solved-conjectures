# Finishing a prescribed split at score 43 from its 21 edges

**Partial result for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** Five count profiles at score 43 guarantee a completion of the **given** split, independently of the colours outside the seven points. At scores 43–45 a wider test forces a specific obstruction on the nine remaining points if completion fails.

## The inside-edge test

Use the [order-15 reduction](README.md). In a one-factorization of $`K_{16}`$ fix a root $`z`$ and disjoint ordinary triples $`A,B`$. Assume the start is legal. No colour occurs three times on the seven points, and neither $`zA`$ nor $`zB`$ is closed in a colour, where juxtaposition denotes union. A double is a colour occurring twice among the 21 edges.

- Let $`h`$ count doubles meeting the root. Of these, let $`y`$ count those whose ordinary edge lies within a triple. This is necessarily the triple opposite the root's mate.
- Among the other doubles let $`j`$ count those with two endpoints on each side and $`k`$ those with three on one side and one on the other.
- Let $`x`$ count colours absent from the seven points. Then $`h+j+k=6+x`$ by counting the 21 edges in fifteen colours. The [score](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md) is $`s=36+h+3j`$.

**Theorem.** Either row guarantees a completion to ten wild edges keeping $`A,B`$ unchanged.

| $`s`$ | $`h`$ | $`j`$ | $`k`$ | $`x`$ | $`y`$ | Count profiles up to exchange |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 43 | 1 | 2 | 5 | 2 | 1 | 1 |
| 43 | 4 | 1 | 4 | 3 | 2 | 4 |

**Wider obstruction test.** Suppose $`k\ge4`$ and $`43\le s\le45`$. On the nine exterior points $`W`$ mark a triple $`T`$ if some colour closes one of $`zT,AT,BT,W\setminus T`$. If the fixed split fails then the number $`b`$ of distinct marks is at least 40. Moreover **a unique five-set** $`S\subset W`$ has at least the following number of distinct marks meeting $`S`$ oddly.

| Score | Required odd marks | Profiles with $`k\ge4`$ | All profiles |
| ---: | ---: | ---: | ---: |
| 43 | 39 | 19 | 144 |
| 44 | 38 | 12 | 166 |
| 45 | 34 | 6 | 175 |

If $`b\le42`$ all forty odd triples are required. If $`s=44`$ and $`b=43`$ at least 39 are required. Uniqueness follows from [Boruszewski's intersection count](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md#a-single-five-point-set-governs-all-parity-constrained-splits). Different five-sets have at most 21 odd triples in common. Two witnesses would share at least $`2\cdot34-45=23`$ marks.

These are conditions for a single split. [The known start at 44](exchanges44.md) need not pass the inside-edge test. Existence of a successful start in every colouring remains open here.

## Matching types and prices

The argument extends [Krystian Boruszewski's price method through score 42](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/Score42.lean). His [score-41](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity41.md) and [score-42](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity42.md) results also use regrouping. Here the new prices apply to a fixed split. A final counting argument eliminates a blocker with one missing odd triple.

As in [Score39.kinds](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/Score39.lean), a colour records its numbers of edges of types $`zA,zB,AA,AB,BB`$, where here two letters denote edge endpoints. The totals are $`(3,3,3,9,3)`$. The legal types have at most two edges, respect the three block sizes and avoid $`zA+AA`$ and $`zB+BB`$. These give fourteen types. A **count profile** lists how many colours have each type. To count the profiles, choose the numbers of the eight two-edge types without exceeding the totals. These force all one-edge counts and then the number of absent colours. Keep the lexicographically smaller of a profile and its image under swapping the triples. This counts arithmetic possibilities and makes no frequency assumption.

For each matching, the following table gives its marks by the four closed-set tests. Write $`e`$ for any of its exterior edges and $`p,q,r`$ for exterior points outside these edges. In a row with exterior root partner take that partner as $`p`$. A mark $`pe`$ occurs for every such $`e`$. In row H take $`p`$ to be the mate of the remaining point of the triple containing the internal edge. The letter J distinguishes the double with one edge inside each triple.

| Kind | Inside edges up to exchange | Exterior edges | Marks of this colour |
| --- | --- | ---: | --- |
| O | None | 1 | $`pe`$ and the two triples of exterior mates of $`A,B`$ |
| I | $`AA`$ | 2 | $`pe,qe`$ and the triple of mates of $`B`$, with $`q`$ the remaining mate of $`A`$ |
| C | $`AB`$ | 2 | $`pe`$ |
| D | $`AA+AB`$ or $`AB+AB`$ | 3 | $`pe,pqr`$ |
| J | $`AA+BB`$ | 3 | $`pe,qe,re,pqr`$ |
| G | $`zA`$ | 2 | The triple of mates of $`B`$ |
| F | $`zA+AB`$ | 3 | $`pqr`$ |
| H | $`zA+BB`$ | 3 | $`pe,pqr`$ |

For example, the three exterior edges in row D close the complement of $`pqr`$. The root partner and an exterior edge close $`zpe`$. Any further cut with an inside triple is prevented by a crossing edge. The other rows follow by testing each of the four sets, as also done in the replay. Within a colour the listed marks are distinct. Counting across colours with multiplicity gives $`s`$ marks.

### Checking a price

The thirteen integer rows in [WildProfile.lean](WildProfile.lean) are a certificate. Linear programming was used to find them. The check uses only integers. Choose disjoint exterior sets $`U,V`$ of the listed sizes $`u,v`$. For a triple meeting them in $`a,b'`$ points, the nonnegative weight is entry $`a`$ of the first list when $`v=0`$ and entry $`4a+b'`$ otherwise, numbered from zero. The latter rows have $`(u,v)=(1,3)`$.

For one matching the weighted sum of its marks is at most its allowance from the last list, in the table order, plus the dot product of the middle list with five counts of edges. These run from the root to $`U`$, the root to $`V`$, the six ordinary inside points to $`U`$, within $`U`$ and within $`V`$. Every matching of a given kind has the displayed form under exterior relabelling. The kernel checks every placement of $`U,V`$ for one representative of each kind. The Python check independently constructs representatives for all fourteen inside types.

Summing the allowances over colours and adding the edge prices times

```math
\left(u,v,6u,\binom{u}{2},\binom{v}{2}\right)
```

therefore bounds the weight of any subfamily of distinct marks for every placement. For example, the first row bounds the distinct degree of any point by $`18+h+j-x+2y`$. Its edge terms sum to nine. Its allowances are one for each of the nine exterior-root colours, an extra one for I and two for J, and three for H. The number of I colours plus twice the number of J colours plus $`y`$ is $`6-k=h+j-x`$ by counting internal edges of the two triples.

This first price also applies without $`k\ge4`$. When $`18+h+j-x+2y<28`$, failure requires at least **34 distinct marks**, since the [blocker search](completion.md#proof) finds only a full 28-mark star below 34 among minimal blockers. The degree bound is below 28 for 128, 133 and 144 profiles at scores 43, 44 and 45 respectively.

### Applying the prices to blockers

By the [closed-pair reduction](completion.md#proof), failure requires that the marks hit every partition of the nine points into three triples. Delete redundant marks to obtain a minimal blocker. [The existing exhaustive search](completion.cpp) includes every minimal blocker of size at most 45 up to permutation. In the optional `WILD_PROFILE` build the search writes each of its 176,849 leaves to a temporary stream. For each leaf and each price the [profile checker](profile_prices.py) maximises the marked weight over placements. A leaf can be discarded for a profile if it exceeds its score or any one budget. The maximisation makes this test invariant under relabelling.

The 37 profiles in the wider test give fifteen groups of budgets, indexed by $`(h,j,x,y,\#J)`$. The checker verifies that all profiles in a group give identical budgets. Every surviving leaf satisfies the size and odd-mark bounds above, which pass to supersets. In the first direct row no leaf survives. In the second direct row **every surviving leaf has size 43** and the following form.

Write $`W=L\cup U\cup R`$ with sizes $`4,2,3`$ respectively and put $`S=U\cup R`$. Start with the forty triples odd on $`S`$. Delete $`R`$ and add the four triples consisting of $`U`$ with a point of $`L`$. The checker compares the surviving families with all $`126\cdot10`$ such choices. Since the score is 43, the actual marks must be exactly this family and no mark can repeat.

## Why that family cannot occur

The second direct row has three O, one C, five D, two G, two F and two H colours. Indeed $`6-k=2=y`$ leaves no I or J. Each D or H gives four triples through a **centre** $`p`$, with their other eight points partitioned into pairs. Each O gives a partition into triples. Thus each point has degree at least ten and each time it is a centre adds three more. The degrees in the proposed family are eleven on $`R`$ and sixteen on $`U\cup L`$, by counting the four added triples and the deleted one.

No point of $`R`$ is a centre. Nor can it be the root partner of C, whose two marks both contain that partner. Since the nine exterior root partners belong to O, C or D, the three O colours have precisely the three points of $`R`$ as root partners.

Each centre in $`L`$ must use the pair $`U`$ in one mark. Indeed the other three points of $`L`$ can pair only with points of $`S`$, and the two remaining points of $`S`$ must be $`U`$. Such a centre uses one added triple and three pairs between $`L`$ and $`R`$. For a centre in $`U`$, any pair crossing from $`L`$ to $`S`$ would have to use the other point of $`U`$. There can be at most one such pair, and their number is even since $`|L|=4`$. Thus this centre uses exactly two triples wholly in $`S`$.

Each O uses exactly one triple wholly in $`S`$. Its partition can use at most one added triple, since those all contain $`U`$. The number used is even by counting the four points of $`L`$, so it is zero. There are only nine marks wholly in $`S`$. After the three O colours, at most three centres in $`U`$ are possible. The four added marks allow at most four centres in $`L`$. Equality holds in both bounds. Each point of $`U`$ can be a centre at most twice by its degree. Call the two points $`p,q`$ in order of decreasing centre count. They are centres twice and once.

All six marks left for C, F and G consist of two points of $`L`$ and one of $`S`$. The point $`p`$ has already used all sixteen incidences. The point $`q`$ has three incidences left. Consider the **four exterior edges from $`q`$ to $`L`$**.

- No D or H uses one. Its exterior edges are among the pairs at its centre, classified above.
- No O uses one. Its exterior edge forms a mark with its root partner in $`R`$, and no mark contains a point of each of $`R,U,L`$.
- Let $`c`$ of the three remaining marks through $`q`$ come from C. Each of the other $`3-c`$ uses a different F or G colour whose marked points are disjoint from its exterior edges. Thus at most $`1+c`$ of the four F or G colours can supply such an edge.
- C can supply at most one. If $`c=2`$ it supplies none, since the intersection of its two marks is its root partner, then $`q`$.

These bounds allow at most three edges in all cases. All four must occur, giving the contradiction.

## Examples and verification

[The example checker](profile_examples.py) verifies all five profiles in full one-factorizations. Signatures use [Boruszewski's eight-digit convention](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md#which-starts-of-score-40-finish). The first four use [his trapped score-40 colouring](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/score40-trap.json) with the indicated new starts. The fifth uses an explicit seven-point pattern extended one vertex at a time by the checker. The last column counts successes among the 280 partitions of the remaining nine points.

| Signature | Root | $`A`$ | $`B`$ | Distinct marks | Completions |
| --- | ---: | --- | --- | ---: | ---: |
| 21021111 | 0 | 5, 6, 8 | 11, 12, 13 | 36 | 47 |
| 21022110 | 0 | 5, 7, 15 | 8, 12, 14 | 36 | 48 |
| 11032020 | 1 | 3, 5, 10 | 11, 13, 14 | 32 | 62 |
| 11031021 | 2 | 0, 6, 14 | 1, 4, 13 | 36 | 51 |
| 22030010 | 0 | 1, 2, 3 | 4, 5, 6 | 35 | 54 |

**Scope of comparison.** On 26 December 2026 I compared the test with the pinned and current endgame notes, the profile checks through score 42, and the recent wild-number pull requests including [#2961](https://github.com/1337isnot1337/solved-conjectures/pull/2961). I found no earlier guarantee for these five score-43 profiles. This was a bounded comparison. No independent review is claimed.

Run from the repository root with Python 3.10 or later, a C++20 compiler and the pinned Lean environment.

```sh
dir=research/wild-number-complete-graphs
python3 "$dir/profile_prices.py"
python3 "$dir/profile_examples.py"
cd lean
lake env lean -j1 -s64000 -M2400 -DwarningAsError=true "../$dir/WildProfile.lean"
```

Lean checks the local price inequalities on the eight templates and the final arithmetic for the centre and edge capacities. The blocker and profile searches are C++ and Python computations. The correspondence to matchings, the search coverage argument, the counting proof and the graph implication are written arguments. This is partial Lean verification.
