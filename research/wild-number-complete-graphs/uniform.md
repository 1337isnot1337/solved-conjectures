# Three collisions in every six-subset

**Local theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In a one-factorization of $`K_{16}`$, the weight $`W(S)`$ of a set is the number of unordered pairs of edges of the same colour within it. Suppose every six-subset of a seven-set $`B`$ has weight three. **Some vertex of $`B`$ is a winning deletion**, meaning that ten wild edges suffice on the remaining $`K_{15}`$. We place no restrictions on winning deletions outside $`B`$.

## Enumerating the bases

Each pair of edges counted by the weight is called a collision. Each has four endpoints and survives three single-vertex deletions from $`B`$, so $`3W(B)=7\cdot3`$. For each collision record the triple complementary to its endpoints. Each vertex is in precisely three recorded triples, since a collision survives deleting that vertex exactly when its triple contains it. A triple can occur at most three times, from distinct perfect matchings of its complementary four-set.

The [checker](uniform.cpp) enumerates these bases by an extension of the [rainbow five-set method](rainbow11.md). There is no pair-covering condition on the recorded triples.

1. Start with degree three at each vertex. Generate triples by taking the least vertex with positive remaining degree and two larger vertices of positive remaining degree. For a common least vertex take the triples in nondecreasing order of their bit masks. Exclude fourth copies and any remaining degree larger than the number of triples left. This generates each labelled multiset once. For the first multiset in each orbit mark all its images under vertex permutations and record the permutations stabilizing it.
2. For each triple choose one of the three matchings on its complement, in strictly increasing order for repeated copies. Start with separate colours on the 21 edges and identify the two edges of each chosen matching in colour, taking transitive closure. Keep proper colourings with at most fifteen colours and exactly seven collisions. Call these choices presentations. Every actual colouring is recovered, since every equality between two edge colours occurs among its collisions.
3. For each permutation stabilizing the multiset, read edges $`ij`$ with $`i<j`$ by increasing $`j`$, then $`i`$, naming colours by first occurrence. The least resulting sequence is the base. Thus only isomorphic choices are identified.

## Necessary tests

Suppose no vertex of $`B`$ is a winning deletion. Every six-set using at most two vertices outside $`B`$ has at most thirteen colours. Indeed [fourteen colours give three winners](rootcount.md), and [Boruszewski's prescribed-candidate result](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six) gives four in a rainbow six-set. In particular every such six-set has weight at least two.

Test $`B`$ itself and the seven-sets formed by replacing one or two vertices of $`B`$. Require weight at least three for all six-subsets contained in $`B`$ and at least two for the others. At every retained base vertex the [local split tests](rootcount.md#which-seven-sets-supply-a-winning-root) must fail. The checker enumerates the ten unordered splits into two triples at each such vertex, following [four.cpp](four.cpp). A tripled colour disables the split tests on that seven-set. Weight tests still apply.

## Exterior stars

The star of an exterior vertex $`x`$ is the list of its seven spoke colours to $`B`$. They must all be different and free at their respective base vertices. Denote their set by $`M_x`$. Write $`t_c`$ for the number of edges in colour $`c`$ within $`B`$ and set $`R_x=\sum_{c\in M_x}t_c`$. Exactly $`7-2t_c`$ spokes of colour $`c`$ leave the base. Therefore
```math
\sum_x R_x=\sum_c t_c(7-2t_c)=5\cdot21-4W(B)=77.
```
Over the nine exterior vertices, the sums of $`9-R_x`$ and $`10-R_x`$ are four and thirteen respectively.

For each candidate star test all seven replacements of one base vertex by its centre. Two retained stars must disagree at every base position. For their joining edge try every colour absent from both stars. They are compatible if one joining colour passes the tests for all 21 replacements of two base vertices by the centres. Actual stars must be compatible even though the checker allows different pairs to use inconsistent joining choices.

First enumerate stars with $`R_x\le8`$. The actual stars in this range form a clique of size at most nine with $`\sum(9-R_x)\ge4`$, since omitted stars contribute at most zero. Enumerate all such selections in increasing index order by intersecting the remaining suffix with the later neighbours of each chosen star. Continue past the threshold to include supersets.

For each such selection, if $`\sum(10-R_x)\ge13`$ count a survivor immediately. Otherwise an actual selection of all stars with $`R_x\le8`$ would require at least one further star with $`R_x=9`$, since stars with $`R_x\ge10`$ cannot help. Count a survivor if some retained star with $`R_x=9`$ is compatible with every member of the selection.

## Counts and replay

The base test is applied before enumerating stars. The initial star, compatible pair and selection counts are totals over the bases passing that test. Eight bases require the additional stars with $`R_x=9`$.

| Labelled multisets | Orbits | Presentations | Bases | Passing base test |
| ---: | ---: | ---: | ---: | ---: |
| 16,700 | 16 | 1,227 | 292 | 73 |

| Initial stars | Compatible pairs | Selections | Extra stars | Survivors |
| ---: | ---: | ---: | ---: | ---: |
| 60,193 | 190,153 | 25 | 195,401 | 0 |

No selection passes. The failure assumption would supply one, proving the theorem.

Run from the repository root with C++20 and assertions enabled.

```sh
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native "$dir/uniform.cpp" -o "$work/uniform"
"$work/uniform"
```

The reduction is a written argument and the exclusion uses a finite C++ computation. The checker and its output have no proof-assistant verification.
