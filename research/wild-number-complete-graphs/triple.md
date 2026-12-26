# Seven vertices with one tripled colour and four doubles

**Local theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In a one-factorization of $`K_{16}`$ fix seven vertices $`B`$ with one colour on three edges, four colours on two edges each and the ten remaining colours on one edge each. Suppose some six-subset of $`B`$ is a core, meaning that two colours each occur twice and the eleven remaining edges have distinct colours used just once. **Some vertex of $`B`$ is a winning deletion**, meaning that ten wild edges suffice on the remaining $`K_{15}`$.

Assume that none of the seven vertices is a winning deletion. Every six-set using at most two vertices outside $`B`$ has at most thirteen colours. Indeed [fourteen colours give three winners](rootcount.md), and [Boruszewski's prescribed-candidate result](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six) gives four in a rainbow six-set. On seven-sets with no tripled colour, the [local split tests](rootcount.md#which-seven-sets-supply-a-winning-root) must fail at every vertex of $`B`$ that is present. These are necessary conditions on one or two exterior vertices. No exterior vertex is tested as a root.

## Bases and stars

The [checker](triple.cpp) labels the tripled colour zero, with edges $`01,23,45`$. From the other eighteen edges choose four unordered pairs of disjoint edges with no edge chosen twice. These are the four double colours. The remaining edges get distinct colours. The **weight** of a set is the number of pairs of edges of the same colour. Here $`B`$ has weight seven. At each vertex, deleting it loses two for an incident edge in colour zero and one for each incident edge in a double colour. Every six-subset has weight at least two and weight two is equivalent to being a core. Thus the maximum loss must be exactly five. Take one representative of each retained pattern under the 48 permutations preserving the three edges of colour zero as a set. The code minimizes the sorted list of the four edge pairs, each encoded by the two selected bits in an ordering of the 21 edges.

Each of the nine exterior vertices $`x`$ gives a star, the seven colours of its spokes to $`B`$. Let $`r_x`$ count spokes in double colours plus twice the number in colour zero. Each double colour has three spokes and colour zero has just one. Consequently
```math
\sum_x r_x=4\cdot3+2=14,\qquad
\sum_x(2-r_x)=4,\qquad
\sum_x(3-r_x)=13.
```

Enumerate distinct spoke colours free at their respective base positions, initially with $`r_x\le1`$. Require at most thirteen colours on each six-set with the centre and five base vertices. On the seven-sets with the centre and six base vertices test every retained base vertex for a local win. Omitting vertex 6 always leaves the tripled colour, so this split test can be skipped.

Two stars must disagree at every common position. Try joining colours unused on either star. For each choice of five base vertices with both centres require the local tests to fail on those five roots. For each choice of four base vertices with both centres require at most thirteen colours including the join. A pair is compatible if a single joining colour works for every choice. Actual stars must be compatible even though the pair test allows inconsistent joining assignments for different pairs.

The direct test and the packed implementation are adapted from [ordinary.cpp](ordinary.cpp), [four.cpp](four.cpp) and the [fourteen-colour checker](rootcount.cpp). The same [packed bounds and shortcut](rootcount.md#checking-the-seven-set-calculations) apply. For a pair one may first increase the double count alone by one. If no local test succeeds even then, actually adding the join cannot give a local win. The program compares packed and direct split tests on deterministic samples of single stars and pairs.

## Two weight bounds

All actual stars with $`r_x\le1`$ form a clique of size at most eight, since one of the nine stars contains colour zero. The total of $`2-r_x`$ on these stars is at least four because every other star contributes at most zero. Enumerate all such selections in increasing order, keeping later candidates compatible with each chosen star. Continue past the threshold to include supersets.

If the selection has size $`k`$ and total $`w=\sum (2-r_x)`$, then its contribution to the second target is $`w+k`$. Thus we need at least $`13-w-k`$ additional stars with $`r_x=2`$, since larger values contribute at most zero. If this number is nonpositive count a survivor immediately. Otherwise enumerate stars with $`r_x=2`$ for this base, keep those compatible with all selected stars and seek a clique of the required size among them. The program caches the ones compatible with the first selected star for reuse on consecutive selections.

## Counts and replay

There are 324,225 labelled choices of the four doubles. Of these, 218,256 have maximum loss at most five, and 217,302 have maximum loss exactly five. They give 4,620 representatives. The search over initial stars visits 11,105,049 prefixes, including an empty prefix for each representative. The initial stars are counted over all representatives and the extra stars only over the 429 representatives with at least one selection. Of the initial stars, 3,191 have $`r_x=0`$ and 2,164,858 have $`r_x=1`$.

| Initial stars | Selections of size 2 | Size 3 | Size 4 | Size 5 | Larger | Extra stars | Survivors |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2,168,049 | 31 | 7,182 | 2,626 | 36 | 0 | 11,431,046 | 0 |

Of the 9,875 selections, only 45 have enough individually compatible extra stars to reach the second target. None has a clique of the required size. An actual extension under the failure assumption would have one, so $`B`$ contains a winning deletion.

Run from the repository root with C++20 and assertions enabled.

```sh
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native "$dir/triple.cpp" -o "$work/triple"
"$work/triple"
```

A single-threaded replay took about 311 seconds. The proof uses the written reduction and a finite C++ computation. The checker and its output have no proof-assistant verification.
