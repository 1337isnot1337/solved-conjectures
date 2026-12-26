# Eleven vertices force a rainbow five-set, and ten need not

**Sharp threshold for a subproblem of [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In every one-factorization of $`K_{16}`$, **every eleven vertices contain five whose ten edges have distinct colours**. Equivalently, a rainbow five-set can avoid any five prescribed vertices. An explicit one-factorization below has ten vertices containing no rainbow five-set.

Krystian Boruszewski [found a rainbow five-set through any prescribed vertex](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/five.md). The [counting argument for four winning deletions](four.md) guarantees at least 28 rainbow five-sets avoiding any two vertices and at least 11 avoiding any three. Here we determine the largest number of vertices one can always avoid. The [order-15 wild-number problem](README.md) remains open.

## A seven-set with few repeated colours

Call an unordered pair of edges of the same colour a collision. Properness makes its endpoints four distinct vertices. Let $`W(S)`$ count the collisions inside $`S`$. A colour occurring three times contributes three collisions.

Fix eleven vertices $`U`$. Each perfect matching has between three and five edges inside $`U`$, since at most five of its eight edges touch the exterior. Write $`a_i`$ for these fifteen counts. They sum to 55, so
```math
W(U)=\sum_i\binom{a_i}{2}
\le\sum_i\left(3+\frac72(a_i-3)\right)=80.
```
A collision in $`U`$ lies in $`\binom73=35`$ of its $`\binom{11}7=330`$ seven-sets. Since $`35\cdot80<9\cdot330`$, some seven-set $`B\subset U`$ has $`W(B)\le8`$.

The rest of the argument works for **any proper edge-colouring of $`K_{11}`$ using at most fifteen colours with such a seven-set**.

## Three possible covers on seven vertices

Assume that $`U`$ contains no rainbow five-set. For every collision in $`B`$ record the triple of vertices outside its four endpoints. These triples, counted with multiplicity, cover all 21 pairs of $`B`$. Indeed, deleting any pair leaves five vertices containing a collision, whose recorded triple includes the pair. Thus $`W(B)`$ is seven or eight.

With seven triples each pair is covered once. Label one triple $`012`$. Each remaining triple contains exactly one of $`0,1,2`$, since it cannot contain two and each of these three vertices has two further occurrences. The triples through each of the three give a perfect matching on $`3456`$. The matchings partition the six pairs on those four vertices. This gives the Fano plane, uniquely up to relabelling.

With eight triples, subtract one from each pair multiplicity. The three remaining edges form a multigraph of even degrees, since each triple contributes two at each of its vertices and the subtracted degrees are six. This loopless graph must be a triangle. Label its vertices $`0,1,2`$.

Let $`x`$ be the number of copies of $`012`$. The numbers of triples meeting that triangle in two, one and zero vertices are respectively $`6-3x,3x,2-x`$. This follows by counting the six internal pair occurrences and twelve vertex occurrences on the triangle. If $`x=0`$, two triples on $`3456`$ would repeat a pair. If $`x=2`$, deleting one copy gives the Fano plane. If $`x=1`$, the three triples meeting the triangle twice have distinct third vertices, since their internal pairs meet. Label them $`013,024,125`$. The uncovered pairs from the triangle to $`3456`$ force $`056,146,236`$, leaving $`345`$ as the last triple.

## The finite check

The [C++20 checker](rainbow11.cpp) tests each of these three covers.

1. For every recorded triple choose one of the three matchings on its complementary four-set. Two copies of a triple require two distinct matchings, chosen in increasing order. Identify the two edges of each chosen matching in colour, starting with a separate colour for each edge and taking the transitive closure of the identifications. Retain proper colourings using at most fifteen colours with exactly the required number of collisions. Every actual colouring occurs, since its collisions record every equality of edge colours. These retained choices are called presentations.
2. For each of the $`7!`$ vertex orders, rename colours by first occurrence when reading edges $`ij`$ with $`i<j`$ in order of increasing $`j`$, then $`i`$. Keep the least resulting sequence as the base. This only identifies isomorphic colourings.
3. For one exterior vertex its star is the list of seven colours to $`B`$. Enumerate all lists of distinct colours from the full fifteen, each free at its corresponding base vertex. For every rainbow four-set in $`B`$, at least one of the four spokes to it must repeat one of its six colours. Keep exactly the stars satisfying this condition.
4. For two stars reject an agreement at any base position. Start the list of colours for the edge between their centres with all colours unused by either star. For every triple of base vertices, examine its three edges and the six spokes to it. If these nine colours are distinct, the joining colour must be one of them to prevent a rainbow five-set. Intersect the list with those nine colours. The stars are compatible if the final list is nonempty.
5. Count cliques in the compatibility graph in increasing order of star indices. The four vertices in $`U\setminus B`$ give distinct stars and each pair has the true joining colour available. They must form a four-clique. This necessity allows the checker to ignore consistency between the joining choices for different pairs.

The counts after the bases column are summed over the distinct bases in the row.

| Cover | Presentations | Bases | Stars | Compatible pairs | Triangles | Four-cliques |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Fano plane | 234 | 3 | 8,843 | 161 | 7 | 0 |
| Fano plane with one triple repeated | 144 | 8 | 28,276 | 109 | 0 | 0 |
| Eight distinct triples | 162 | 27 | 65,327 | 7,191 | 1,544 | 0 |

No four-clique exists, a contradiction. In particular, every twelve vertices contain at least two rainbow five-sets, since deleting a vertex of the first still leaves eleven vertices.

## Why ten vertices do not suffice

Label the vertices $`0,1,\ldots,9,a,b,c,d,e,f`$. Each row below is one perfect matching, with two labels per edge.

```text
07 13 24 56 89 ae bc df
01 26 38 49 57 ad be cf
04 15 28 37 69 ac bf de
08 19 27 36 45 af bd ce
06 1a 2b 34 58 79 cd ef
0c 12 3e 47 5d 68 9f ab
02 1c 35 4d 6b 7f 8e 9a
03 1b 2c 4a 59 6e 7d 8f
05 1d 29 3c 4f 6a 7e 8b
0a 14 2f 3b 5c 6d 78 9e
0b 16 2a 3f 48 5e 7c 9d
09 1e 23 4c 5b 6f 7a 8d
0d 1f 25 39 4e 6c 7b 8a
0e 17 2d 3a 46 5f 8c 9b
0f 18 2e 3d 4b 5a 67 9c
```

The checker verifies that the rows cover every edge exactly once and counts the colours on each of the 252 five-sets drawn from $`0,\ldots,9`$.

| Distinct colours | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Five-sets | 2 | 0 | 8 | 72 | 170 | 0 |

Thus these ten vertices contain no rainbow five-set.

## Reproduction and scope

Run from the repository root with C++20 and assertions enabled.

```sh
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native "$dir/rainbow11.cpp" -o "$work/rainbow11"
"$work/rainbow11"
```

The averaging, classification and reduction are written proofs. A second enumeration using entire matchings as the units of the cover reproduced the 38 bases, 102,446 stars, 7,461 pairs, 1,551 triangles and absence of four-cliques. The positive assertion at eleven vertices uses the finite C++ exclusion.

[WildFourTen.lean](WildFourTen.lean) proves `ten_witness`, including the one-factorization conditions and a repeated colour on every five-subset of the ten vertices. From `lean/` run `lake env bash ../research/wild-number-complete-graphs/verify_four.sh`. This uses Lean 4.35.0 with kernel reduction for the finite example. The C++ computation has no proof-assistant verification.

Clear1nsight used OpenAI Codex for the proof, checkers and separate audit. A bounded search of the earlier order-16 work, this repository and work on properly edge-coloured rainbow cliques did not locate the eleven-vertex threshold for one-factorizations of order sixteen.
