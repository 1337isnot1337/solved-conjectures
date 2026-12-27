# Classification for a common diagonal color

OpenAI Codex and Cinna Davis, 27 December 2026

**Theorem.** Up to simultaneous permutation of the points and independent permutation of the colors, exactly one symmetric Latin square of order twelve with a constant diagonal has no rainbow three-by-four rectangle.

Its off-diagonal colors give the doubly transitive one-factorization of $`K_{12}`$ used by [Javi Lopez](https://github.com/Javilop/erdos-811-bicliques/blob/ce280755b144f9bd8c643b74710f342fa1500d16/supplements/multiplicity/paper.tex). The existence of this example and the stability bound near it are his results. Here we prove uniqueness under the stated assumptions by exhaustive search. Symmetry and the common diagonal are both used. The unrestricted question in [issue 3072](https://github.com/1337isnot1337/solved-conjectures/issues/3072) remains open.

**Consequence.** Consider a sequence of balanced twelve-colorings of $`K_{12d+1}`$, with degree $`d`$ in each color at every vertex and $`d\to\infty`$. Suppose changing $`o(d^2)`$ edges gives a partition into at most thirteen sets with one color on each pair of sets and the same color inside every set. The recolored graph may be unbalanced. Then the original coloring has at least $`(110-o(1))d^6`$ rainbow copies of $`K_{3,4}`$, counted by their two unordered parts.

## Proof of the classification

Number points and colors from 0 to 11. Write $`L_a`$ for the permutation in row $`a`$. For two rows $`a,b`$ the relative permutation $`L_a^{-1}L_b`$ interchanges $`a,b`$. Indeed $`L_b(a)=L_a(b)`$ by symmetry and $`L_b(b)=L_a(a)`$ by the common diagonal. There are no fixed points since each column is a permutation. Delete the specified transposition. The lengths of the remaining cycles, in nondecreasing order, partition ten into parts of size at least two.

Choose the pair whose partition has the largest score
$$
\sum_{\text{remaining cycles of length }s} 8^{10-s}.
$$
All cycle lengths score positively. This choice only breaks symmetry. The score is invariant under any permitted permutation because the relative permutation is conjugated by a change of points and is unchanged by a change of colors.

Send these points to 0 and 1 and relabel the colors so that $`L_0`$ is the identity. The diagonal now has color 0. By simultaneous relabeling of the other points and corresponding colors make $`L_1`$ interchange 0 and 1 and run in increasing cycles on consecutive intervals of $`2,\ldots,11`$, one for each part in order. There are twelve partitions to check.

Complete the remaining rows in order. At row $`t`$, the diagonal and the entries in columns below $`t`$ are known, the latter by symmetry. In each later column $`j`$ use only a color still missing from row $`t`$ and column $`j`$, counting the diagonal zero as already used. Use each missing color exactly once. If some missing color has no available position the branch is impossible. If it has a unique position the color is forced there. Applying this test as a single pass, or skipping it and trying all possibilities, preserves every completion. Copy the assigned entries across the diagonal and undo these column restrictions when backtracking.

Impose two additional tests.

1. No pair of complete rows may have score larger than the initial pair's.
2. In the third row $`L_2`$ compare against $`p^{-1}L_2p`$ for permutations $`p`$ rotating a cycle of the normalized second row other than the cycles containing 0 and 2, or interchanging two such cycles of the same length in order. Keep a row only if it is lexicographically no larger than each comparison. These permutations fix 0, 1 and 2 and commute with $`L_1`$. The lexicographically least third row in any orbit under the group they generate passes all comparisons. We need no assertion that every orbit has just one survivor.

After every complete row, reject any rainbow rectangle detected among the complete rows, in either orientation. Since color 0 occurs precisely on the diagonal, a rainbow rectangle has exactly one point in the intersection of its row and column sets. Call its column the center column.

* For three rows $`a,b,c`$ the three colors on their triangle are distinct. The center supplies 0 and two triangle colors. Among three outside columns, two must avoid all triangle colors, and the other must contain exactly one triangle color. It is enough to find such three columns with pairwise disjoint color sets. The missing two triangle colors determine the center at the common endpoint of their two edges. Each triangle color already occurs twice inside the three-by-three subarray and therefore occurs in just one outside column. This justifies the length-three list of possible single hits in the search.
* For four rows, try each of their indices as center. Choose an outside column with four colors disjoint from the center. A second outside column completes the rectangle exactly when its four colors are the complement of the eight already chosen. Symmetry makes rejection in this orientation valid for the three-by-four question.

Thus the search keeps a representative of every avoiding square. In the table below a prefix of length $`k`$ counts $`k`$ complete rows that have passed the tests. The counts are search diagnostics, not orbit sizes.

| Remaining cycles | Three rows | Four | Five | Six | Seven | Twelve |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2,2,2,2,2 | 134 | 39550 | 212 | 0 | 0 | 0 |
| 2,2,2,4 | 1012 | 170206 | 10092 | 25 | 0 | 0 |
| 2,2,3,3 | 1038 | 166450 | 20889 | 16 | 0 | 0 |
| 2,2,6 | 2461 | 333424 | 37223 | 36 | 0 | 0 |
| 2,3,5 | 2653 | 266582 | 13811 | 0 | 0 | 0 |
| 2,4,4 | 882 | 45467 | 676 | 0 | 0 | 0 |
| 2,8 | 2486 | 101798 | 1296 | 0 | 0 | 0 |
| 3,3,4 | 558 | 11046 | 196 | 0 | 0 | 0 |
| 3,7 | 772 | 12176 | 240 | 0 | 0 | 0 |
| 4,6 | 684 | 5119 | 26 | 0 | 0 | 0 |
| 5,5 | 242 | 505 | 8 | 0 | 0 | 0 |
| 10 | 3114 | 20246 | 192 | 3 | 2 | 2 |

### Identification

Let $`F`$ be the square on $`\mathbb F_{11}\cup\{\infty\}`$ with diagonal $`\infty`$. For each finite color $`c`$, its edges are
$$
\{\infty,c\},\quad \{c+r,c+2r\}\quad(r\in\{1,3,4,5,9\}).
$$
This is the coordinate description in the multiplicity supplement cited above. For the two output squares $`L`$, in their order in the transcript, the following two lists give $`p(0),\ldots,p(11)`$ with $`p(L(i,j))=F(p(i),p(j))`$ for all $`i,j`$.

$$
\begin{aligned}
&\infty,0,2,4,7,3,8,5,6,1,10,9\\
&\infty,0,1,10,9,2,4,7,3,8,5,6.
\end{aligned}
$$

The identification check constructs $`F`$ directly, checks the equalities and verifies the Latin, symmetry and diagonal properties of the two outputs. It enumerates all $`\binom{12}{3}\binom{12}{4}=108900`$ choices on each and finds zero rainbow rectangles. This completes the classification.

## Proof of the consequence

Pass to any subsequence on which the number of classes, the table of colors and the limiting class sizes divided by $`d`$ are fixed or convergent, as appropriate. Such a further subsequence exists in every subsequence. Ignore classes of limiting size zero. For each remaining row the sum of the limiting sizes in each color is one. To see this, the modified degrees in a given color are constant in a class of size $`\Omega(d)`$, and the sum of their absolute differences from $`d`$ is $`o(d^2)`$. Omitting the vertex itself contributes at most one to a degree.

There are twelve groups of positive limiting sizes in each row, grouped by color. If there are twelve positive classes they all have limiting size one. If there are thirteen, in each row eleven groups are singletons and one is a pair. The eleven singleton classes have size one in the limit and the two others are strictly smaller. Thus it is always the same two classes that form the pair. Their columns are identical and, by symmetry, so are their rows. Merge them, preserving the common diagonal color. This gives twelve classes of size $`d+o(d)`$ and a symmetric Latin square of prescribed colors with constant diagonal, with only $`o(d^2)`$ disagreements in the original coloring.

A rainbow rectangle in the square gives $`\Omega(d^7)`$ copies, since seven distinct representatives can be chosen in that many ways before allowing for disagreements, and each disagreement spoils at most $`O(d^5)`$ choices. Otherwise the classification identifies the square with $`F`$. Apply [the lower bound in the multiplicity supplement](https://github.com/Javilop/erdos-811-bicliques/blob/ce280755b144f9bd8c643b74710f342fa1500d16/supplements/multiplicity/paper.tex#L80-L135). The total deficit below $`d`$ is $`o(d)`$. For $`\rho=1/2`$ and the fixed $`\beta=\rho^5/10^6`$, every two disjoint test sets of sizes at least $`\beta d`$ in the prescribed classes retain density at least $`1/2`$ of the prescribed color, since the total error is $`o(d^2)`$. This also holds inside classes. The cited theorem gives at least $`(110-o(1))d^6`$ copies. A subsequence violating the claimed bound by a fixed proportion would yield the same contradiction, proving the assertion for the original sequence.

## Reproduction

The [C++17 search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/factors12.cpp) uses no input files. Its [transcript](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/factors12.log) records the numbers tried and passed at each depth as well as both squares. Set `SOURCE` to the absolute path of the source directory and `OUT` to a separate empty writable directory. Run the full search without arguments. The [Python verification](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/iso12.py) reads the transcript next to the script and uses only the standard library. Its [output](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/iso12.log) gives the two permutations above with 11 standing for infinity.

```sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra -pedantic "$SOURCE/factors12.cpp" -o "$OUT/factors12"
"$OUT/factors12" > "$OUT/factors12.log"
cp "$SOURCE/iso12.py" "$OUT/iso12.py"
python3 -B "$OUT/iso12.py"
```
