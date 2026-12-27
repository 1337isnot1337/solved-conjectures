# Excluding two six-symbol arrays

**Theorem.** Every Latin square of order at most 14 has a partial transversal missing at most one label per class. More precisely, a maximum matching of size 12 is impossible if at least two labels per class are left over. At size 13, two disjoint six-symbol arrays of the form supplied by splitting are impossible even with one original matching triple outside them.

The starting point is the [splitting theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/SPLIT.md) and the [lower bound of six](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/SMALL-ORDERS.md). If a maximum matching has size $m$ and at least two unused labels in every class, the two closed arrays have parameters $h,k\ge6$ and $h+k\le m$. For $m=12$ both must have parameter six. We test the case $h=k=6$ for each of $m=12,13$. This does not rule out $h=6,k=7$ or its reverse when $m=13$.

## The six-symbol subarrays

Every closed array of parameter six **contains** one of the following partial arrays after separate permutations of the rows, columns and symbols. Letters denote symbols and dots impose no condition. Read the three blocks from left to right as types 0, 1 and 2.

```text
A......B   A......B   A.....DB
CB..A..D   CB..A..E   CB..D...
.DC..E..   .DC...F.   .ACF..B.
.FED....   ..EDF...   ..FD..CE
...CE.F.   ...CED..   ...CEB..
....CFD.   .C...FE.   ..E..F.C
F.B...AE   D..B..AF   .EB...AD
```

To prove containment, place one matching of size six on the main diagonal, then apply the [finite search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/half-audit.md) to six symbols. This time continue after each closed partial array, saving all terminal arrays. At each node the known six-matchings require cells that are filled in every closed extension. In the intended closed array follow the actual value of the chosen cell, renaming an unused diagonal index when necessary.

A symbol that has not yet been assigned away from the diagonal forces the corresponding diagonal entry in every full matching. Its row and column cannot yet be requested and have no other known entries. If any such symbol remained at a terminal array, delete all those isolated diagonal entries with their rows, columns and symbols. Every full matching of the smaller array extends by the deleted diagonal entries, with exactly the same unused row and columns. Thus the remaining array would be closed with parameter less than six, which has already been excluded. This justifies saving only terminals where every symbol has appeared off the diagonal.

The computation in `enum_half.cpp` records 46 terminal arrays. In `classes.py` start with a remaining representative, choose each six-matching, order its six triples arbitrarily on the diagonal, send the extra row to the last row and order the two extra columns both ways. This lists every image having the normalized diagonal, since any such image specifies just these data. The 46 outputs fall into groups of 11, 11 and 24 with the representatives above.

## Combining the two arrays

In the square write the three classes as $A,B,C$. Take columns, rows and symbols respectively in $A,B,C$ for the left array and $C,B,A$ for the right array. Use a diagonal matching in each displayed representative. It is legitimate to replace the original matching within either array by this matching, since the two sets of labels are disjoint in each class and outside triples use neither. Label the two diagonal matchings by $0,\ldots,5$ and $6,\ldots,11$ in all three classes. When $m=13$, give the remaining triple label 12 in all three classes. The spare rows of the left and right arrays receive labels $m,m+1$ in that order in $B$. The two spare left columns get $m,m+1$ in $A$, and the two spare right columns get $m,m+1$ in $C$.

Now keep only these $m+2$ labels per class. We know the triples of both displayed arrays and the whole size-$m$ diagonal. We do **not** suppose that the retained labels form a Latin subsquare of the original square.

For any witnessed matching of size $m$ among the known triples, call the two unused retained labels in each class free. Every other label outside the retained classes is unused as well. Apply the following rules.

* The actual output of a pair of free labels in different classes must occur in the matching. Otherwise the corresponding entry augments it. Thus this output is among the retained labels, and we may ban all the free outputs of this witness for the pair.
* When the output is known and belongs to the matching, replace its matching triple by the new entry. This witnesses another size-$m$ matching. More generally adding a triple intersecting just one matching triple permits the same exchange. A disjoint known triple ends the branch.
* For any unassigned pair that was free in some witness, branch over every retained output that does not repeat a known pair or violate any witnessed ban. An empty choice set ends the branch.

The last rule always covers the output in a hypothetical square. A pair never witnessed as free need not have an output on our retained labels. No assignment to such a pair is required. The order of branching and the number of exchanges found affect speed only. An inability to branch without a contradiction, or a resource limit, counts as an unfinished search.

In `seed.cpp` every witness is stored as its set of known triples and its three free pairs. Its identifier is the bit set of triple indices. In the two-array runs there are 12 already named diagonal indices. At $m=13$ the only other ordinary index is 12, included as the first available unused name until it occurs. Thus in these runs the branching uses all available outputs even without appealing to any further relabeling. The program stores at most 128 entries per path and 262,144 witnesses at a time. The limits are checked.

The numbers of branching calls for the nine ordered pairs, indexed by left type down the table and right type across, are as follows.

| $m$ | Left | Right 0 | Right 1 | Right 2 |
| --- | --- | ---: | ---: | ---: |
| 12 | 0 | 177 | 173 | 62 |
| 12 | 1 | 175 | 163 | 48 |
| 12 | 2 | 51 | 46 | 25 |
| 13 | 0 | 3,230 | 3,243 | 664 |
| 13 | 1 | 3,709 | 3,490 | 474 |
| 13 | 2 | 719 | 517 | 99 |

Every one of these runs ended in exhaustive exclusion. The split and lower bound already exclude $m\lt12$ when at least two labels are unused. For order 14 a failure would require $m\le12$, so the result follows. The [general near-transversal problem](https://github.com/1337isnot1337/solved-conjectures/issues/2443) remains open.

## Reproduction

Use GCC with GNU C++20, for the unsigned 128-bit type and its bit operations, and Python 3.11 or newer with assertions enabled. Run in a scratch directory containing the three files.

```sh
set -eu
g++ -std=gnu++20 -O3 -Wall -Wextra enum_half.cpp -o enum_half
./enum_half 6 25000000 >boards6.txt
python3 -B classes.py
g++ -std=gnu++20 -O3 -Wall -Wextra seed.cpp -o seed
for m in 12 13; do
  for i in 0 1 2; do
    for j in 0 1 2; do
      ./seed "$m" "$i" "$j" 150000
    done
  done
done
```

The first program must report `ENUMERATED` with 535,503 nodes and 46 solutions. Compare the three representatives from Python with the table and the strings in `seed.cpp`. Each of the 18 two-array calls must report `EXCLUDED` and return zero. The optional single-array mode of the last program is unnecessary for this proof.
