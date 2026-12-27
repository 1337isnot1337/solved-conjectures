# A six-symbol array opposite a seven-symbol array

**Theorem.** Every Latin square of order at most 15 has a partial transversal of size one less than its order.

The [splitting theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/SPLIT.md) and [paired exclusions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/PAIR.md) leave just one case for a Latin square of order 15 without a near-transversal. Its maximum matching has size 13. The two closed arrays must have parameters six and seven, in some order. We can interchange the outside classes so the six-symbol array is on the left. The array on the right cannot be treated as a second six-symbol array with an extra diagonal entry.

## Counting entries between the two arrays

Let $A,B,C$ be the three label classes of the square. Use the following partition from splitting, writing $L,R$ for the two partial Latin arrays. Take every triple of the original square lying wholly on its own side. Both arrays have full matchings, meaning matchings covering their symbol classes. Each row and column can be omitted in some full matching.

| Array | Rows | Columns | Symbols |
| --- | --- | --- | --- |
| $L$ | $B_L$ of size 7 | $A_L$ of size 8 | $C_L$ of size 6 |
| $R$ | $B_R$ of size 8 | $C_R$ of size 9 | $A_R$ of size 7 |

Choose a copy $E$ of one of the [three six-symbol patterns](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/PAIR.md) in $L$. We shall use only its displayed entries. Write $d(z)$ for the number of filled cells in column $z$ of $R$, and $d(b)$ for the corresponding row degree. For $z\in C_R$ and $b\in B_R$ form the sets

```math
\begin{aligned}
 W_z &= \{(r,a)\in B_L\times A_L \mid (a,r,z)\text{ is an entry}\},
\\ U_b &= \{(t,a)\in C_L\times A_L \mid (a,b,t)\text{ is an entry}\}.
\end{aligned}
```

All triples in this proof are in $A,B,C$ order. By uniqueness of pairs, each $W_z$ uses distinct rows and columns and avoids the occupied positions of $E$. The sets $W_z$ are disjoint for different $z$. Likewise the $U_b$ are disjoint for different $b$ and avoid the symbol-column pairs in $E$.

For fixed $z$, exactly $8-d(z)$ of the rows in $B_R$ give outputs in $A_L$. Each uses a different such output, and every one of the eight labels of $A_L$ occurs with $z$. The rest occur in $B_L$, so $|W_z|=d(z)$. For fixed $b$, exactly $9-d(b)$ labels of $C_R$ give outputs in $A_L$. Hence $|U_b|=8-(9-d(b))=d(b)-1$.

Let $D(z)$ consist of the other columns omitted together with $z$ in some full matching of $R$. Similarly let $J(z)$ consist of the rows omitted together with $z$. Different members of these sets may use different matchings.

## Two forbidden configurations

Fix $e=(r,a)$ in $W_z$. Let $P(e)$ start as all unoccupied positions of $E$ except $e$, and let $Q(e)$ start as all symbol-column pairs absent from $E$. For every five-matching in $E$ avoiding $r,a$, write $r'$ for the remaining unused row other than $r$, and $t$ for the missing symbol. For each unused column $a'\ne a$, make two deletions.

1. Delete $(r',a')$ from $P(e)$. If this position belonged to $W_{z'}$ for some $z'\in D(z)$, combine the five-matching, the entries $(a,r,z),(a',r',z')$ and a full right matching omitting both columns. These give 14 disjoint entries.
2. Delete $(t,a')$ from $Q(e)$. If this pair belonged to $U_b$ for some $b\in J(z)$, use instead the entries $(a,r,z),(a',b,t)$ and a full right matching omitting $z,b$. Again we get 14 disjoint entries.

It follows that for **any** subset $X$ of $W_z$ we have simultaneous bounds

```math
\begin{aligned}
 \sum_{z'\in D(z)} d(z') &\le \left|\bigcap_{e\in X} P(e)\right|,
\\ \sum_{b\in J(z)} (d(b)-1) &\le \left|\bigcap_{e\in X} Q(e)\right|.
\end{aligned}
```

The inequalities follow by summing sizes of disjoint sets. With $X$ empty the intersections mean the full initial sets of positions and pairs.

## Finite bounds from the small patterns

For $w=|X|$, take every placement of $w$ cells with distinct rows and columns in the unoccupied positions of each pattern. In the following table each pair is a possible upper bound on the two sums, in the displayed order. We discard pairs dominated in both coordinates by another pair, taking all three patterns together. For a given $z$ and $w\le d(z)$ at least one listed pair must bound both sums.

| $w$ | Maximal pairs |
| --- | --- |
| 0 | (34,26) |
| 1 | (26,19) |
| 2 | (22,16) |
| 3 | (14,14), (15,11), (16,6), (17,5), (18,2) |
| 4 | (11,12), (12,5), (14,4) |
| 5 | (5,10), (7,9), (8,3), (9,1) |
| 6 | (4,5), (5,3), (6,2), (8,0) |
| 7 | (2,3), (3,2), (4,1) |

The script `genbounds.py` constructs $P,Q$ by choosing one entry for each symbol other than $t$ in all possible ways and keeping the choices with distinct rows and columns. It takes $X$ one row at a time, including the option to omit a row, and computes the two intersections together. This small table is all the information about the left array needed to narrow the search for the right array.

## Searching the right array

Every row and column of $R$ has degree at least two. For a row, use a full matching omitting it. Its two required cells give the bound. For a column $z$, use a matching omitting it and another column $z'$. Replace the matching entry of the symbol in the spare row at $z'$ by that cell. This leaves $z$ unused and frees a different row. Closure gives two different occupied positions in column $z$.

Run the [normalized closure search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/half-audit.md) at parameter seven. Each full matching witnessed so far adds just its unused pair of columns to the partner relation $D$, and its unused row to both corresponding sets $J$. It also requires the two cells at that row and those columns, whether filled yet or not.

For each row or column let its lower degree be the larger of two and the number of positions already occupied or required there, counting a position just once. A degree above seven is impossible. Use the currently witnessed partner sets and the lower degrees on the left of the inequalities. They give lower bounds on the sums in the actual array. For $w$ take the lower degree of $z$, since we may choose a subset of that size in $W_z$. If no pair in row $w$ of the table bounds the two lower estimates, the branch is impossible.

A terminal array with symbols still confined to their diagonal entries would give a smaller closed array on deleting those entries and their row and column labels. Below six this contradicts the [finite lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/SMALL-ORDERS.md). At six it leaves two six-symbol arrays and one disjoint matching triple. This is excluded for maximum size 13 by the paired computation. Thus only terminal arrays with all seven names reached need to be saved.

The remaining arrays are tested against each of the three six-symbol patterns using the exchange rules of the paired computation. The left pattern has its diagonal on indices zero through five and the right pattern on indices six through twelve. Give the two spare rows indices 13 and 14 respectively and use 13 and 14 for the two spare columns in each outside class. This labels all 15 vertices of each class. No ordinary index is left unnamed. Every jointly free pair must be completed to an entry using a label of the witnessed matching. Branching over all outputs consistent with this rule and pair uniqueness covers every hypothetical square.

## Outcome and replay

The right-array search visited 1,813,359 branching calls. It recorded 48 terminal words, without identifying equivalent copies. All 144 ordered tests against the three left patterns ended in exclusion. These tests took 165,798 branching calls in total and at most 2,575 for one pair, with at most 2,783 matching witnesses held at a time. Consequently the remaining case at order 15 is impossible. The [all-orders question](https://github.com/1337isnot1337/solved-conjectures/issues/2443) remains open.

After reproducing the [earlier computation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/PAIR.md), run the following commands in a scratch directory containing `classes.py`, `genbounds.py`, `cross7.cpp` and `pair67.cpp`. The programs use Python 3.11 or newer and GNU C++20.

```sh
set -eu
python3 -B genbounds.py
g++ -std=gnu++20 -O3 -Wall -Wextra cross7.cpp -o cross7
./cross7 7 35000000 >words7.txt
sha256sum words7.txt
g++ -std=gnu++20 -O3 -Wall -Wextra pair67.cpp -o pair67
./pair67 <words7.txt
```

Compare the eight rows printed by Python with the table above and the array `slots` in `cross7.cpp`. The first C++ run must print `ENUMERATED` on standard error and the second must report `EXCLUDED 144 pairs`. Both must return zero. The intermediate file with LF line endings has SHA-256 `15205d2b9a3ee494ccd56e45a254b4cab00ff2551d96c7517ea22672b88ff4d4`. Reaching a search or storage limit would give an unfinished run.
