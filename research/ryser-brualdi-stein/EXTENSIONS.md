# How large can the six-symbol array be?

**Proposition.** A closed partial Latin array on seven rows, eight columns and six symbols has at least 22 and at most 28 entries. Both bounds are sharp for partial arrays.

By the [six-symbol classification](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/PAIR.md) every such array contains a copy of one of three specified patterns. Two have 22 entries and one has 24. We count the closed extensions of each fixed, labelled pattern. The same array may contain several copies.

For each pattern list all additional triples that could be inserted without repeating a pair of labels. First try each triple separately. After inserting it, impose the closure requirements of all new full matchings. Whenever a required cell is still blank, try each symbol available in both its row and column. A row with more than six occupied or required positions is impossible. An unfilled required position with no available symbol is likewise impossible. Stop the individual test upon finding a closed extension or exhausting the choices.

Any triple in any closed extension passes its individual test. At each step choose the symbol from that extension, since all full matchings already witnessed persist there. Conversely, a successful test witnesses a closed extension containing that triple. The lists of passing triples have lengths 12, 12 and 14 respectively.

Now take every subset of the corresponding list. Reject any repeated pair immediately. On adding an entry, enumerate full matchings containing it by choosing one occurrence of every other symbol, using fresh rows and columns. Together with the previously recorded requirements this accounts for all full matchings of the current array. At the end accept precisely when all required positions are occupied.

The counts below distinguish the labels of the original pattern. There were no larger extensions.

| Type | Legal single additions | 22 entries | 23 | 24 | 25 | 26 | 27 | 28 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 56 | 1 | 12 | 48 | 84 | 69 | 24 | 2 |
| 1 | 56 | 1 | 12 | 48 | 84 | 69 | 24 | 2 |
| 2 | 44 | 0 | 0 | 1 | 14 | 43 | 32 | 6 |

In a hypothetical counterexample of order $k+8$ with maximum partial transversal size $k+6$, suppose the split gives a six-symbol array. Place all remaining matching triples on the other side as in the [counting identity](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/BALANCE.md). For the number $e_R$ of entries in the complementary array this gives

```math
k^2-5k+14\ \le\ e_R=k^2-5k+42-e_L\ \le\ k^2-5k+20 .
```

At order 16 the interval is $[38,44]$. This restricts a possible counterexample without excluding it.

## Replay

From a scratch directory containing the [program](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/extra_full.cpp), run

```sh
set -eu
g++ -std=c++20 -O3 -Wall -Wextra extra_full.cpp -o extra_full
./extra_full
```

The three outputs must each show `maximum=28` and agree with the counts above. The initial 56, 56 and 44 legal triples fit the 160 positions in each candidate list. At most 42 entries are possible by the row bound. The program counts the calls of the individual extension search and aborts at a limit of one million per pattern. The observed counts were 181, 160 and 56.
