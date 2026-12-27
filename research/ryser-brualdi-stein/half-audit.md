# Searching the two smaller arrays

The reduction at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/SPLIT.md asks for partial Latin arrays on $h+1$ rows, $h+2$ columns and $h$ symbols. There must be a matching using every symbol. For every such matching, the two cells in its unused row and unused columns must be filled.

## Exhaustion

Start with such a matching. Permuting the three sets of names independently lets us put it at $`(i,i,i)`$ for $`0\le i\lt h`$. The search builds only the required part of an array.

1. Require the two cells omitted by this initial matching.
2. Select a required unfilled cell. Branch over symbols not already used in its row or its column, with the symmetry described below.
3. For every new matching using all symbols, require both its omitted cells. Previous requirements persist since old matching cells are never changed.

A branch fails when a row would need more than $h$ cells, or when a required unfilled cell has no permitted symbol. If all required cells have been filled, the present array itself meets the closure condition. Every matching in the current array is a matching in any extension, so the requirements hold in every closed extension. Each branch assignment increases the number of filled cells.

Call a symbol named once it has appeared outside its initial diagonal cell. Any unnamed symbol can occur only in its diagonal cell so far. That cell belongs to every matching using all symbols. Consequently neither its row nor its column can occur in a request. A simultaneous permutation of the unnamed indices on rows, columns and symbols preserves the whole current array. One representative of all new symbols suffices at each branch. Name them consecutively starting from zero.

## Two implementations

The C++ search saves a bit mask of required columns in each row. On adding a cell of symbol $s$, every new matching must contain that cell. Recursion picks one known entry of each remaining symbol and checks that its row and column remain free. At each completed matching exactly one free row and two free columns remain. Their two cells are required. The choice of the next symbol to examine affects the order of this enumeration only.

The Python search recomputes all matchings at every node using the Cartesian product of the known occurrences of each symbol. It does not save requirements between nodes. It orders cells by the full number of allowed symbols, breaking ties in reverse order. The C++ program counts a new name once when selecting the next cell and breaks ties in forward order. The numbers of nodes need not agree.

## Results

On 27 December 2026 UTC the author ran both searches on the same parameters. The C++ implementation counts calls of the branching procedure. A newly placed cell that forces an overfull row during the matching recursion does not cause such a call. The Python search visits a node for every new assignment before looking for contradictions.

| Parameter | C++ nodes | Python nodes | Closed arrays possible |
| --- | ---: | ---: | --- |
| 0 | 1 | 1 | No |
| 1 | 1 | 2 | No |
| 2 | 3 | 3 | No |
| 3 | 8 | 10 | No |
| 4 | 47 | 64 | No |
| 5 | 2,165 | 2,896 | No |

Both programs completed all six exclusions. At six the C++ program printed a closed array and stopped with status 2. A separate row-by-row enumeration checked all 24 matchings of that example. All 24 filled cells were required and all were used. See https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/SMALL-ORDERS.md for the array.

## Replay

From the directory containing the three programs, use C++20 and Python 3.11 or later with assertions enabled. The author's runs used GCC 13.3 and Python 3.12.3.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic half.cpp -o half
for h in 0 1 2 3 4 5; do ./half "$h" 25000000 || exit 1; done
python3 -B check_half.py 5
python3 -B check_witness.py
```

The C++ program's second argument is a node limit. Only status zero with `EXCLUDED` is an exclusion. In particular, reaching the limit is not one.

| File | SHA-256 |
| --- | --- |
| `half.cpp` | `854d051a130090a94660717fa3073468fa62334ccc8a66d71af3a38c41e382ef` |
| `check_half.py` | `891f4ff029e0a85af13a6567fdf2bf9d8759fb5381725b6c4a8a48cdebacf275` |
| `check_witness.py` | `881bf0af46056ca75c7b5773505be6ebbbb01ee90f959a0d2603e9c86541d3e8` |
