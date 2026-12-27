# Testing long paths in a fixed drawing

The [argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/face-test.md) concerns
[Conway's thrackle conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/325).
It gives finite necessary tests for one or two paths of unbounded length.
The [problem and source check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/screen.md)
records the reduction and the open step. No drawing is inferred from
survival in a relaxation.

## Independent review

On 27 December 2026 a second Codex session reviewed the manuscript with
SHA-256 `cc3918add4bc6ad8393625c195bc1ff14c8545a6f9f237694819e28fe825dff7`.
The review checked the disk cut, opposite sides of bridges, distinct
boundary marks and extension over paired slits. It checked the update
of the permitted routes and the parity argument, including shortening
a list without creating a new pair of nonneighbors. It also checked
erasure of earlier edges in a longer window. Inserting an edge with
two free tips leaves the **planarization** connected because there is
at least one crossing. That is the connectivity used for the next
insertion. The review found no remaining mathematical gap in the
necessary conditions. It did not check the code, outputs or priority.

## Exploratory checks

The programs use Python 3 with the standard library. The fast search
also needs a C++17 compiler. Run the commands from the directory of
[these scripts](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/conway-thrackle/route-test).
Keep Python assertions enabled.

```sh
python3 controls.py
python3 coupled.py --arms 1 --minimum 6
python3 faces.py --cycle 6 --count
python3 faces.py --cycle 6 --only --all
```

The [map routines](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/routes.py)
build drawings by inserting one edge at a time. A negative vertex
labels a crossing, uniquely identified by the two original edge names.
The audit checks Euler's formula, face boundaries, alternation at
crossings and a single rotation at each vertex. For cycles of lengths
3 through 7 the respective numbers of oriented maps with the labels
fixed were 1, 0, 2, 16 and 184. The [controls](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/controls.py)
also allow a long even cycle to close when only a path is retained.

The [two-path search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/coupled.py)
on the four arms of length one found a compatible pair of lists for
two six-cycles. That graph is already ruled out by the
[finite results](https://arxiv.org/abs/2612.39642).
Thus pairwise compatibility on the four arms alone loses information.

There were 1,432 oriented labeled maps of a six-cycle with two pendant
edges at vertex zero. The [test on terminal faces](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/faces.py)
found a possible next edge at each leaf in every map. In 728 maps the
two sets of possible new tip faces overlapped.

```sh
g++ -std=c++17 -O3 fast.cpp -o fast
python3 export.py --cycle 6 --audit | ./fast
```

The [exporter](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/export.py)
discards the 704 maps with alternating ends at the root. It groups the
others under reversal of the six-cycle, interchange of the two leaves
and reflection of the whole drawing. For each original edge permutation
it renames the crossings by the permuted pair of labels. It rotates
each face to put the least directed side first and sorts the face list.
The 728 remaining maps gave 91 representatives.

The [adjacency search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/fast.cpp)
checks only that consecutive routes can be drawn together. The four
output fields are the map index, the length of a surviving second
cycle or zero if none, the number of route states expanded and the
number of generated continuations before removing duplicates.
All 91 representatives admitted a continuation in this relaxation.

The [pair search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/pairs.py)
also requires nonneighbors to be able to cross, and the
[window search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/window.py) keeps the exact embedding
of several consecutive edges. These exploratory programs can be much
slower. A time or count limit gives no exclusion for the untested cases.
There is no conclusion here about a six-cycle paired with an arbitrary
even cycle in an actual drawing.
