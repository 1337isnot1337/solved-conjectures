# Testing long paths in a fixed drawing

The [argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/face-test.md) concerns
[Conway's thrackle conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/325).
It gives finite necessary tests for one or two paths of unbounded length.
The [problem and source check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/screen.md)
records the reduction and the open step. No drawing is inferred from
survival in a relaxation.

## What the pairwise test misses

For a six-cycle with two pendant edges there are 728 labeled oriented
maps with nonalternating ends at the common root. **In each of them,
the pairwise test admits the other cycle at every even length from six
onwards.** This is a computer-assisted statement about the relaxation,
not about thrackleability. The actual pair of six-cycles is impossible.

The [insertion proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/insertion.md)
shows that once a list of at least three edges passes, two more edges
can be inserted without failing the test. Hence it suffices to check
one list of four routes in each map. In the application two of the
cycle edges are already present, so four path edges give a six-cycle.
A separate [doubling argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/doubling.md)
uses a different local construction to prove survival at sufficiently
large lengths for the fixed-window test.

Run the following commands with Python assertions enabled from
[the program directory](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/conway-thrackle/route-test).

```sh
g++ -std=c++17 -O3 short.cpp -o short
python3 check_short.py
```

For each of the 91 representatives described below, the
[search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/short.cpp)
provides one list of four oriented routes. It draws each of the two
end edges separately, and considers whether they can cross once.
It tries each possible second route that can follow the first and
cross the last. It then looks for a third route that can follow the
second, precede the last and cross the first. A positive answer here
needs only one witness, so the search can stop at the first list
found for each representative.

The [Python checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/check_short.py)
reads just the proposed list, validates the required crossings of
the retained drawing for each route, and constructs a **separate**
drawing for each of the six pairs. It inserts the first member, then
lifts the requested sides of the second to their subdivisions. For
neighbors it joins at the new tip and for nonneighbors it tries one
crossing with the first member. Each reconstructed planarization is
audited. The checker also requires the union of symmetry orbits of
the checked representatives to equal the enumerated set of labeled
nonalternating maps, without overlapping orbits.

The check on 27 December 2026 found 16 labeled oriented six-cycles,
136 ways to add the first arm over those cycles and 1,432 ways to
include both. It checked 91 four-route lists covering the 728
nonalternating maps. These are computational checks, with no separate
formal verification of the enumeration or code.

## Keeping more of the drawing

The [common-order test](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/common-orders.md)
requires a single order of **all** the contacts along every retained
segment. We can still satisfy every pair test at every even length
of the second cycle from six onwards in all 728 nonalternating maps.
Of the 182 complete crossing patterns assembled for the initial
four edges, every one failed at least one triple test. We did not
test every possible choice of orders or routes.

The [simultaneous drawing test](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/order-test.md)
requires one drawing of all the previous edges at each extension,
opening older joints into proper crossings according to a fixed
block rule. A subsequence argument proves termination when the
order of selected crossings on one retained edge is remembered.
This is a necessary test without a practical complexity bound.

The [disk criterion](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/locality.md)
concerns a different question. Assume a complete proposed pattern,
including all crossing orders and signs. Three-edge checks relative
to the retained drawing suffice in each face containing at most one
new vertex. For the remaining faces one can restrict the four-edge
checks to choices involving tails at different vertices there.
The criterion does not pick a pattern.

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

A different Codex session checked the insertion proof with SHA-256
`64d62503ac5c148de040fb4a559c7ddc43e531fdec16f02e000d5127d5071176`.
The review covered the strip order, the exchange before all old
crossings and compatibility with deleting a neighbor, erasing an
arbitrary part of the new triple or erasing all of it. It also checked
the transfer of witnesses on disconnected index sets. An
independent check of the doubling proof, SHA-256
`34111b49e501adfcf9fd330de2ab4306fbe5b114d285482890f2e85b9f64fec6`,
covered the nested disk arcs, crossing counts, consistency of the
windows, old and new crossing tests and the arithmetic of possible
lengths. Neither reviewer found a mathematical gap. They did not
review the software or establish priority.

The simultaneous drawing test, SHA-256
`c5a27224c1e1b26e38a87ee4d9929e4f5d42ca6f081a2b7ec25e41ef47c6ada2`,
was independently checked on 27 December under the same labeled
drawing convention. The review covered opening the older joints,
the one-word order, deletion of whole untagged blocks, the update
when part of the recent drawing is transferred, and termination
using a minimal bad sequence and finite branching.

An independent check of the disk criterion, draft SHA-256
`b4d93a994953f4e60ec51437721bbb4848b8b5c649b8eef6998606a9466a9a34`,
covered the unique chamber side vectors, the first encounter of
two tails, the cycle basis and the four-label case split. The
reviewer found no gap and suggested spelling out that every choice
of distinct incident edges is tested. The posted version makes that
quantifier explicit and identifies Jandhyala's general four-edge
test as Corollary 6.1. Neither review assessed any software or
claimed a new exclusion for the conjecture.

A third internal review checked the common-order argument, SHA-256
`9a76e9bb07df52858f6ed6a5f5593b2e2571f8e35a88a969a6c101ce2acbab6a`.
It verified the order extension in each gap, the degree-two rotations,
the placement of the three marks at each old crossing, and trimming
the two unused ends to undo the insertion on the same oriented
surface. No mathematical gap was found. These are written reviews
by other Codex sessions, without independent review of the code,
counts or priority.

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
All 91 representatives admitted a six-cycle in this relaxation.

The [pair search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/pairs.py)
also requires nonneighbors to be able to cross, and the
[window search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/window.py) keeps the exact embedding
of several consecutive edges. These exploratory programs can be much
slower. A time or count limit gives no exclusion for the untested cases.
There is no conclusion here about a six-cycle paired with an arbitrary
even cycle in an actual drawing.
