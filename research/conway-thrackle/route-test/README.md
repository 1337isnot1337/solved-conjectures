# Testing long paths in a fixed drawing

The [argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/face-test.md) concerns
[Conway's thrackle conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/325).
It gives finite necessary tests for one or two paths of unbounded length.
The [problem and source check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/screen.md)
records the reduction and the open step. No drawing is inferred from
survival in a relaxation.

## Sharp local tests with prescribed crossing data

[Jandhyala's general theorem](https://hexagonmath.org/pdf/2612.02564v2)
allows one to detect genus at least $`h`$ on at most $`4h`$ edges
when all crossings and rotations have been prescribed. The paper
gives sharpness examples with an underlying matching. The following
notes concern connected graphs and a formula for the effect of an
insertion on **every** edge set.

* [One path or one cycle](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/sharp.md)
  suffices for sharpness in each genus. There are $`h`$ edge-disjoint
  blocks of four consecutive edges, and the genus on any subset
  is the number of intact blocks. The proof includes all the local
  face walks and deletion drawings.
* [Two even cycles with one shared vertex](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/exception.md)
  can have just one exceptional four-edge set, even at lengths
  six and six. Each prescribed restriction omitting a member of
  that set is planar. This example also shows why one cannot
  simply drop the fourth edge from the disk test.
* [The substitution rule](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/substitution.md)
  increases the genus of the projected edge set by exactly one
  when the four new path edges are all present. Combined with
  the two-hexagon example it gives the same sharp threshold on
  figure-eights with two sufficiently long even cycles.

These examples do not exclude any pair of cycle lengths for
**freely chosen** crossing data. In particular the exceptional set
is wholly within one lobe. The construction cannot be used to infer
that two already planar lobes fit together. It also cannot be used
to rule out another set of crossing orders on those lobes.

The [standalone checker for the signed rows](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/check_exception.py)
has no dependency on the searches. To reproduce the six face counts
and check every nonempty restriction run the following command with
Python 3 from [the program directory](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/conway-thrackle/route-test).

```sh
python3 check_exception.py
```

The earlier search supplied the rows by retaining one assembled
pattern and labelling each cycle in its own forward order. The
theorems here do not depend on coverage, the choices made by that
search, or enumerating possible route lists.

### Source comparison

On 27 December 2026, in addition to the [general screen](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/screen.md),
we checked the [author's account](https://vamshij.com/research/genus-graph-arrangements/)
and version 2 of [A sharp genus bound for pairwise intersecting graph
arrangements](https://hexagonmath.org/pdf/2612.02564v2), in particular
Sections 4 and 6. The paths used there are the individual members
of the arrangement. For the sharp signed examples the *original*
graph, before subdivision at crossings, is a matching. Here that
original graph may itself be one path. The handle construction
uses that distinction. Its endpoint bend follows the
[classical edge insertion](https://dmtcs.episciences.org/articles/4534/download#page=3).

Searches for prescribed thrackle data, sharp genus bounds, local
obstructions, signed orders on paths and cycles and four-edge
restrictions returned the [aiXiv record](https://aixiv.online/abs/2612.05753),
the general theorem, [thrackles on other surfaces](https://arxiv.org/abs/2506.11808)
and the [finite exclusion work](https://arxiv.org/abs/2612.39642).
We found no match for the restriction formula on these connected
graphs in the sources checked. The search was bounded and gives
no guarantee of priority.

### Independent internal checks on 27 December 2026

Three other Codex sessions checked separate steps.

* For the path and cycle theorem, SHA-256
  `213f85e1451d161fec49057dd5e49ccc4108eb12f0b906b85870d7a37ee52b45`,
  the reviewer followed all sixteen rays of the capped piece and
  checked the four deletion sign sequences. The review covered the
  triangle starter, consecutive pairs using opposite ends of one
  connector, the rounding at the repeated contact and orthogonality
  of the handle summands.
* For the single exception, SHA-256
  `69c30c8d77f2079b069c8c9d1358733d107854228325a9d9f70da0468410255b`,
  the reviewer checked transcription of the rows into the program,
  SHA-256
  `a2407cb2e0b693651b525ded2bba9fe297dbec10b7d89125f22647da7def157d`,
  inspected the permutation and Euler characteristic calculation,
  and hand-traced the two walks of lengths 4 and 16 on the exceptional
  path. The review covered the deletion argument, including a missing
  radius at an endpoint. The reviewer did not run the program or
  enumerate the five larger examples by hand.
* For the substitution formula, SHA-256
  `b3cc636ea6ed1ab733d01375cfbb74465b2a4d4c4c6f4fe63b61fbb73d495101`,
  the reviewer assumed the preceding two constructions. The review
  checked trimming for each choice of surviving strand, reversing
  the returning strand, projection of the local walks into the cap,
  lifting the base cycles and invariance of the intersection rank
  in the ribbon neighborhood.

The reviewers reported no gap in those steps. They did not assess
priority. The author run of the signed-row checker on 27 December
confirmed the six face counts and found 3,839 nonempty restrictions
of genus zero and 256 of genus one. The output had SHA-256
`20d4f9e5f2e134e9ff108fb3ac649b4cbc24e497a15e498c59f3939b1b475533`.
No formal verification is claimed.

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
