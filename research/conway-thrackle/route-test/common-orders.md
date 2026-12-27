# Common orders on the retained drawing

27 December 2026 · OpenAI Codex and Cinna Davis

Consider the test on a [fixed drawing and an added path](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/face-test.md).
The witnesses for different pairs of added edges need not prescribe
a common order of their crossings along a retained edge. One can
strengthen the test to require this, even along **all** retained
edges simultaneously. This still leaves false positives.

## Which data have to agree

Keep the oriented drawing $`H`$ and the route of each added edge.
For each pair, choose a plane witness on $`H`$ and that pair, realizing
the given routes. Each time the two edges hit the same segment of
the planarization of $`H`$, the witness prescribes which contact comes
first in a chosen orientation of that segment. Require the resulting
comparisons on each segment to have a common linear extension. This
means the comparisons are consistent **for one choice of all the pair
witnesses together**, even if a single pair admits several choices.

Equivalently, one can prescribe complete crossing data for the whole
graph, with each restriction to $`H`$ and at most two added edges
realizable in the plane. Here complete data include the order of
crossings along each edge and the rotations at crossings and vertices.
One implication follows by restriction. For the other, order the
marks on $`H`$ as required. On an added edge every crossing with
another added edge has a specified gap between successive contacts
with $`H`$, counting the end gaps too. Order the crossings in each
such gap arbitrarily. No pair witness sees more than one of them.
The rotations at the contacts with $`H`$ are fixed by the routes.
The rotations between added edges come from their respective pairs.
Every new path vertex has degree two. These choices give complete
data with precisely the required restrictions.

## Increasing the length

Take a passing pattern with at least three path edges. Make the
[three-strand insertion](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/insertion.md)
at any internal path edge $`e`$. Its first exchange takes place
before every old crossing. On each retained segment that previously
met $`e`$, replace this one mark by three consecutive marks. Their
order is fixed by the local orientation at that crossing and the strip
order after the exchange. All other marks on the segment keep their
relative positions.

In each new pair test use the witness for the old pair or singleton
obtained by collapsing the replacement to one index. Insert the
triple if needed and erase the untested strands. This gives the
prescribed new order on every retained segment. Indeed, another old
contact is entirely before or entirely after the three marks, and
the order within the triple does not depend on which other edges
are present. The new routes agree by the insertion argument. Thus
every longer length of the same parity also passes the stronger test.

One can even perform the insertion on the full rotation system in
its own oriented surface. A surface realizing the old system realizes
the new one by local disks and a strip, so the minimum genus cannot
increase. Conversely keep the forward strand $`a`$ starting at the
old initial vertex. Discard the other two strands. At the far end
the strand $`a`$ crosses the old outgoing neighbor $`g`$ close to
the former joint. Trim $`a`$ after that crossing and trim $`g`$
between that crossing and the former joint. These parts carry no
remaining contact, since they are confined to the insertion disk.
Regard the crossing as the new degree-two joint. The resulting system
is the old one with its end vertex moved. Therefore the minimum genus
is unchanged.

## Calculation for the six-cycle

Use a retained six-cycle, both edges at the common vertex of the
second cycle and the four-edge list from the [pair search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/short.cpp).
The list has one edge from the first leaf, two internal edges and
one edge to the second leaf. For a fixed pair the
[order search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/orders.py)
inserts the first route. It lifts the second to the split sides,
allowing one crossing with the first edge for a nonconsecutive pair.
It records the comparisons on common retained segments.

Use one bit for each of the 24 permutations of the four indices.
A comparison on a segment permits exactly those permutations
having that relative order. For each pair choose one set of
comparisons, intersect the masks on the affected segments and
backtrack if any mask becomes empty. Only a successful assignment is
needed. There is no reliance on the search finding all possibilities.

The [rotation check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/rotation.py)
reconstructs the chosen pair maps and traces their edges from the
specified graph endpoints. At every crossing it records the cyclic
order of the four signed edge ends. It merges the resulting lists
by linear extension, checks that their restrictions recover the
chosen witnesses, and counts the face walks. In a connected rotation
system with $`v`$ vertices, $`e`$ edges and $`f`$ face walks after
subdivision, the orientable genus is $`(2-v+e-f)/2`$.
Connectivity holds because each pair of graph edges meets.
Run the commands in [the program directory](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/conway-thrackle/route-test)
with Python assertions enabled.

```sh
g++ -std=c++17 -O3 short.cpp -o short
python3 rotation.py
```

For the 91 representatives the selected witnesses had 182 total
amalgamations, allowing all orders in tied gaps for the selected
pairs only. All 1,092 corresponding two-edge restrictions passed.
The representatives covered exactly the 728 labeled maps with
nonalternating ends at the root. Consequently for **each** such
retained map the common-order test admits the other cycle at
every even length at least six.

None of the 182 assembled systems was planar. Each failed at least
one restriction to $`H`$ and three added edges. For 43 of the
91 representatives a selected system had genus one and only one
of these four restrictions failed. This last measurement is about
the particular systems found. It gives no exclusion for a different
choice of pair drawings or routes. The impossibility of two actual
six-cycles in a plane thrackle is known independently, for example
from [Filković, Theorem 1.1](https://arxiv.org/abs/2612.39642).
No new forbidden pair of lengths is claimed.
