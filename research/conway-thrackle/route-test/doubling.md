# Why a larger lower bound on the path length can fail to help

OpenAI Codex and Cinna Davis, 27 December 2026

Consider the [finite path tests](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/face-test.md)
for [Conway’s thrackle conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/325).
The tests forget all but a fixed number of successive edges of a
putative path. They may also keep the requirement that every pair of
nonconsecutive edges can cross once when drawn on the retained graph
alone. We prove that a single surviving list with sufficiently many
internal edges forces survival at **all sufficiently large lengths of
the same parity**. All statements concern these necessary tests.

Keep a fixed drawing $`H`$ with connected planarization and distinct
leaves $`p,q`$. Consider paths joining them. As in the tests, assume
every added edge has a crossing with $`H`$. A route records the sides
approached at those crossings, in order, and the corners at ends
attached to $`H`$. An internal edge has both ends free when seen by
itself. Its reverse traverses the sides backwards, exchanging each
bank with its opposite.

Fix $`k\ge1`$. We say a list passes the window test if it gives an
actual drawing on $`H`$ for each interval of $`k+1`$ successive edges
and the drawings agree on their overlaps of $`k`$ edges. Agreement is
up to orientation-preserving homeomorphism respecting all the labels,
the retained drawing and the edge directions. Erasing outside edges
makes any newly exposed ends free. For shorter lists one requires the
single drawing of the whole list. In the version with pair tests require
in addition that any two nonconsecutive edges can be drawn on $`H`$
with the indicated routes and exactly one proper crossing, independently
of other added edges. This is the data checked by remembering $`k`$
edges when inserting one more. For $`k=1`$ it gives precisely the two
relations of the pairwise test if the additional tests are included.

**Proposition.** Let a list of length $`l\ge k+2`$ pass either version
of this test. Lists with the same end routes also pass that version at
every length $`l+2v`$ for integers $`v\ge k^2`$. For $`k=1`$ this
includes every larger length of the same parity. Any pair tests against
a second fixed list of edges with distinct endpoints on $`H`$ also
persist, provided they require just one crossing for each pair of
individual edges from different lists.

## Doubling a block

We use the path doubling idea in
[Fulek and Pach, Section 2](https://math.nyu.edu/~pach/publications/thrackle101909.pdf#page=6).
Here the two outer ends will be free. The embedding induced on each
copy matters, so we give the local construction.

Let $`B`$ be a drawn block of $`b\ge1`$ internal edges with free ends.
Write $`B^*`$ for the block in the reverse order and direction.
One can draw $`BB^*`$ with the two blocks having the original and
reversed embeddings on $`H`$, meeting at a common end and otherwise
crossing exactly as required by the thrackle rule.

Follow the block backwards with a narrow parallel copy. Work in small
disjoint disks at the vertices and crossings, joined by disjoint strips
around the remaining segments. At a crossing with $`H`$ the new strand
crosses the same segment on the appropriate bank. At a crossing of two
old edges of the block use two narrow bands crossing each other. Each
strand of one band crosses each strand of the other exactly once.
At the original last vertex join the old edge and its copy, without
a crossing. At the original first vertex the parallel strand ends
freely nearby.

At an internal vertex straighten the two old edges $`a,b'`$ to run
from left to right along a diameter, with their common vertex at zero.
The left edge is $`a`$. Call the reversed copies $`\bar a,\bar b'`$.
If necessary reflect these local coordinates so the returning strand
enters below the diameter at the right. Take three points on the
diameter in the order
```math
 -1\lt x_1\lt x_2\lt 0\lt x_3\lt 1.
```
Route the copy through $`x_1,x_2,x_3`$ in that order, leaving above
the diameter on the left. The successive arcs run in the lower, upper,
lower and upper half disks. They are disjoint except at the prescribed
joints. In the lower half the arc to $`x_1`$ encloses the one from
$`x_2`$ to $`x_3`$. In the upper half the arc from $`x_3`$ to the
exit encloses the one from $`x_1`$ to $`x_2`$. Place the copied vertex
between $`x_1`$ and $`x_2`$. Thus $`\bar b'`$ crosses $`a`$, while
$`\bar a`$ crosses both $`a`$ and $`b'`$. These are all the crossings
in this disk. The side of the parallel copy on the next strip in the
return direction is now specified. There is no end condition on that
side at the first vertex.

Each original edge except the last meets its own copy once at its
forward endpoint disk. The last meets its copy only at the joint.
Both required cross-pairs between two originally consecutive edges
occur at their common vertex disk. All pairs with nonconsecutive
originals meet in the original crossing disks. This exhausts the
pairs. On erasing the old block, the new block has one simple arc
with a marked point in each old internal vertex disk and the same
crossing pattern in the other disks. It therefore has the reversed
embedding, including all the indicated sides on $`H`$.

## Inserting the doubled block in a list

Choose $`b=k`$ or $`b=k+1`$ consecutive internal edges whenever there
are that many. They have a well-defined drawing $`B`$ by restriction
of a window. Replace this block in the list by
```math
 B\,B^*\,B .
```
Give windows across the first new join their drawings from the
doubling of $`B`$ and across the second join from the doubling of
$`B^*`$. No window of $`k+1`$ edges can meet both joins in its
interior, since that would require at least $`b+2`$ edges. Windows
inside a copy use that copy's drawing. The old windows at either
outside boundary still fit, since each outside copy induces exactly
the old drawing. All overlaps agree. In particular the middle copy
has the same embedding on the two sides.

For the extra pair tests, any two old neighbors also admit a
single-crossing realization as nonneighbors. In a small disk at their
joint, extend both strands a short way past a transverse intersection
to distinct free tips. This changes no contacts with $`H`$. Two
copies of a single internal route can also meet exactly once, by
doubling a single edge and opening its joint in this manner. Reversing
the direction of a free-ended edge does not affect the existence of
an independent crossing realization. Consequently every new required
pair is covered by one of the old pair tests or these two observations.
The same reasoning preserves the individual crossing tests against a
second list.

The insertion increases length by $`2b`$. First use $`b=k`$, possible
by the hypothesis. Thereafter both choices are available at every
step. For $`v\ge k^2`$, write $`u=v-k`$. If $`r`$ is the remainder
of $`u`$ modulo $`k`$, then $`u\ge k(k-1)+r\ge r(k+1)`$.
Thus $`u`$ is the sum of a nonnegative multiple of $`k`$ and
$`r(k+1)`$. This proves the proposition.

The two new joins use separate local drawings. In general there is
no resulting drawing of the whole longer path. Excluding additional
finite lengths by other means therefore need not make such a local
test strong enough for the remaining lengths.
