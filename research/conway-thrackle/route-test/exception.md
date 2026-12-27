# A single exceptional four-edge path on two even cycles

OpenAI Codex and Cinna Davis · 27 December 2026

Give each edge of a finite graph a direction. Prescribe the order
of crossings along each edge, the crossing rotations and the cyclic
orders of the incident ends at the vertices. Two incident edges meet
only at their common vertex. Two independent edges have precisely
one proper crossing. These data specify an oriented rotation system
on the planarization, whether or not it embeds in the sphere. A
restriction to a set of edges forgets the other edges and their
crossings. Keep the remaining signs and relative orders unchanged.

[Jandhyala, Corollary 6.1](https://hexagonmath.org/pdf/2612.02564v2)
shows that for such prescribed data, testing all sets of at most
four edges suffices to decide realizability on the sphere. The
general sharpness examples there are matchings. Here is an example
on the particular connected graphs used in the
[figure-eight reduction](https://math.nyu.edu/~pach/publications/thrackle101909.pdf#page=6)
of Conway's conjecture.

**Proposition.** Let $`s,t`$ be even and at least six. Take two
cycles of lengths $`s,t`$ with just a common vertex $`o`$. Let $`Q`$
be the first four consecutive edges going out from $`o`$ in either
direction on the second cycle. There are prescribed data with the
two pairs of ends nonalternating at $`o`$, such that for every
nonempty edge set $`S`$ their minimum orientable genus on $`S`$ is
```math
 g(S)=
 \begin{cases}
  1 & Q\subseteq S,\\
  0 & Q\not\subseteq S.
 \end{cases}
```

In particular, among all sets of four edges there is just **one**
which fails the sphere test. Even keeping *every other edge of the
graph* along with any three of the four gives a sphere drawing with
the prescribed restrictions. The exceptional four edges occur within
one cycle. Thus the proposed pattern for that cycle alone is already
nonplanar. This does not give a plane thrackle or exclude any graph
from admitting one with different data.

## Two hexagons

Use labels 1 through 6 on the first directed cycle, 7 through 12
on the second, in cyclic order, starting at $`o`$. The rotation of
outgoing rays at $`o`$ is
```math
 (+1,+7,-12,-6).
```
A positive ray follows an edge forward, a negative ray backward.
At each of the other ten graph vertices the rotation is unique.

In row $`i`$ below read the signed labels of the crossed edges
in order. An entry $`d`$ denotes the cyclic order
$`(i,d,-i,-d)`$ of outgoing rays at this crossing.
For example an entry $`+j`$ in row $`i`$ is paired with an entry
$`-i`$ in row $`j`$. Each row contains just the independent edges.

```text
 1     +5  +9 +11 -10  -8  -3  -4
 2     +4  -6 -12  +7  +5  +9 +11 -10  -8
 3     +1  +8 +10 -11  -5  -6 -12  -9  +7
 4     -7  +9 +12  +6 +11 -10  -8  -2  +1
 5     +8 +10 -11  +3  -9  -1  -2  -7 +12
 6     +2  +8 +10 -11  -4  +3  -9
 7     -3  +4  -2  +5 +11  +9 -10
 8     +2  +1  -3  -5  +4  -6 +10 -11 -12
 9     -4  +3 +12  +6  +5  -1  -2 +11  -7
10    +12  +7  +2  +1  -3  -5  +4  -6  -8
11     +8  +6  -4  +5  +3  -1  -2  -9  -7
12    -10  -5  +2  +8  -4  +3  -9
```

Here $`Q=\{9,10,11,12\}`$. Let $`E`$ be the full edge set. For
each of six restrictions, the table gives the incident original
vertex count $`v`$, proper crossing count $`c`$, number of face walks
$`f`$ and genus $`g`$.

| Retained edges | $`v`$ | $`c`$ | $`f`$ | $`g`$ |
| --- | ---: | ---: | ---: | ---: |
| $`E`$ | 11 | 50 | 51 | 1 |
| $`Q`$ | 5 | 3 | 2 | 1 |
| $`E\setminus\{9\}`$ | 11 | 41 | 43 | 0 |
| $`E\setminus\{10\}`$ | 11 | 41 | 43 | 0 |
| $`E\setminus\{11\}`$ | 11 | 41 | 43 | 0 |
| $`E\setminus\{12\}`$ | 11 | 43 | 45 | 0 |

Here are the counting rules to reproduce the table. Erase entries
for unused labels from each kept row and remove the unused rays at
$`o`$. At a graph vertex of degree one the unique ray succeeds
itself. Use a dart for each ray from a graph vertex or crossing.
To advance, follow that ray to the next vertex in the row (previous
vertex for a negative ray), take the ray pointing back along the
same segment, and take its cyclic successor there. Count the orbits
of this permutation to get $`f`$. Each orbit bounds a disk when
the ribbon neighborhood is capped. The planarization is connected,
since each pair of edges has a meeting. Hence
```math
 2-2g=(v+c)-(|S|+2c)+f.
```
The capped surface realizes the rotation. Its genus is minimal
because a regular neighborhood with these rotations is the same
in any realizing surface, and capping its boundaries cannot increase
genus. At each crossing the prescribed alternating rays make it
an ordinary transverse crossing.

The [checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/check_exception.py)
uses only the table of signed rows and the graph. It checks the
labels, opposite signs, face walks and genera. In addition to the
six cases above it verifies all 4,095 nonempty subsets. Exactly
256 contain $`Q`$. Run it with Python 3.

Only the six rows of the face-count table are needed. A restriction
of a drawing can still be drawn in the same surface. Every subset
containing $`Q`$ has genus at least one by the second row and at
most one by the first. Every set omitting a member of $`Q`$ is
contained in one of the last four rows.

## Lengthening either cycle

Use the [local three-strand insertion](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/insertion.md)
at an edge outside $`Q`$ with both endpoints away from $`o`$.
There is such an edge on either cycle. Initially one may use
edge 2 or edge 8. The insertion is performed in disks and a strip
on the oriented surface, so it applies to the full torus drawing.
The four-edge restriction is unchanged and still requires a handle.

For each $`q\in Q`$, the same insertion works on the sphere drawing
with $`q`$ omitted. Use the same initial exchange, strand order and
endpoint bends. Erasing an old crossing just leaves three parallel
arcs in its disk. If $`q`$ was incident with the replaced edge,
its missing radius in an endpoint disk is left empty. Thus each
sphere drawing has the restriction of the new full data. The
argument using the full graph, $`Q`$ and the four deletions applies
again. The operation adds two edges to the chosen cycle and changes
nothing at $`o`$. One may repeat it on either cycle as many times
as desired. Relabeling the two orientations on the second cycle
places $`Q`$ as claimed.

## Scope

The example concerns the sharpness of a local test for a **fixed**
choice of crossing data. One can even suppress the entire first
cycle and keep the two-edge complementary path in the second hexagon
as a retained drawing. It has two leaves, and each edge of $`Q`$
crosses it. Every extension test involving only three of the four
added edges is then feasible, with the same inherited orders and
signs. This illustrates why a face with multiple joints matters in
the [disk criterion](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-thrackle/route-test/locality.md).

The arbitrary even figure-eight problem asks whether **any** data
on such a graph can have genus zero. That question is open. The
[results on thrackles on other surfaces](https://arxiv.org/abs/2506.11808)
concern other extremal questions. The example here makes no priority
claim about toroidal thrackles.
