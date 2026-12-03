# The diameter quotient at an interior cut

Partial result for [Erdős #103](https://www.erdosproblems.com/103), tracked in [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This is a reduction of the angular obstruction, not an exclusion of all interior cuts.

Assume $`h(n)<\infty`$ and fix an exact optimizer $`X`$ with a cut vertex $`p`$ in its unit-contact graph $`G`$. Prior checkpoints imply that $`p`$ is interior, that all boundary sites are diameter endpoints, and that every component of $`G-p`$ meets the boundary. Let $`k`$ be the number of components. Each component has a neighbor of $`p`$, and the number of unit neighbors is at most six (consecutive angular gaps are at least $`60^\circ`$). Equality forces six gaps of exactly $`60^\circ`$ and hence a unit cycle of neighbors. In that case $`G-p`$ is connected since every component contains a neighbor. Thus $`2\le k\le5`$.

## The boundary blocks are consecutive, even at an interior pin

In the cyclic hull order, the boundary sites in any single component $`C`$ of $`G-p`$ form a consecutive block. If not, choose four cyclically alternating hull vertices in $`C,X\setminus C,C,X\setminus C`$. The two $`C`$-vertices have a unit path in $`C`$. The two outside vertices have a unit path in $`G-C`$, since all the other components attach to $`p`$. The paths are disjoint (unit edges cannot cross or meet away from common vertices), contradicting the [crosscut obstruction](disconnected-contact-graphs-flex.md#the-component-labels-on-the-diameter-endpoints-are-noncrossing). This uses connectedness of the complement, which would not hold for an arbitrary disconnected contact graph.

## The simple quotient has only three possible shapes

Define a simple graph $`Q`$ on the $`k`$ blocks: join blocks if they have a diametral pair between them. Regard the blocks as vertices of a strictly convex $`k`$-gon, in their block order (or as two points for $`k=2`$). Any two nonincident edges of $`Q`$ are crossing chords. To prove this, choose diametral witnesses in the corresponding four distinct blocks. Two diametral segments with distinct endpoints in convex position must cross. Otherwise they are opposite sides of the quadrilateral, and the sum of the two diagonals is strictly greater than the sum of those two opposite sides by the triangle inequality at the diagonal intersection. This contradicts the diameter bound. Thus the four witness endpoints alternate, and so do their four blocks.

By the [angular criterion](articulation-rotation.md), the directed angular graph is strongly connected; in particular $`Q`$ is connected. The chord-crossing property excludes a 4-cycle, since such a cycle would have two distinct pairs of nonincident edges on the same four vertices, but only one pairing crosses. If $`Q`$ has a triangle, every edge has an endpoint in the triangle: a segment with distinct endpoints outside that triangle's vertex set cannot cross all three sides of the triangle properly. A vertex outside the triangle cannot join two triangle vertices, since using the third triangle vertex would give a 4-cycle. By connectedness the remaining vertices are therefore leaves attached to the triangle. If there is no triangle and $`Q`$ contains a cycle, the only possible length is five, exhausting the vertices. A chord of a 5-cycle produces a 4-cycle, so $`Q`$ is exactly the 5-cycle. Otherwise $`Q`$ is a tree.

## What angular locking now requires

Each bridge of $`Q`$ has two crossing diametral witnesses with opposite nonzero determinant signs when oriented from the same block to the other. Indeed, strong connectivity requires an arc each way across the cut of the bridge. A single witness provides only one arc (or none). Consequently:

| Shape of $`Q`$ | Minimum number of diametral pairs crossing between branches required by strong connectivity |
| --- | ---: |
| Tree | $`2(k-1)`$ |
| Triangle with leaves | $`3+2(k-3)`$ |
| 5-cycle | $`5`$ |

On a cycle in either of the latter cases, if every cycle edge has exactly one nonzero-determinant witness, those arcs must go consistently around the cycle (without using the attached leaves). The table counts distinct diametral pairs, not distance values. As a special case, if one branch is a singleton hull site and is a leaf of $`Q`$, it must have two diameter partners in the same other branch and on opposite sides of the line through the pin and that site.

The crossing argument is a small-order application of the general [geometric thrackle setting](https://page.math.tu-berlin.de/~scheuch/publ/aksv-crossfam-eurocg21.pdf#page=4); the classification above uses the elementary $`k\le5`$ bound and does not require the general theorem. These conditions simplify the remaining geometry, but they do not yet rule out optimal examples with bidirectional bridges or oriented odd cycles.
