# Local changes between the marks of a connected graph

Research note for [Erdős #64](https://www.erdosproblems.com/64) and
[issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7658389565).
Worker eg11, 2026-12-12. Written partial result, self-checked. This
does not force a power of two. See the [simultaneous construction](DFS-COMMON-PATH.md)
and [source comparison](DFS-SPINE-SOURCES.md).

A **local change** between two simple paths with the same ends replaces one
subpath by another with the same ends. The interiors of the alternatives
are disjoint from one another and from the retained parts of the paths.
The two alternatives thus form a single simple cycle, the *support*.
Lengths count edges. The gap is the absolute difference in lengths.

## The graph of admissible pairs

Let $`D`$ be a finite simple connected graph containing a cycle.
Mark a set $`M`$ of its vertices, subject to two conditions.

* Every vertex of degree below three is marked.
* For every vertex $`v`$, each component of $`D-v`$ contains a mark.

In particular there are at least two marks. Join distinct marks $`u,v`$
in an auxiliary graph $`J`$ if there are two $`u`$–$`v`$ paths in
$`D`$ differing by a single local change of gap **one or two**.

**Theorem.** The graph $`J`$ is connected, with precisely the following
exception. If $`D`$ has a unique cycle $`C`$ and $`|C|\equiv 2\pmod4`$,
then $`J`$ has exactly two components. Project every mark to its root
on $`C`$ in the forest $`D-E(C)`$. The components are the two parities
of the projected positions around $`C`$.

In particular, whenever $`D`$ has at least two distinct cycles, **every**
nontrivial partition of the marks admits a pair across the partition.
The assertion concerns one exchange inside $`D`$, with the physical
endpoints fixed for both paths. It does not give every prescribed pair.

### Proof

We show by induction on $`|D|`$ that a nontrivial partition
$`M=R\sqcup Z`$ with no edge of $`J`$ across it forces the stated
exception and is exactly its parity partition. In the induction, a
set of red marks and a set of blue marks may overlap. Indeed once the
theorem holds on a smaller graph, every mark there has a neighbor in
its admissible-pair graph. In the exceptional case every position of
the cycle has a mark projecting to it, either the position itself
or a leaf of an attached tree. Each parity has at least three such
positions. Thus, if two nonempty sets cover the marks and overlap,
some edge goes from one set to the other. For disjoint sets with no
such edge the induction assertion applies.

Add three new vertices $`r,x,z`$, the edges $`rx,rz`$, all edges from
$`x`$ to $`R`$ and all edges from $`z`$ to $`Z`$, obtaining $`H`$.
This is 2-connected. Deleting any new vertex preserves connectivity by
the connectedness of $`D`$ and the two nonempty color sets. For $`v\in D`$
every component of $`D-v`$ is attached to $`x`$ or $`z`$.
We seek two $`x`$–$`z`$ paths interior to $`D`$ with the same first
and last edges and one local change of gap one or two. Removing those
two edges then gives the desired pair in $`D`$.

### An exposed cycle

Choose a cycle $`C`$ in $`D`$ maximizing the size of the component
$`F`$ of $`H-V(C)`$ containing $`r`$, then minimizing the cycle length.
Both $`x`$ and $`z`$ are in $`F`$. There are at least two vertices of
$`C`$ with neighbors in $`F`$ by 2-connectivity. Call these vertices
visible. A chord would give a shorter cycle that still leaves $`F`$
reachable, so $`C`$ is induced.

In fact $`H-V(C)=F`$. Otherwise another component $`U`$ has two distinct
attachments on $`C`$ by 2-connectivity. If there is an invisible vertex
$`v`$ on $`C`$, it is unmarked and has degree at least three in $`D`$.
The absence of chords gives such a component attached at $`v`$, which
we use with $`v`$ as one attachment. There is then a visible vertex
different from both attachments. If all vertices are visible this also
holds for any two attachments. Replace the arc containing that visible
vertex in its interior by a path through $`U`$ between the attachments.
This gives a cycle in $`D`$ leaving all of $`F`$ and at least one more
vertex reachable, a contradiction. In particular every vertex on $`C`$
is visible, since each is marked or has a third neighbor.

### Two disjoint approaches

A link starts at $`r`$, stays in $`F`$ and enters $`C`$ on its last edge.
Call two distinct vertices on $`C`$ compatible if they admit links
disjoint except for $`r`$. Some pair is compatible by Menger's theorem
and 2-connectivity, stopping at first contact. Every vertex has a link.

Incompatibility, with equality included, is an equivalence relation.
To see this, make the vertices of $`C`$ sinks, retaining all edges of
$`F`$ in both directions. By the vertex form of Menger's theorem, two
distinct incompatible sinks have a common vertex $`p\ne r`$ on every
link to either sink. This vertex belongs to $`F`$ since a sink cannot
intercept a link to another sink. If $`a,b`$ have such a common vertex
$`p`$, and $`b,c`$ have one $`q`$, order them on a link to $`b`$,
say $`p`$ before $`q`$. Then every path in $`F`$ from $`r`$ to $`q`$
passes $`p`$, or its concatenation with the suffix to $`b`$ gives a
walk avoiding $`p`$, which shortens to a link. Thus $`p`$ intercepts
all links to $`a,c`$. Equality of the two cut vertices or the opposite
order works as well. Applying the same cut argument to a whole class
of size at least two gives a single common vertex in $`F`$, its *gate*.

Two compatible links use different first edges. Remove $`r`$ and join
their ends on $`C`$ by either arc. The resulting two paths have the
required form, except possibly for the gap. Write $`l=|C|`$. A compatible
pair at cyclic step $`(l-1)/2`$ for odd $`l`$ gives gap one. Such a pair
exists since the step generates all positions modulo $`l`$ and there is
more than one class. For $`l=2h`$ take step $`h-1`$ for gap two. Its
greatest common divisor with $`2h`$ is one for even $`h`$ and two for
odd $`h`$. Thus failure requires $`l=4k+2`$ with $`k\ge1`$ and exactly
two alternating classes.

### The alternating case

Fix disjoint links apart from $`r`$, one to each class. Call the class
entered via $`x`$ by the name $`A`$, the other $`B`$. Each class has
at least three members. Let $`p,q`$ be their respective gates. These
are distinct and occur on the corresponding links. Keep the disjoint
prefixes to $`p,q`$ fixed.

Let $`W`$ be the union of the components of $`F-p`$ away from $`r`$
which have a neighbor in $`A`$. All neighbors of $`A`$ in $`F`$
apart from $`p`$ belong to $`W`$, by the gate property. Each such
component $`U`$ is in $`D`$ and has a neighbor at $`p`$ since $`F`$
is connected. It has **no** edge to $`B`$. The fixed prefix to $`p`$
followed by a path through $`U`$ to $`B`$ would avoid $`q`$, which is
reachable from $`r`$ in $`F-p`$. All external neighbors of $`U`$ in
$`H`$ therefore lie in $`\{p\}\cup A`$.

For any $`b\in B`$ we may extend the fixed prefix to $`q`$ to a
link to $`b`$ missing the prefix to $`p`$ except at $`r`$, and
missing $`W`$. In fact the suffix after $`q`$ on any link to $`b`$
has its internal vertices in components of $`F-q`$ away from $`r`$,
since otherwise the gate could be avoided. In contrast the prefix to
$`p`$ and every component in $`W`$ are reachable in $`F-q`$.

We use the following observation repeatedly. Suppose we can reach a
branch point in $`D`$ from the red side and then reach two distinct
vertices of $`A`$ on internally disjoint arms of equal lengths or
lengths differing by one. Here the approach and arms use only the
prefix to $`p`$, the vertex $`p`$, and vertices of $`W`$ before first
hitting $`C`$, and the approach meets the arms only at the branch point.
Between the two ends on $`C`$ both arcs are even, one of length $`4j`$
and the other of length $`4k+2-4j`$. For equal arms choose a point of
$`B`$ on the first arc at distances $`2j-1,2j+1`$ from its ends.
For unequal arms choose the midpoint of the second arc, also in $`B`$.
Extending to that point along the two portions of the arc and then
using the common blue link supplies the forbidden switch. The branch
point lies in $`D`$, so even the first and last edges at $`x,z`$ agree.

### Descent and the tree case

Consider a component $`U`$ of $`W`$. Within it mark in red the vertices
adjacent to $`p`$ and in blue the vertices adjacent to $`A`$. Both sets
are nonempty. This covers any original marks in $`U`$, since an original
mark there is adjacent to $`x`$ or $`z`$ and the only possible such
neighbor is $`p=x`$. Every vertex of degree below three in $`U`$ now
has a mark. Each component of $`U-v`$ has a new mark as well. Without
one it has no edge out of $`U`$ and no original mark, contrary to the
condition on $`D-v`$.

If $`U`$ is cyclic, use induction. A switch from a red mark to a
distinct blue mark in $`U`$ extends to the desired one in $`D`$.
Use the prefix to $`p`$, a fixed edge into $`U`$, a fixed last edge
out to $`a\in A`$, one fixed arc to $`b\in B`$, and the fixed approach
from the blue side. Hence $`U`$ would have to be unicyclic with alternating
colors on the projections to its unique cycle $`C'`$.

At any blue position of $`C'`$, no nontrivial tree can hang off the
cycle. Otherwise a farthest leaf of that tree has only one neighbor
in $`U`$, is blue but not red, and has degree at least three in $`D`$.
It has at least two distinct neighbors in $`A`$. Reach it through
$`U`$ from $`p`$ and use the observation with two unit arms. Thus each
blue position itself has an edge to $`A`$. Take two blue positions
$`u,v`$ at distance two with red middle vertex $`w`$. Reach $`w`$ from
$`p`$ through its own red tree. If $`u,v`$ have edges to distinct
positions of $`A`$, use the two equal arms through $`u,v`$. If both
have edges to the same $`a\in A`$, approach $`u`$ through the *other*
red neighbor of $`u`$ on $`C'`$ and its own red tree. Compare the edge
$`ua`$ with $`uwva`$. These differ by two, and we can append a common
arc on $`C`$ and a common blue exit. This rules out cyclic $`U`$.

Now $`U`$ is a tree. If any vertex has two neighbors in $`A`$, use the
observation with two unit arms. Otherwise, suppose there are at least
two edges to $`A`$. Choose their ends $`u,v`$ in $`U`$ at minimum
distance among all such pairs, allowing the two ends on $`A`$ to
coincide. Write $`d`$ for their distance and $`a,a'`$ for their
respective ends on $`A`$. No interior vertex of the $`u`$–$`v`$ path
has a neighbor in $`A`$.

Every vertex $`m`$ of this tree path can be reached from $`p`$ by an
approach meeting the path only at $`m`$. Indeed, use a direct edge
from $`p`$ if available. Otherwise $`m`$ is unmarked in the original
graph and has degree at least three. At most two of its incident edges
lie on the path or go to $`A`$ in total. A branch off the path leads
to a leaf of $`U`$, which must be adjacent to $`p`$ since it has at
most one edge to $`A`$ and otherwise would be unmarked with degree at
most two.

For $`a\ne a'`$, choose $`m`$ nearest the midpoint. The two arms to
$`a,a'`$ meet the observation. For $`a=a'`$, choose $`m`$ nearest
the midpoint for odd $`d`$ and one edge away from the midpoint for
even $`d`$. The two paths from $`m`$ to $`a`$ through $`u,v`$ differ
by one or two respectively. Again they extend by the same arc and
exit. Thus every component of $`W`$ has **exactly one edge** to $`C`$.

If $`p\ne x`$, then $`p\in D`$ and no component of $`W`$ contains
any original mark. A tree $`U`$ with just one edge to $`A`$ cannot
meet the degree requirement. A singleton has degree at most two,
and in a larger tree each of at least two leaves needs edges to both
$`p`$ and $`A`$. Hence $`W`$ is empty. Then all members of $`A`$
are adjacent to $`p`$ and the observation applies at $`p`$ itself.
We conclude $`p=x`$. Symmetry gives $`q=z`$ and the same tree
description on the other side.

### Identifying the exception

Each component of $`D-V(C)`$ attaches to $`C`$ by connectivity of
$`D`$. If it attaches at $`A`$ it lies behind $`x`$ by the gate
property. If it attaches at $`B`$ it lies behind $`z`$. The description
just proved shows it is a tree joined by one edge, with marks of only
the corresponding color. Direct marks on $`C`$ also have the
corresponding color. This proves the required necessity.

Conversely in a unicyclic graph every local change uses the unique
cycle. Its two arcs between opposite parities on a cycle of length
$`4k+2`$ have lengths differing by a multiple of four. Within one
parity, step $`2k`$ generates all positions of that parity modulo
$`4k+2`$ and gives gap two. Each position carries a projected mark.
Any two marks projecting a step apart can use the arcs together with
their unique tree approaches. This proves connectivity within each
parity, including marks sharing a root by way of another root. The
induction and the theorem follow.

## Returns to a spine

Let $`B`$ be a finite simple 2-connected graph. Fix a set $`S`$ of at
least two vertices and a cyclic component $`D`$ of $`B-S`$. Suppose
each vertex of $`D`$ has degree at least three in $`B`$. Apply the theorem
to $`D`$ with all vertices adjacent to $`S`$ marked. The marking
conditions follow from the degree bound and connectivity of $`B-v`$
for each $`v\in D`$. Call vertices of $`S`$ adjacent to $`D`$ contacts.
There are at least two contacts by 2-connectivity.

* If $`D`$ has at least two cycles, any nontrivial partition of its
  contacts has two paths between the same two contacts across the
  partition, interior to $`D`$, differing by one local change of
  gap one or two. Both terminal edges are fixed. Indeed color the
  marks by their incident contacts. A mark of both colors has a
  neighbor in $`J`$, so overlapping colors cause no problem.
* The same holds for a single cycle, except possibly for the alternating
  partition described above. There, gap four still works with both edges
  fixed. The cyclic step $`2k-1`$ is odd and coprime to $`4k+2`$, and
  its two arcs differ by four.
* For **any prescribed contact** $`x`$ there is another contact $`y`$
  and a local change of gap one or two between two such $`x`$–$`y`$
  paths with the same last edge into $`y`$. Apply the previous argument
  with $`x`$ against the rest. In the sole obstruction to a change
  supported inside $`D`$, the positions of one parity see only $`x`$.
  No nontrivial tree can hang from any such position, since its farthest
  leaf would have degree at most two in $`B`$. Thus all those positions
  directly see $`x`$. Use the two edges from $`x`$ to positions four
  steps apart and the vertex one step along that four-edge arc. The
  resulting paths from $`x`$ to this vertex have lengths two and four.
  Append any common exit from its tree to a contact different from
  $`x`$. Here the support is a 6-cycle through $`x`$, and $`x`$ with
  two positions two steps apart also gives a 4-cycle. In a graph
  without 4-cycles the support always lies inside $`D`$.

The six-cycle with one private edge to each of six contacts, colored
alternately, illustrates the need for gap four across a partition.
It can be completed to a 2-connected graph by joining its contacts in a
cycle. A fixed opposite-color pair then gives arcs differing by zero
or four. This example concerns the local statement, independently of
the power-of-two problem.

For a simple path $`P`$, use $`S=V(P)`$. A family of returns through
different components with pairwise disjoint intervals on $`P`$ gives
independent changes on one simple path, by replacing the corresponding
intervals of $`P`$. A path can be prescribed as the initial segment of
a DFS by choosing its forward edges first. The intervals need not be
disjoint in general. The [common-path note](DFS-COMMON-PATH.md)
constructs a spine from a packing instead.

## Direct finite check

The [checker](check_dfs_spine.py) forms $`J`$ by enumerating simple
paths. It tests the connected component partition for every admissible
mark set of every connected cyclic graph in the NetworkX graph atlas
through seven vertices. It also includes larger alternating examples.
No cycle choice or Menger argument from the proof is used to find a
witness. The [source note](DFS-SPINE-SOURCES.md) records versions,
counts and limits.
