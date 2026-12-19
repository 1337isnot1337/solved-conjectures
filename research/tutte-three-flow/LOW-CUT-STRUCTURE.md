# Four- and five-cuts in the reconstructed critical closure

This continues the [three-vertex-connected critical closure](CUBIC-FRAME-SEPARATORS.md).
Let $`J`$ be that graph. It is simple, three-vertex-connected and fully
partition-critical for zero-boundary $`\mathbf F_3`$ flows, with four
or five cubics and only cubic-star three-edge cuts. Its measure satisfies
$`\mu(J)\le\mu(H)-30`$. The
[original minimum](MARKED-CORE.md#the-counterexample-class-and-source-scope)
$`H`$ ranges over bridgeless graphs with at most three marked vertices,
every three-cut separating the marks; two-cuts are permitted. Other
vertices of $`J`$ may have arbitrary degrees at least four, including
the exceptional frame degrees.

The global conclusions are as follows.

* If $`J`$ has four cubic vertices, every four-cut has a shore that is either
  a quartic singleton or a pair of adjacent cubic vertices.
* If $`J`$ has five cubic vertices, the same alternatives hold unless the
  cut splits the cubic vertices three versus two. In that exceptional
  situation the three-cubic shore has exactly one supported balanced
  four-port type, the two-cubic shore has exactly the other two types,
  and the former shore's four ports occur at exactly three vertices:
  a quintic vertex carrying the two equal-sign ports of one pair of its
  unique type, and two distinct other vertices carrying one port each.

The conclusion does not bound the orders of the remaining shores.
In addition, every five-cut shore containing no cubic vertex is a
quintic singleton.

## 1. Supports and a complete two-cubic-cap cut check

For a four-cut $`\delta_J(A)`$, put $`B=V(J)\setminus A`$. If either shore is a singleton,
it is quartic, giving the first standard alternative. Assume henceforth
that $`|A|,|B|\ge2`$. Contracting $`B`$ to one vertex is a proper quotient of $`J`$,
so it is flowable; the restriction shows that $`A`$ has nonempty four-port
support. The same holds for $`B`$. Orient the ports outward from their
respective shores, remembering the sign reversal across the cut.

Over $`\mathbf F_3`$, every nonzero balanced four-tuple has two plus and two minus
entries. Modulo global negation there are exactly three types. The
supported type sets of $`A`$ and $`B`$ are nonempty and disjoint, since a common
type can be scaled and glued to a nowhere-zero flow of $`J`$.

For any specified type $`P`$, cap $`A`$ by two adjacent cubic vertices $`c,d`$,
attaching the two equally valued ports to $`c`$ and the other two to $`d`$.
This cubic four-pole has exactly type $`P`$. Write $`K_P`$ for the resulting
graph. If $`P`$ were absent from $`A`$, then $`K_P`$ would be nonflow.

Here is the cut audit without any restriction on other vertex degrees.
A cut putting neither cap vertex on its shore is exactly $`\delta_J(U)`$,
for a vertex set $`U`$ contained in $`A`$. A cut putting both cap vertices on
one side is handled by complementing to such an old shore. For cuts
separating the two cap vertices, take the shore $`U\cup\{c\}`$. Its size is

```math
\delta_J(U)+3-2h,
```

where $`h`$ is the number of $`c`$'s two old ports entering $`U`$. If $`U`$ is nonempty
and properly contained in $`A`$, $`\delta_J(U)\ge3`$ and $`h\le2`$, so this is at least
2. For $`U`$ empty or $`U=A`$ the cut is the appropriate cap cubic star of
size three. Thus no bridge is created. Any new cut of size three separates $`c,d`$.
An old cut of size three with shore inside $`A`$ is a cubic star: its complement
in $`J`$ cannot be a singleton because $`|B|\ge2`$. Mark every old cubic in $`A`$
as well as $`c,d`$. Every three-cut separates these marks, including an old
cubic star. If $`A`$ has at most one cubic, at most three marks are used.

The cap is connected: each old component of $`J[A]`$ has a boundary port,
and the two cap vertices are adjacent. Its measure is

```math
\mu(K_P)=\mu(J[A])+7=\mu(J)+3-\mu(J[B])
\le\mu(J)+1\lt\mu(H).
```

Consequently a shore with at most one cubic supports all three types.
It would intersect the nonempty support of the opposite shore, which
is impossible. Every nonstandard four-cut therefore has at least two
cubic vertices on each shore.

## 2. A singleton-support shore gives a fully critical wire closure

Two disjoint nonempty subsets of the three types have a singleton side.
Let $`A`$ have singleton support $`\{P\}`$. Pair the two positive positions of $`P`$
with each other, and pair its two negative positions with each other.
Closing those two pairs by wires allows exactly the two other balanced
types, so the resulting graph is nonflow. Remove any closure loops,
which have no conservation effect, and call the result $`L`$. Its vertex
set is still $`A`$. Old edges of $`J[A]`$ are retained.

The graph $`L`$ is fully partition-critical. Indeed, identify any two
distinct vertices $`x,y`$ of $`A`$ in $`J`$. Its proper quotient has a nowhere-zero
flow. The unchanged $`B`$ shore has its original support, which is contained
in the two types different from $`P`$. The induced tuple on the identified
$`A`$ therefore extends over the two closing wires. If a wire has become a
discarded loop in the quotient, its two boundary values cancel at the
identified vertex, so deleting it preserves the assignment on every
surviving edge. This gives a flow of $`L/(x=y)`$. Further identifications
preserve flowability. The same argument is unaffected by closure loops
that were already removed before the identification.

A nonflow fully partition-critical graph is connected. When it has at
least three vertices, the standard critical-graph facts make it simple
and three-edge-connected. Its private one-zero witnesses exclude degree
two, and the saved two-/three-cut gluing proof leaves only cubic-star
three-cuts. These facts may be reused from [the critical gluing proof](GLOBAL-SINGLE-ZERO.md#at-least-three-boundary-entries-remain-nonzero)
and da Silva and Lucchesi (2007), [Propositions 3.8–3.9](https://ic.unicamp.br/~reltech/2007/07-21.pdf), with the usual
parallel-edge repair. In particular $`L`$ must have at least four cubic
vertices: otherwise its cubic stars can be marked with at most three
marks (add a second mark if there is only one), contradicting $`H`$-minimality.
Its measure is at most $`\mu(J[A])+2\lt\mu(H)`$.

The size-two exception is essential. If $`|A|=2`$, simplicity and a cut of
size four force $`A`$ to be two adjacent cubics; closing the two equal-sign
pairs gives one loop at each cubic, and deleting them leaves the single
edge graph. It is nonflow and fully critical but not bridgeless. This is
exactly the second standard shore in the statement, so exclude it below.

## 3. Closure loops and three-vertex-connectivity

Assume $`|A|\ge3`$. Closing the ports does not otherwise change degrees; the
only degree loss is two per closure loop removed. There are at most two
loops. An old cubic cannot lose a loop, since it would have degree one
in the connected three-edge-connected graph $`L`$. No new cubic can arise
without a loop. A newly cubic vertex is either an old degree-five
vertex carrying one loop or an old degree-seven vertex carrying both.
This list allows all possible exceptional-frame degrees.

If $`A`$ contains exactly two old cubics, $`L`$ needs at least two new cubics.
This requires two separate old quintic loop vertices. Every one of the
four cut ports then lies at these two vertices. Deleting these two
vertices from $`J`$ separates the two old cubic vertices remaining in $`A`$
from the nonempty opposite shore $`B`$. This contradicts the established
three-vertex-connectivity of $`J`$. Thus a singleton-support shore with two
old cubics can only be the excluded adjacent-cubic-pair shore.

If $`A`$ contains three old cubics, at least one new cubic is required.
Both loops at one vertex would put all four ports at one vertex; deleting
that vertex disconnects $`J`$, since $`A`$ still contains its three old cubics.
Two loops at distinct vertices similarly give a two-vertex separator.
Thus exactly one wire is a loop, necessarily at an old quintic $`v`$, which
becomes the fourth cubic of $`L`$. The other wire is not a loop, so its
port endpoints $`x,y`$ are distinct. Neither can equal $`v`$: otherwise all
four cut ports lie at $`\{v,x\}`$ or $`\{v,y\}`$, again a separator of size at most
two. Therefore the port multiplicities are exactly $`(2,1,1)`$ at distinct
vertices $`v,x,y`$. The repeated pair at $`v`$ consists of equally signed
positions of $`P`$, by the definition of the closing wire.

## 4. Counting the old cubics finishes the global statement

With four cubics in $`J`$, every nonstandard four-cut must split them two versus two.
One shore has singleton support, and Section 3 rules it out. Thus only
quartic-singleton and adjacent-cubic-pair shores remain.

With five cubics, a nonstandard four-cut must split them two versus three. The
two-cubic side cannot have singleton support, by Section 3. Since the
supports are disjoint nonempty subsets of three types, the three-cubic
side must have one type and the other side exactly the other two.
Section 3 gives the stated $`(2,1,1)`$ port pattern on the three-cubic side.

This argument uses whole supports on the four-port interface; no sign
state was discarded. Its $`H`$ comparisons allow two-cuts in the initial
two-cubic cap, while the wire closure obtains stronger connectivity
from inherited full criticality. It is a global cut restriction, not an
ordinary-order bound or a classification of all critical graphs.

## 5. A five-cut shore without a cubic is a singleton

Suppose $`\delta_J(A)`$ has size five and $`A`$ contains no cubic. If $`|A|=1`$, it is
the claimed quintic singleton. Otherwise $`|A|\ge2`$, while $`B=V(J)\setminus A`$
contains all four or five cubic vertices. Both shores therefore have
nonempty five-port support, by proper contractions of their complements.

Every balanced nonzero $`\mathbf F_3`$ five-tuple has four entries of one sign and
one of the opposite sign. Modulo global negation the minority position
gives its five possible types. For any specified minority port, attach
a path on three cubic vertices: put that port at the middle vertex and
the other four ports in pairs at the two end vertices. The cubic phases
alternate along the path, so this cap selects exactly the specified
type.

The cap is connected and admissible with its three vertices marked.
Cuts containing none of the cap vertices, or all of them after
complementation, are old cuts with shore inside $`A`$. Such a nonempty shore
has cut at least four: a three-cut would have to be a cubic singleton or
its complement, but the shore contains no cubic and its complement
contains all the old cubics. For a cut splitting the cap vertices,
complement so that exactly one cap vertex lies on the chosen shore.
Write that shore $`U\cup\{c\}`$. For nonempty proper $`U`$ contained in $`A`$ its
cut is

```math
\delta_J(U)+3-2h\ge4+3-4=3,
```

since $`c`$ has at most two old ports. For $`U`$ empty the cut is the cubic
star of size three, and for $`U=A`$ its size is $`5+3-2h\ge4`$. Every three-cut
therefore separates the three cap marks. In particular the graph is
bridgeless. Its measure is

```math
\mu(J[A])+10=\mu(J)+5-\mu(J[B])
\le\mu(J)+1\lt\mu(H),
```

using $`|B|\ge4`$. $`H`$-minimality forces a flow for each choice of the minority
port. Thus $`A`$ supports all five types. Its support must meet the
nonempty opposite support, giving a flow of $`J`$, a contradiction.

Therefore every five-shore avoiding all cubic vertices is a quintic
singleton. The argument applies to all such shores, including those
meeting the bounded exceptional frame. It does not exclude five-cuts
whose two shores each contain cubic vertices.

## Verification and scope

The coordinating reviewer proposed the singleton/two-type critical-cap
decomposition. The three-flow reviewer supplied the cap support/cut and
loop-count argument. Both the coordinating and independent five-flow
reviewers passed the actual scratch Sections 1–4 on November 30, 2026,
including the adjacent-cubic-pair/single-edge exception. Both then passed
the actual appended five-shore proof, including all extreme cut cases
and its original-minimum budget. Both reviewers then passed the final
formatted integrated file and README, including the dependency links
and all stated exceptions. Scoped Markdown and whitespace checks passed.
No graph census or numerical test is used; no order bound is claimed.
