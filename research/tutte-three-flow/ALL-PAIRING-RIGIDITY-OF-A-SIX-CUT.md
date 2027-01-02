# All-pairing rigidity of an original six-cut

**Reviewed partial theorem, December 1, 2026.** Let $`G`$ be a globally
vertex-minimum four-edge-connected loopless multigraph without a
nowhere-zero $`\mathbb F_3`$-flow. Minimality is over all such
multigraphs, allowing parallel edges. Put $`n=|V(G)|`$.
This is the [original source](ISOPERIMETRIC-PROFILE-OF-A-MINIMUM-COUNTEREXAMPLE.md#2-boundary-supports-and-arbitrary-shore-splicing),
not an inherited marked-core minimum.

For every six-cut whose two shores have at least two vertices, the
following alternative holds:

* the two balanced boundary supports are complementary five-type
  pentagons, as defined below; or
* a strict subshore of one side has original boundary size four or five.

If every port pairing gives four-edge-connected closures on both
sides, the first alternative is forced. If the original six cut edges
have distinct endpoints on each side, the subshore in the second
alternative is nontrivial. The result uses all fifteen pairing
closures, rather than only the common pairing supplied by
[OR17](ORBIT-SEPARATION-FORCES-A-SMALLER-CUT.md#6-a-common-physical-pairing-and-a-bounded-switching-return).
It gives no bound on the order of a pentagon shore.
Across all fully pairable six-cuts of the same graph, there is only
one unordered pair of shore sizes, and every strict nested chain
of such shores has at most two members.

## 1. Actual boundary supports and all pairing closures

Let $`A,B`$ be the two shores, and identify their six physical ports
using the original cut edges. Negate the outward currents on one
side. Let $`P,Q`$ be the resulting supports of the three--three
boundary types, modulo simultaneous negation. There are ten such
types. Absence of a flow on the original graph gives
```math
 P\cap Q=\varnothing.                                      \tag{PRG1}
```
There is one additional projective nonzero boundary type, the uniform
type. It can belong to at most one shore. Port labels remain distinct
even when physical endpoints coincide.

For a perfect matching $`M`$ of the six ports, write $`C(M)`$ for
its four balanced types: the currents are opposite on each matched
pair. Let $`H_M`$ be the closure of an induced shore $`H`$ obtained
by replacing each pair of ports by an edge between its physical
endpoints. Loops and parallel edges are retained.

If $`H_M`$ is four-edge-connected, its smaller vertex count gives
a nowhere-zero three-flow. Loops can first be removed and then
assigned arbitrary nonzero values. Lifting the three pairing edges
back to the ports proves
```math
 H_M\text{ four-edge-connected}
 \quad\Longrightarrow\quad P_H\cap C(M)\ne\varnothing.       \tag{PRG2}
```
Conversely, a state in this intersection closes to a flow on $`H_M`$;
this direction does not require connectivity.

Call the cut fully pairable when every one of its fifteen matchings
has a four-edge-connected closure on each side. This is a hypothesis
on all physical closures, stronger than the existence of one common
connectivity-preserving pairing.

## 2. The exact support profile

Distinguish a port $`r`$. Identify the type whose positive triple
contains $`r,a,b`$ with the edge $`ab`$ of $`K_5`$ on the other
five labels. For
```math
 M=\{\{r,i\},\{a,b\},\{c,d\}\},
```
the four members of $`C(M)`$ are exactly the four edges between
$`\{a,b\}`$ and $`\{c,d\}`$. Thus the fifteen matching sections
are precisely the fifteen four-cycles of $`K_5`$. **PRG3**

For a fully pairable cut, PRG2 says that both $`P`$ and $`Q`$
meet every section. By PRG1, neither support can contain a section.
In particular, if $`J`$ is the five-vertex graph encoding $`P`$,
both $`J`$ and its complement contain no four-cycle.

Here is an elementary classification of this condition. A four-cycle-free
graph on five vertices with maximum degree at most two has at most
five edges. If a vertex has degree three, its three neighbors induce
at most one edge: two such edges would make a four-cycle through the
vertex. Its unique nonneighbor meets at most one of those neighbors,
again to avoid a four-cycle. The graph then has at most five edges.
If a vertex has degree four, its neighbors induce a matching, so
there are at most six edges. Equality consists of two triangles
sharing that vertex; its complement is a four-cycle and an isolated
vertex. Applying these observations to $`J`$ and its complement
gives $`|P|=5`$. The same argument applied to $`Q`$ gives
the full partition
```math
 |E(J)|=5,\qquad |P|=|Q|=5,\qquad
 Q=\{\text{all ten balanced types}\}\setminus P.             \tag{PRG4}
```

The remaining five-edge graphs have a symbolic classification as
well. A vertex of degree zero would leave five edges on four vertices,
forcing a four-cycle; degree four gives that configuration in the
complement. If all degrees are at least
two, the graph is a five-cycle. Otherwise remove a leaf. The remaining
four-vertex, four-edge graph is connected and has a triangle with
one pendant edge. Restoring the leaf cannot give degree four.
Attaching it to the pendant vertex would create a four-cycle in the
complement: for triangle $`a,b,c`$ and path $`c,d,e`$, the
complement contains $`a,d,b,e,a`$. Therefore the only other
possibility is a triangle with leaves attached to two distinct
triangle vertices.

This second possibility is also a pentagon profile after changing the
distinguished port. For root $`0`$, triangle $`123`$ and pendant
edges $`14,25`$, the five triples are
```math
 012,\quad 023,\quad 013,\quad 014,\quad 025.
```
Distinguishing port $`3`$ instead encodes them by
```math
 45,\quad 02,\quad 01,\quad 25,\quad 14,
```
the five-cycle $`0,2,5,4,1,0`$. In the same encoding the other
shore is its complementary five-cycle. This proves:

**PRG5.** A fully pairable original six-cut has complementary pentagon
balanced supports, up to one common relabeling of its physical ports.
No finite enumeration is used. This strengthens the separate support
bounds in the earlier
[six-port analysis](TENSOR-SECTIONS.md#a-six-port-support-bound-gives-a-four-port-reduction);
the earlier specified pentagon family is now the forced profile under
the all-pairing hypothesis.

## 3. A failed closure exposes an original smaller cut

Each induced side of an original six-cut is connected: two components
would each have at least four original cut edges, requiring at least
eight ports.

Suppose a matching closure on side $`H`$ fails four-edge connectivity.
Take a nonempty proper $`Z\subset H`$ whose closure cut has size
at most three. Let $`c`$ be its internal boundary in $`G[H]`$,
$`a`$ the number of original ports in $`Z`$, and $`j`$ the
number of pairing edges crossing its cut. Replace $`Z`$ by its
complement in $`H`$ if needed so that $`a\le3`$. Then
```math
 c+j\le3,\qquad c+a\ge4,\qquad c+6-a\ge4,
 \qquad j\equiv a\pmod2.                                  \tag{PRG6}
```
The last congruence counts the matched port incidences in $`Z`$;
it also applies to repeated physical endpoints and loops.
The cases $`a=0,1`$ are impossible. For $`a=2`$ one has
$`j=0`$ and $`c=2`$ or $`3`$. For $`a=3`$ one has
$`j=1`$ and $`c=1`$ or $`2`$. Consequently
```math
 |\delta_G(Z)|=c+a\in\{4,5\}.                              \tag{PRG7}
```
This is the full original physical boundary, not a cut in a flow support.

Taking the contrapositive of PRG5 proves the alternative in the lead.
If every endpoint of the six cut edges is distinct on each shore,
$`a\ge2`$ also proves $`|Z|\ge2`$. Its original complement
contains the other whole shore and is nontrivial. Thus:

**PRG8.** In an original minimum with no nontrivial four- or five-cut,
every nontrivial six-cut that is a matching has complementary pentagon
balanced supports. The assertion does not require regularity.
Without distinct endpoints, the smaller cut in PRG7 may be a singleton.

## 4. Size orientation and the remaining pairing obstruction

The pentagon alternative itself excludes an internal bridge on either
side. Indeed a bridge would split the six ports three--three. Its two
halves are four-port fragments, each with at most three projective
types. Their choices combine independently across the bridge, and
the two external triples recover those choices. Hence the number of
balanced types is the product of two integers in $`\{1,2,3\}`$,
which cannot equal five. This is the exact
[bridge product](ORBIT-SEPARATION-FORCES-A-SMALLER-CUT.md#5-every-six-port-shore-and-its-unique-possible-exception).

Let $`H`$ be a pentagon shore without the uniform state. Two copies
of $`H`$ can be joined so that their balanced supports are disjoint:
in the five-cycle encoding, multiplying the five cyclic labels by two
modulo five takes the cycle to its complement and fixes the distinguished
port. The doubled graph is four-edge-connected. Cuts splitting both
copies have at least two internal edges in each; cuts splitting just
one copy have the size of an original cut of $`H`$ or its complement.
The joining cut has size six. Its absent boundary intersection makes
the doubled graph nonflowable. Original vertex minimality therefore gives
```math
 2|H|\ge n.                                               \tag{PRG9}
```
Thus if neither pentagon shore supports the uniform state, the original
six-cut is a bisection. If exactly one shore supports it, that shore
has at most $`n/2`$ vertices. This extends the earlier no-uniform
pentagon doubling argument using only the bridgelessness just proved.

There is also an exact limitation of the pairing conclusion. Take the
five-cycle and its complement as two abstract disjoint boundary
supports. Every matching section is a four-cycle of $`K_5`$ and
contains a type of each support, because neither five-cycle contains
a four-cycle. Thus both supports pass every paired-section
nonemptiness test.

Even connectivity of their section-incidence graphs does not remove
this example. Any two distinct balanced types belong to two common
matching sections: orient their positive triples to intersect in two
ports, pair these two ports with the two opposite intersection ports
in either order, and pair the two remaining ports together. Therefore
the bipartite incidence graph between the states of either support
and all fifteen matching sections is connected. **PRG10**

This last construction is a boundary-support comparison, not a
realization by an original critical graph. It shows exactly why
nonempty, connected families of paired sections alone do not establish
an intersection on the original wiring. Physical flow exchanges or
additional original-criticality constraints would still be needed.

## 5. One shore-size pair for all fully pairable six-cuts

Let $`\mathcal H`$ consist of all shores of fully pairable nontrivial
six-cuts of this same original graph. Suppose it is nonempty. For
$`H\in\mathcal H`$, let $`u(H)\in\{0,1\}`$ record whether its
full support contains the uniform state. PRG5 shows that all full
supports with the same value of $`u`$ are isomorphic under a port
permutation: they are a pentagon, with or without the uniform type.

Take any $`H,K\in\mathcal H`$, even if the original shores overlap.
If $`u(K)\le u(H)`$, relabel the ports of a fresh copy of $`K`$ so
that its full support is contained in that of $`H`$. Replace
$`H`$ by that copy, leaving $`G-H`$ and all six original labels
on its ports in place.

The replacement is four-edge-connected. Both the inserted piece and
the retained exterior are connected and bridgeless by Section 4.
A cut splitting both pieces has at least two internal crossing edges
in each. If it splits only one piece, its cut size is that of a
subset of that piece, or its complement, in the original graph;
all six port incidences are retained. A cut separating the two whole
pieces has size six. These cases include every nontrivial cut.

A flow on the replacement would give a full boundary type of
$`K`$, hence one extending across the original $`H`$. It would
therefore give a flow on $`G`$. The replacement is nonflowable.
Its order is $`n-|H|+|K|`$, so original vertex minimality gives
```math
 u(K)\le u(H)\quad\Longrightarrow\quad |K|\ge|H|.           \tag{PRG11}
```
In particular, equal values of $`u`$ force equal shore orders,
by performing the two replacements. No minimum is asserted for
either fragment separately.

Consequently there is one pair of integers $`a\le b`$ with
$`a+b=n`$ such that every fully pairable nontrivial six-cut has
unordered shore sizes
```math
                         \{a,b\}.                         \tag{PRG12}
```
Here is the case distinction, including the absence of uniform states.
If no shore in $`\mathcal H`$ supports the uniform state, all
shores have the same size, and taking complements gives
$`a=b=n/2`$. Otherwise every uniform-supporting shore has one
size $`a`$, and every non-uniform shore has one size $`b`$.
At most one shore of any cut supports the uniform state, so taking
the complement of a uniform-supporting shore gives $`a+b=n`$;
PRG11 gives $`a\le b`$. If some other cut has two non-uniform
shores, then $`2b=n`$, hence $`a=b`$, and its sizes still
equal PRG12. If $`a<b`$, every fully pairable cut has exactly
one uniform-supporting shore, necessarily the smaller one.

Every strictly nested chain of shores in $`\mathcal H`$ has at
most two members, and at most one when $`a=b`$. This is a
simultaneous original-graph restriction. It gives neither a bound
on $`a,b`$ nor a bound on a family of crossing shores.

## Review and scope

The author read the complete saved proof and the cited original
support, pairing and six-port arguments. An independent reader checked
all PRG1--PRG10 and the stated dependencies at SHA-256
7f78adc128f0c92c6ba2bdd8be333fd32fad345f00545e5aa16388ee6869ffd4.
That reader also checked the complete saved PRG11--PRG12 addition
at SHA-256
8f14d53295f61ad7e7f748f8c27f2e25589aefe72131a2a059a3343f4bdf1a5c,
including overlapping original shores, the full-support inclusion
direction and all uniform-state cases. The author read both complete
saved proofs and the final status, scope and navigation changes.
Scoped Markdown, repair idempotence, Pandoc mathematical conversion,
local heading targets, controls, whitespace and EOF checks passed.
The classification above is proved symbolically; a small finite check
was used during development only and supplies no theorem input.
The new result restricts the original six-cut profiles and the sizes
of all fully pairable shores, with an original smaller-cut alternative.
It does not give a uniform core
order, an inherited minimum, or a flow on the original unswitched graph.
