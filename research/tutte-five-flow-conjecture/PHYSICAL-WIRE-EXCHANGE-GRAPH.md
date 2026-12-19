# Physical wire exchanges and their small cuts

For the actual paired-wire construction with **both poles reversed**,
the full linear exchange space maps onto the circulation space of a
connected touch multigraph. This statement allows zero currents.
The old allocation has alternating exchange defects on every wire.

The original graph gives a further restriction: the touch graph has
no nontrivial cut below three, every three-edge cut lifts to an actual
cyclic six-edge cut, and every closed-wire vertex has degree at least
six. A lifted six-cut is not automatically reducible. Neither the
linear construction nor these restrictions bound the original order.

Use the [physical pairing and port suppression](FINITE-WIRE-RESPONSE-CORE.md#2-physical-pairings-and-simultaneous-wire-suppression),
retaining every physical wire order. The original minimum $`G`$ is
simple, cubic, connected, cyclically six-edge-connected and has girth
at least eleven, with the [saved source scope](README.md#target-and-sources).
Write $`S,U`$ for selected and unselected vertices, whose ordinary
allocation totals are two and seven. The poles $`p,q`$ have corrections
plus one and minus one. Let $`P`$ be the disjoint removed physical
pairs, $`K`$ the retained cubic multigraph, $`k=|V(K)|`$ and
$`b=|E(K)|=3k/2`$.

## 1. Exact integral exchange increments

Every removed vertex is ordinary and has $`B`$ degree two. Its
$`D`$ allocation is zero in colour $`S`$ and three in colour $`U`$.
The two outer $`B`$ allocations at a removed pair sum to one for
$`SS`$, five for $`UU`$ and three for opposite colours: add the
vertex totals and subtract the two $`D`$ allocations and internal
pair total three.

For tail allocation $`y`$ along an oriented $`B`$ wire, the incoming
outer allocation is $`3-y_{\mathrm{prev}}`$. Thus

```math
 y_{\mathrm{next}}-y_{\mathrm{prev}}
 =\begin{cases}
 -2&SS,\\2&UU,\\0&SU\text{ or }US.
 \end{cases}\tag{XB1}
```

Parity is fixed along the wire, so its old values lie in either
$`\{0,2\}`$ or $`\{1,3\}`$. Nonzero increments alternate:
$`SS`$ and $`UU`$ pairs alternate in physical order.

Along an oriented $`D`$ wire the old tail allocation $`z`$ is
zero or three, and

```math
 z_{\mathrm{next}}-z_{\mathrm{prev}}
 =\begin{cases}
 -3&SS,\\3&UU,\\0&SU\text{ or }US.
 \end{cases}\tag{XB2}
```

The same alternation holds. Every closed wire has equally many
$`SS`$ and $`UU`$ pairs; on an open wire their counts differ
by at most one.

Use outward current $`f=2x-3\pmod5`$. Let $`\delta`$ be the
sum of the two outward $`B`$ currents at a removed pair. Its
$`D`$ sum is $`-\delta`$, since the removed vertices have zero
modulo-five divergence. Hence

```math
 \delta=\begin{cases}
 1&SS,\\-1&UU,\\0&SU\text{ or }US.
 \end{cases}\tag{XB3}
```

Zero-exchange pairs cannot be ignored when currents change: their
internal edges can become zero.

## 2. Defect chains retain every physical segment

Make one node for each same-colour removed pair, with one $`B`$
and one $`D`$ port. On each closed wire pair successive nonzero
occurrences in cyclic order, choosing either adjacent pairing.
On an open wire pair them in linear order, leaving one end occurrence
unpaired if their number is odd. Every connection joins $`SS`$ to
$`UU`$. Keep its entire intervening physical segment.

The resulting bipartite multigraph has maximum degree two, one possible
connection per port, no loops and possibly parallel $`B/D`$ connections.
Its components are circuits, paths and isolated nodes; an isolated
node is a path with two unpaired ports. If $`q_0`$ counts unpaired
ports, then

```math
 q_0\le b,\qquad q_0\equiv0\pmod2,\qquad
 \#\{\text{path components}\}=\frac{q_0}{2}
 \le\left\lfloor\frac b2\right\rfloor.\tag{XB4}
```

Closed wires contribute none and open wires at most one each.
Circuit counts and segment lengths remain unbounded. This decomposes
the old defects without changing the original pairing or allocation;
it does not authorize cancelling a circuit.

## 3. The touch graph and full linear exchange space

Let $`t=|P|`$, let $`\ell`$ count closed wires and let $`c`$
count components of $`K`$. The touch multigraph $`T`$ has one
vertex for each closed wire and one for each component of $`K`$,
the latter representing all its open wires. Every removed pair gives
an edge directed from its $`B`$ piece to its $`D`$ piece.
Retain a loop if both are in the same core component. Distinct physical
pairs remain distinct edges.

All pieces are nonempty. Following an original walk through its wire
ports and pairs gives a walk between the corresponding touch pieces.
Thus $`T`$ is connected, including the one-vertex case, and

```math
 |V(T)|=\ell+c,\qquad |E(T)|=t,\qquad
 \beta(T)=t-\ell-c+1.\tag{XB5}
```

Take an uncorrected $`\mathbb F_5`$ flow of $`G`$,
**allowing zero values**, and record each pair's $`B`$ port sum.
On a closed wire its segment equations sum to zero. At a core-component
vertex, the retained conservation equations give zero as well.
Thus these sums form a circulation on $`T`$.

Conversely, take any circulation on $`T`$. Propagate currents along
each physically ordered wire with its prescribed exchange increments.
A closed wire is consistent and has one free base current.
An open wire has one base current and a known endpoint difference.
Retained conservation is therefore the ordinary incidence system of
$`K`$ with a prescribed right-hand side. On every component its sum
is zero, exactly by the touch circulation condition, so a spanning tree
solves it. At each removed pair its internal current is forced;
the exchange definition ensures conservation at its second vertex too.
This proves surjectivity, with zeros still allowed.

The kernel is the complementary-current linear sector, of dimension
$`b-k+c+\ell`$: it has the ordinary flow space of $`K`$ and
one free current per closed wire. Since $`G`$ has $`k+2t`$
vertices and $`b+3t`$ edges, its connected flow space has dimension
$`b-k+t+1`$. The difference is $`\beta(T)`$.

For the old corrected allocation, touch divergence at a core component
is minus its retained vertex divergence modulo five. Only components
containing $`p`$ or $`q`$ can have nonzero values, respectively
$`-2`$ and $`2`$; these cancel if both poles lie in one component.
Integer defect-count representatives at other components may be
nonzero multiples of five. No integer two-source assertion is made.

## 4. Exact physical expansions of touch shores

For nonempty proper $`X\subset V(T)`$, let $`m=|\delta_T(X)|`$,
counting parallel edges separately and excluding loops. Let $`k_X`$
count retained vertices in its core pieces and $`t_X`$ count
touch edges entirely within $`X`$, including loops.

Construct a literal edge-subgraph $`G_X`$ of $`G`$: include all
original edges of represented wires, all represented retained vertices,
and both vertices and the internal edge of every pair touched by an
included wire. Internal pairs contribute both wire families; boundary
pairs contribute only their inside family.

Retained vertices and internal-pair vertices have degree three in
$`G_X`$. At each boundary pair both vertices have degree two:
their internal pair edge and their inside-wire incidence. Thus
$`G_X`$ is nonempty with minimum degree two. The exact counts are

```math
 \begin{aligned}
 n_X&=k_X+2t_X+2m,
 \\e_X&=\frac32k_X+3t_X+2m,
 \\a_X:=e_X-n_X&=\frac{k_X}{2}+t_X.
 \end{aligned}\tag{TC1}
```

The selected wire edges have $`3k_X+4t_X+2m`$ endpoints, using
two each. Add the $`t_X+m`$ internal pair edges to obtain the
edge count. This allows edges between boundary pairs and requires
neither inducedness nor connectedness.

Every cubic component of $`K`$ has even order, including with
loops. Hence $`k_X,n_X`$ are even. Minimum degree two supplies
an actual cycle of the original simple graph. Girth at least eleven
therefore yields

```math
 n_X\ge12,\qquad a_X\ge6-m.\tag{TC2}
```

These conclusions apply to either touch shore.

## 5. Small touch cuts lift to cyclic original cuts

Put $`Y=V(T)\setminus X`$. The expansions overlap at precisely
the $`2m`$ boundary-pair vertices and share precisely their
$`m`$ internal pair edges. Every original wire edge belongs to
exactly one expansion.

Let $`W_0`$ be those boundary-pair vertices. In $`G_Y`$ their
incident edges consist of the $`m`$ pair edges and at most
$`2m`$ distinct wire edges. The latter bound counts incidences
and allows edges joining two vertices of $`W_0`$. Deleting
$`W_0`$ therefore removes at most $`3m`$ edges. On the
complementary original vertex shore,

```math
 \begin{aligned}
 |V(G_Y-W_0)|&=k_Y+2t_Y=2a_Y,
 \\|E(G_Y-W_0)|-|V(G_Y-W_0)|&\ge a_Y-m.
 \end{aligned}\tag{TC3}
```

For $`m\le3`$, TC2 gives $`a_Y\ge6-m\ge3`$. The remainder
has at least six vertices and edge-minus-vertex count at least
$`6-2m\ge0`$. It contains a cycle, since a nonempty forest
has fewer edges than vertices.

The shore $`V(G_X)`$ already contains a cycle. Its only possible
crossing incidences are the two outside-wire incidences at each
boundary pair. A return to another boundary-pair vertex only reduces
the cut. Hence

```math
 |\delta_G(V(G_X))|\le2m.\tag{TC4}
```

Both original shores are nonempty and cyclic, so original cyclic
six-edge-connectivity gives

```math
 6\le|\delta_G(V(G_X))|\le2m.\tag{TC5}
```

A nontrivial touch cut cannot have size one or two. A three-edge
touch cut lifts to a cyclic six-edge cut of $`G`$. In that case
all six possible outside incidences cross; none returns to a
boundary-pair vertex on the expanded shore.

If $`T`$ has at least two vertices, it is thus three-edge-connected.
Loops do not affect this statement. This uses physical expansions,
not the abstract support quotient.

## 6. Closed-wire degree and the remaining nonzero condition

A closed-wire touch vertex has no loop: its opposite wire family is
different, and only core pieces group different wires together.
For its degree $`d`$, the original wire edges and internal pair
edges form a connected two-regular subgraph with $`2d`$ vertices
and edges. A pair has only one connection of the given family,
so no vertex repeats except the closing endpoint. This is an
actual cycle of $`G`$, and girth at least eleven implies

```math
 \deg_T(v)\ge6\qquad
 \text{for every closed-wire vertex }v.\tag{TC6}
```

Core-component vertices have not been assigned this stronger degree
bound. Their number, wire lengths and the leaf deficiency remain
unbounded.

Cancelling a touch circulation may create zero currents on wire
segments or internal pair edges, including old zero-exchange pairs.
XB4 does not prevent this. Nor does a lifted cyclic six-cut automatically
give a replacement with the same response; the
[earlier six-cut analysis](README.md#target-and-sources)
retains its graph-realization gate. A nonzero correction or a valid
deficiency-reducing operation remains to be proved.

A [nonconstant circular-routing continuation](NONCONSTANT-WIRE-ROUTING.md)
uses the physical contact order to obtain three disjoint routes between
distinct core components. Any two correct their exchange charges and
leave at least two nonzero base choices on each closed wire and one on
each open wire. The exact retained equations and internal-pair exclusions
remain joint conditions; their simultaneous feasibility is not proved.

## Written-proof review

The coordinating and independent three-flow reviewers read both full
actual drafts, XB1–XB5 and TC1–TC6. They checked the integral increments,
physical defect pairing, linear surjection and kernel, modulo-five pole
convention, all expansion and overlap counts, both cyclic shores and
the closed-wire cycle. The physical suppression, saved girth and exact
original-minimum connectivity hypotheses were reopened for review.

The author reread the entire saved proof and both navigation diffs.
Both independent reviewers then read and passed the complete saved
proof and navigation, with the physical hashes and local targets checked.
Scoped Markdown, repair-idempotence, control-byte, EOF, link and whitespace
checks passed. No numerical test, formal verification, nonzero-flow
conclusion or order bound is claimed.
