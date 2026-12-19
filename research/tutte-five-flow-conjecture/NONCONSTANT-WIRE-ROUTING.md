# Nonconstant wire sectors with a spare circular route

Assume **both poles are reversed** and lie in **distinct components
of the retained core**. The physical wire order gives a capacitated
network with three disjoint routes between those core components.
Any two correct their modulo-five exchange charges and leave at least
two nonzero base-current choices on every closed wire and at least
one on every open wire.

The resulting joint problem is exact: impose the retained incidence
equations and one affine exclusion for every internal pair edge.
Nonempty individual lists do not prove simultaneous feasibility.
The third route gives three possible two-route corrections; none is
asserted to satisfy the joint problem. No deficiency or order bound
is proved.

Use the [physical pairing](FINITE-WIRE-RESPONSE-CORE.md#2-physical-pairings-and-simultaneous-wire-suppression)
and [touch graph and linear exchange space](PHYSICAL-WIRE-EXCHANGE-GRAPH.md#3-the-touch-graph-and-full-linear-exchange-space).
Retain every original port, repeated endpoint and wire order.
The original simple cubic minimum $`G`$ has girth at least eleven
and is cyclically six-edge-connected, with its
[saved source scope](README.md#target-and-sources).
The core $`K`$ is a cubic multigraph, including loops.

## 1. Ordered offsets and nonzero segment lists

Each removed physical pair $`a`$ is a touch edge directed from its
$`B`$ piece to its $`D`$ piece. Its exchange $`\delta_a`$ is
the sum of the outward $`B`$ currents; the $`D`$ sum is its
negative. The old exchange vector has divergence $`-2`$ at the
$`p`$ core component, $`2`$ at the $`q`$ component and zero
elsewhere modulo five. If the components coincide, their charges
cancel, but the individual retained pole equations remain distinct.

For a prescribed touch circulation $`\delta^*`$, orient each wire
$`w`$, choose a reference original segment and write its currents as

```math
 f_{w,j}=\lambda_w+s_{w,j},\qquad s_{w,\mathrm{ref}}=0.
 \tag{JX1}
```

The segments are indexed in physical order. On passing pair $`a`$,
the offset increases by $`\delta^*_a`$ on a $`B`$ wire and by
$`-\delta^*_a`$ on a $`D`$ wire. The incoming outward current
is minus the previous oriented current, which fixes these signs.
The touch circulation gives closed consistency. An open wire's last
offset is not set to zero.

Its exact list of segment-safe base currents is

```math
 L_w=\mathbb F_5\setminus
       \{-s_{w,j}:j\text{ is an original segment of }w\}.
 \tag{JX2}
```

The old currents lie in two consecutive residues: $`\{1,2\}`$
or $`\{3,4\}`$ on $`B`$, and $`\{2,3\}`$ on $`D`$.
One simple touch path changes a particular wire at zero, one or two
occurrences. If there are two, their changes have opposite signs,
including an open wire grouped into a core vertex: that one wire has
a fixed $`B/D`$ family. Its perturbation is a unit interval or
terminal-segment shift, up to translation of the base current.

Thus a correction by two edge-disjoint simple touch paths gives

```math
 |L_w|\ge3-r_w\ge1,\qquad r_w\in\{0,1,2\},
 \tag{JX3}
```

where $`r_w`$ counts paths touching the wire. An old constant wire
has the stronger bound $`4-r_w`$. This follows by lifting the old
offsets into an integer interval of width one: each path adds width
at most one. At most $`2+r_w`$ residues are forbidden.

The circular routes below need not project to simple touch paths.
They satisfy a stronger bound on closed wires by a different argument.

## 2. Circular contact cuts retain actual component order

Let $`v`$ be a closed-wire touch vertex. For any nonempty proper
union $`X`$ of components of $`T-v`$, label its incident pair
positions one if the other touch endpoint belongs to $`X`$ and
zero otherwise. In their actual cyclic order,

```math
 \#\{\text{label transitions}\}\ge6.
 \tag{TC7}
```

To prove this, assign every retained vertex to its core-component
side. Assign both original vertices of a pair not incident with
$`v`$ to the side of its touch endpoints, which lie in the same
component of $`T-v`$. For a pair incident with $`v`$, use the
side of its other endpoint. This partitions all original vertices
because the closed wire $`v`$ has no retained vertex.

Internal pair edges never cross. Every segment of a wire other than
$`v`$ stays on its one component side. A segment of $`v`$ crosses
exactly at a transition of the circular binary word. Each side
contains the nonempty minimum-degree-two expansion of its touch pieces,
as in [TC1](PHYSICAL-WIRE-EXCHANGE-GRAPH.md#4-exact-physical-expansions-of-touch-shores).
Thus both shores are cyclic, and original cyclic six-edge-connectivity
proves TC7. Girth is not needed here.

The conclusion is vacuous if $`T-v`$ is connected. It does not
by itself prescribe alternating disjoint fans: different components
can interlace through third components.

## 3. A circular network and its exact cut lift

Replace each closed touch vertex by a directed cycle through its
physical contact positions, oriented according to its wire orientation.
Each cycle arc has capacity one. Keep each core-component touch
vertex as one network vertex. Replace every physical touch edge by
two opposite arcs of capacity one between its corresponding positions
or core vertices. Keep parallel physical pairs distinct. Core loops
can be retained and never contribute to a cut.

Let $`U_0`$ be a network shore containing the $`p`$ core and
omitting the $`q`$ core. Let $`\tau`$ count crossing physical
touch edges and $`\kappa`$ its outgoing wire-cycle arcs. Then

```math
 \mathop{\mathrm{cap}}^{+}(U_0)=\tau+\kappa.
 \tag{CR1}
```

Each bidirected crossing contributes one outward arc. On each directed
cycle the numbers of inward and outward crossing arcs agree.

Give every retained original vertex its core vertex's network label.
Give **both** vertices of each removed pair the label of its
$`B`$-side network position or core vertex. This defines an original
vertex shore $`V_{U_0}`$.

Before unifying the pair labels, every position and retained endpoint
of an open wire has its core-component label, so none of its segments
cross. The initial crossing count on closed wires is $`2\kappa`$.
At each of the $`\tau`$ mismatched touch pairs, change its
$`D`$ position to its $`B`$ label. This changes the labels at
two original $`D`$-wire incidences and adds at most two crossing
edges. For an open wire only that physical pair position changes,
not its entire core. Multiple changes on the same original edge
are harmless in this upper bound. Pair edges themselves never cross.
Therefore

```math
 |\delta_G(V_{U_0})|\le2(\tau+\kappa)
                  =2\mathop{\mathrm{cap}}^{+}(U_0).
 \tag{CR2}
```

The two original shores contain all retained vertices of the respective
root core components. Every cubic component has positive even order,
so each shore contains at least two retained vertices.

## 4. Every core-to-core cut has capacity at least three

Suppose $`\mathop{\mathrm{cap}}^{+}(U_0)\le2`$. CR2 gives an original
cut of size at most four. Both shores cannot be cyclic. An acyclic
nonempty shore with $`n`$ vertices and $`c`$ forest components
in a cubic graph has cut size $`n+2c`$. Since both shores already
contain at least two retained vertices, the acyclic shore must have
exactly two vertices, one component and cut size four. It consists
precisely of the two retained vertices of its root core component.
Call that touch vertex $`z`$.

Every pair touching $`z`$ has its original vertices outside this
two-vertex shore. If its other network endpoint had the same label
as $`z`$, the assignment would place the pair inside. Hence every
touch edge incident with $`z`$ crosses the network cut, and there
is no touch loop at $`z`$. In particular

```math
 \deg_T(z)\le\tau\le2.
```

The physical expansion of that core piece has $`k_z=2,t_z=0`$.
TC1 gives order $`2+2\deg_T(z)\le6`$, while its minimum degree
is at least two. It contains an original cycle, contradicting girth
at least eleven. Thus

```math
 \mathop{\mathrm{cap}}^{+}(U_0)\ge3
 \quad\text{for every cut between distinct core components}.
 \tag{CR3}
```

This does not assert capacity three between arbitrary individual
contact positions; one closed-wire position may have outgoing capacity
two.

## 5. Three routes give stronger closed-wire lists

Integral maxflow supplies a value-three flow. Cancel opposite uses
of the same physical touch edge, preserving divergence. Delete
circulation components and decompose the remainder into three simple
directed paths. Every arc still has usage zero or one. No physical
touch pair is used twice or in opposite directions, and the total
usage of each directed wire-cycle arc is at most one.

Choose any two paths. Their signed touch usage $`\zeta`$ has
divergence two at the $`p`$ core, minus two at the $`q`$ core
and zero elsewhere after each closed wire is collapsed. Therefore
$`\delta^*=\delta^{\mathrm{old}}+\zeta`$ is a circulation.
The projected touch walks may revisit closed touch vertices. Each
collapsed core vertex, however, is visited at most once per network
path.

On a closed wire let $`h_j\in\{0,1\}`$ be the selected paths'
usage of the cycle arc corresponding to segment $`j`$. At a
contact let $`j_a`$ be net contact flow out of that wire position.
Network conservation gives
$`h_{\mathrm{next}}-h_{\mathrm{prev}}=-j_a`$.
For $`B`$, $`j_a=\zeta_a`$; for $`D`$,
$`j_a=-\zeta_a`$. The physical current-offset perturbation has
increment $`j_a`$, so

```math
 r_j=-h_j+\text{constant}.
 \tag{CR4}
```

Its width is at most one regardless of the number of visits.
Adding the old width-one offsets gives width at most two, hence

```math
 |L_w|\ge2\qquad\text{on every closed wire}.
 \tag{CR5}
```

An old constant closed wire has at least three choices.

On an open wire, each selected path visits its collapsed core at
most once, so the interval/suffix proof of JX3 still applies:

```math
 |L_w|\ge1\qquad\text{on every open wire}.
 \tag{CR6}
```

The sharper $`3-r_w`$, or old-constant $`4-r_w`$, remains valid.
There are three possible pairs of the three routes. No joint
feasibility is asserted for any of them.

## 6. Literal retained equations, including core loops

For every incidence $`h=(v,w)`$ of an oriented open wire, let
$`\iota_h=1`$ at its initial end and $`-1`$ at its terminal
end. A loop has two separate incidences with opposite signs. Let
$`j(h)`$ denote the actual endpoint segment. Its outward current is
$`\iota_h(\lambda_w+s_{w,j(h)})`$. The uncorrected equations are

```math
 \sum_{h\ni v}\iota_h\lambda_w
 =b_v:=-\sum_{h\ni v}\iota_h s_{w,j(h)}.
 \tag{JX4}
```

Thus $`A_K\lambda_{\mathrm{open}}=b`$ for the usual incidence
matrix. A loop column is zero, but its offset contribution to
$`b`$ need not vanish and must not be dropped.

On each core component the sum of $`b`$ is zero, precisely by
the touch circulation. A spanning tree therefore solves JX4 over
$`\mathbb F_5`$ without lists: choose all nontree and loop variables
and solve the tree variables from leaf conservation. This does not
put those tree values in $`L_w`$.

If the poles are in one component, the old exchange is already a
circulation and these exact equations still apply. Their two individual
retained vertex equations remain distinct. The circular routing theorem
does not claim a route between a vertex and itself after contraction.

## 7. Every deleted-pair exclusion is retained

Label the original vertices of pair $`a`$ by $`u_a,v_a`$.
Its $`B,D`$ ports at $`u_a`$ lie on actual segments
$`j_B(a),j_D(a)`$. Let $`\epsilon_{a,B},\epsilon_{a,D}`$
be plus one if that wire orientation points out of $`u_a`$ on
the segment, and minus one if it points into it. Put

```math
 c_a=\epsilon_{a,B}s_{B,j_B(a)}
       +\epsilon_{a,D}s_{D,j_D(a)}.
```

The internal edge current directed from $`u_a`$ to $`v_a`$ is

```math
 h_a=-\epsilon_{a,B}\lambda_B-\epsilon_{a,D}\lambda_D-c_a.
 \tag{JX5}
```

It is nonzero exactly when

```math
 \epsilon_{a,B}\lambda_B+\epsilon_{a,D}\lambda_D\ne-c_a.
 \tag{JX6}
```

The two outer exchange sums are opposite, so JX5 also gives conservation
at $`v_a`$. Both signs and offsets must use the **same original
vertex** $`u_a`$; mixing its $`B`$ port with the other vertex's
$`D`$ port gives the wrong exclusion.

Different open wires and repeated endpoints remain distinct. Repeated
constraints between the same wire variables may have different affine
constants; all remain.

The system JX2, JX4 and JX6 is exactly equivalent to a nowhere-zero
flow in the specified sector $`\delta^*`$. A solution supplies
all original segment and pair currents and every vertex equation.
Conversely a flow in that sector gives the listed base currents.
The correspondence is bijective with the stated orientations.
The assumed counterexample therefore makes this joint system
infeasible; deriving a contradiction requires more than its separate
list and linear-space assertions.

## 8. Rerouting changes the entire joint problem

Let $`\xi`$ be a touch circulation, for example the difference
between two correcting route choices, and replace $`\delta^*`$
by $`\delta^*+\xi`$. With references fixed, propagate

```math
 r_{\mathrm{next}}-r_{\mathrm{prev}}
 =\begin{cases}
 \xi_a&B,\\-\xi_a&D.
 \end{cases}\tag{JX7}
```

Then $`s^{\mathrm{new}}=s+r`$ and

```math
 \begin{aligned}
 L_w^{\mathrm{new}}
 &=\mathbb F_5\setminus\{-s_{w,j}-r_{w,j}:j\},
 \\ b_v^{\mathrm{new}}
 &=b_v-\sum_{h\ni v}\iota_h r_{w,j(h)},
 \\ c_a^{\mathrm{new}}
 &=c_a+\epsilon_{a,B}r_{B,j_B(a)}
         +\epsilon_{a,D}r_{D,j_D(a)}.
 \end{aligned}\tag{JX8}
```

A constant shift on a wire is absorbed by translating its base variable.
Improving one list may still violate a retained equation or pair
exclusion. CR5–CR6 hold for the selected circular-route constructions,
not arbitrary added circulations.

The original [four-objective minimum](POLE-REVERSAL-SURPLUS-EXCLUSION.md#1-refine-the-minimum-while-retaining-both-original-objectives)
is not bypassed. To compare an intermediate state with it, one must
check the corrected allocation class and the earlier negative-family
and flexible-edge objectives before its matching and pole objectives.
JX8 proves no such improvement. A feasible uncorrected joint system
would instead directly give the forbidden original flow.

## Written-proof review

The coordinating and independent three-flow reviewers read the complete
actual JX1–JX8, TC7 and CR1–CR6 drafts. They checked the grouped-core
signs, loop offsets, same-vertex pair exclusions, exact sector bijection,
all rerouting terms, circular contact partition, original-cut lift and
tiny-forest contradiction. They also checked cancellation before route
decomposition, all family signs and both nonzero-list bounds.

The author reread the entire saved proof and both navigation diffs.
Both independent reviewers then read and passed the complete saved
proof and navigation, verifying the physical hashes and local targets.
Scoped Markdown, repair-idempotence, control-byte, EOF, link and whitespace
checks passed. No numerical test, formal verification, simultaneous
feasibility or order bound is claimed.
