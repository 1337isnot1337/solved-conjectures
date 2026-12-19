# Weighted rooted basin tensors and physical connector paths

**Reviewed partial research, 2026-12-01.** Normalized signed basin polynomials give a stronger sufficient condition for a complete physical exchange. Their actual support span controls the rank; first-moment cancellation can raise a star factor to augmentation order two. At a minimum of the full weak-class potential, every choice of overlapping port connectors forms a path forest, and no directed selected path reconnects distinct labels in one connector component. Arbitrarily long connector paths have a two-state transfer that also accounts for their canonical incoming basin responses.

All physical ports and unused incidences remain. The argument does not force the numerical inequality, eliminate disconnected port overlaps or bound the actual attachment support and original order. The [original conditional source gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates) remain.

The [all-choice continuation](ALL-CHOICE-ACYCLICITY-AND-INCOMING-FUSION.md) gives simultaneous directed separation for one-pair overlaps and an incoming fusion of two physical roots. Disjoint fusion choices, three-way junctions and actual support rank remain unresolved. The [three-root continuation](THREE-ROOT-FUSION-AND-RANK-GAIN.md) eliminates two actual head coordinates and absorbs terminal incoming paths, with an exact gain against a fixed old sector; it still requires a physical fusion packing.

The [recursive private-core continuation](PRIVATE-CORE-HEAD-ELIMINATION.md)
preserves three physical socket families through repeated fusions and
balanced selected sharing. It removes every shared double head and
every full two-plus-one-plus-one head with nondecreasing weighted
excess against a compatible initial sector. The remaining three-way
blocks, single memberships and attachment rank are not bounded.

## 1. Physical data and active basin states

Use the [actual weak class and full-class potential](SELECTED-RELAY-RANK-AUGMENTATION.md#1-the-actual-weak-class-and-orientation), the [physical path convention](SELECTED-RELAY-RANK-AUGMENTATION.md#8-physical-path-columns-remove-relay-interior-rank-cost), and the [rooted quintic exchange](DIRECTED-EXCESS-CORE-EXCHANGE.md#9-rooted-full-quintic-merges-outside-the-core). Fix its actual orientation D.
In particular R is the minimum negative shore, R is unselected and
D-outclosed, p is in R, q is in the common exterior, and every
selected vertex except q has indegree at most one and outdegree at
most four. Its divergence in any physical subgraph therefore lies
in $`[-1,4]`$; a divergence divisible by three is zero or three.

Choose a nonempty candidate set $`P_0`$ of eligible vertices in R, with
all three original exterior ports. Keep only candidates whose ports
have a selected-to-port route avoiding q, as supplied by the [physical basin construction](SELECTED-RELAY-RANK-AUGMENTATION.md#3-three-arms-with-at-most-three-exceptional-candidates). At
most three original candidates were discarded. This removes no edge
or vertex of the original graph.

For an unselected entry edge of R, its BA predecessor basin is an
actual finite tree oriented toward that particular entry edge.
Different physical entry edges have disjoint basins. Every basin
vertex has one outgoing edge. It is either an ordinary quintic,
with four incoming edges, or a majority owner of degree four,
with three incoming edges. Its incoming edges originate either
in a child basin vertex or at a selected vertex. There are no
minority owners and no q inside a basin. Every boundary entry tail
is selected. A direct selected port is treated as a one-edge arm.

A selected entry edge from q is disabled. At each other selected
entry edge, the active state uses that physical edge. At an ordinary
unselected vertex an active state uses its outgoing edge and either:

* exactly one incoming edge, with an active state in that child; or
* all four incoming edges, with active states in all four children.

The first possibility is a literal neutral relay; the second uses
all five physical incidences and is a QM quintic merge. At a majority
owner only the first possibility is allowed. Inactive child branches
contribute no chosen edges. Every active basin vertex has a directed
chosen path to its original root port. All chosen physical edges are
distinct; children have disjoint unselected interiors. Selected tails
may coincide but their entry edges remain distinct.

An active basin state with b full quintic merges uses exactly

```math
\#\{\text{selected entry incidences}\}=1+3b.\tag{BT1}
```

This follows by induction: a one-child relay preserves the count;
a four-child merge replaces four counts $`1+3b_i`$ by
$`4+3\sum b_i=1+3(1+\sum b_i)`$. Direct ports have b=0.
An active three-port star at v in $`P_0`$ therefore uses
3+3b selected entries and exactly those three original ports at v.

## 2. Normalized signed active polynomials

Let $`V_*`$ contain every selected tail permitted in the chosen states,
and later every endpoint of a selected relay path. It avoids q.
Write $`H=\mathbb F_3^{V_*}`$ additively and let $`X^a`$ denote the group algebra
basis element attached to a in H. Labels are selected vertices;
distinct physical entry edges at the same tail have the same label.

Associate $`X^{e_s}`$ to an enabled selected entry edge at s, and zero
to a disabled edge. Work upward through each actual basin tree.
For child active polynomials $`F_i`$, every permitted one-child term is
$`F_i`$. At an ordinary vertex with all four children enabled the
additional permitted term is $`F_1F_2F_3F_4`$. Each chosen term is
exactly one legal active state of that subtree after expansion.
Assign coefficients in $`\mathbb F_3`$ to these terms; zero coefficients merely
omit choices. Require that the resulting active polynomial has
augmentation one, where augmentation sends every $`X^a`$ to one.

This normalization is always possible for every good root port.
Inductively declare a child enabled precisely when it has a q-free
active state, and normalize its polynomial to have augmentation one.
With m enabled children, choose one-child coefficients summing to
one if the full merge is unavailable. If desired, all enabled
one-child coefficients can be nonzero: for m=1,2,3 use respectively
(1),(-1,-1),(-1,1,1), up to permutation. With four enabled children
at an ordinary vertex one may use

```math
F=-F_1+F_2+F_3+F_4-F_1F_2F_3F_4,\qquad\mathop{\mathrm{aug}}(F)=1.\tag{BT2}
```

Thus every legal one-child choice and the full merge can occur
with nonzero coefficient. No assertion is made that every expanded
monomial survives cancellation. An enabled direct port is already
normalized. The good-port hypothesis guarantees an enabled root.

More general normalized coefficient choices are allowed below.
Let $`A_e`$ be the resulting active polynomial for port e. Every
monomial has coordinate sum one in $`\mathbb F_3`$, by BT1. Its nonzero
coefficient is the signed sum of legal physical active states.

For v in $`P_0`$ with three physical ports define

```math
B_v=\prod_{e\text{ a port of }v}A_e.\tag{BT3}
```

Then $`\mathop{\mathrm{aug}}(B_v)=1`$ and every monomial exponent has coordinate sum
zero. All states represented by $`B_v`$ use all three ports at v.
Distinct candidates have disjoint unselected basin interiors.

## 3. Selected paths and the actual group algebra

Choose physical positive-length directed paths among selected
vertices avoiding q, as in PC. Their interiors are pairwise disjoint,
avoid $`V_*`$, and contain no selected entry tail permitted in Section 2.
Distinct paths share only endpoints and no physical edge. They use
no basin edge, since every basin edge has an unselected end, except
that direct ports end in R. Closed based paths are permitted.

The endpoint multigraph has indegree at most one. It is a directed
pseudoforest. Omit one permitted path from each cycle of odd PATH
length; retain its even cycles. Call the remaining path family $`F_*`$.
Let $`e_*`$ be its even-cycle count. As before, these omissions change
only the permitted support, not the original graph or its cut data.
For a permitted path from x to y put $`a_f=e_x-e_y`$.

Let W be the $`\mathbb F_3`$-linear span of all monomial exponents with nonzero
coefficients in all $`B_v`$ and all $`a_f`$. It is a subspace of H, and all
its vectors have coordinate sum zero. Set $`r=\dim W`$. We now work in
$`\mathbb F_3[W]`$ with augmentation ideal I. Choosing a basis of W identifies
this algebra with

```math
\mathbb F_3[W]\cong\mathbb F_3[y_1,\ldots,y_r]/(y_1^3,\ldots,y_r^3),\qquad I=(y_1,\ldots,y_r).
```

In particular $`I^{2r+1}=0`$. Fix positive integers $`\nu_v`$ for which

```math
1-B_v\in I^{\nu_v}.\tag{BT4}
```

If $`B_v=1`$, its factor is zero and any positive $`\nu_v`$ is valid.
Every other normalized $`B_v`$ supplies at least $`\nu_v=1`$.

## 4. Weighted-order forcing and its literal reconstruction

The sufficient condition is

```math
\sum_{v\in P_0}\nu_v+|F_*|>2r.\tag{BT5}
```

Under BT5 the following product is zero in $`\mathbb F_3[W]`$:

```math
\prod_{v\in P_0}(1-B_v)\prod_{f\in F_*}(1-X^{a_f})=0.\tag{BT6}
```

Examine its identity coefficient. Terms selecting no star factor
are precisely the signed binary zero-sum subsets of selected path
columns. Their physical interiors have divergence zero. At endpoints
the divergence is divisible by three and lies in $`[-1,4]`$, hence is
zero or three. Total divergence zero forces all of them to be zero.
As endpoint indegrees are at most one, these supports are unions of
the retained even directed cycles. Their total signed coefficient is

```math
2^{e_*}\ne0\quad\text{in }\mathbb F_3.\tag{BT7}
```

Since BT6 is zero, some identity term selects a nonempty set of
star factors. Choose a nonzero contributing monomial from every
selected $`B_v`$ and one legal physical state represented by it.
The factors for distinct stars use disjoint basin interiors and
distinct root ports; their only possible overlaps are selected tails.
They share no physical edge with one another or the selected paths.
Consequently the chosen monomials have a simultaneous physical
realization. Cancellation of coefficients cannot create an illegal
state: a surviving monomial has at least one legal contributing
state, and cross-star compatibility follows from the disjointness.

Let $`P_R`$ be the selected candidates, $`P_U`$ the full quintic merge
vertices, and J the union of their chosen physical states and paths.
At $`P_R`$ the divergence is -3 and all three original ports are used.
At $`P_U`$ the divergence is -3 and all five original incidences are
used. Every other unselected support vertex is a neutral relay.
At every selected vertex the exponent identity gives divergence
zero modulo three, so the actual divergence is zero or three.
Let Q be the selected vertices of divergence three. Integer
summation gives $`|Q|=|P_R|+|P_U|>0`$. Every other nonisolated selected
vertex is a one-in, one-out relay, because its indegree is at most
one. No support vertex is q, and no internal R edge is chosen.

It remains to prove QM rootedness, rather than impose it afterward.
All active unselected vertices have a directed chosen path to $`P_R`$.
So does every selected vertex incident with an active basin entry
or direct port. Let $`Z_0`$ be the support vertices with no directed
J path to $`P_R`$. These are selected vertices. No J edge leaves $`Z_0`$,
by its definition. Summing their nonnegative divergences yields

```math
0\le\sum_{v\in Z_0}\mathop{\mathrm{div}}_J(v)=-e_J(V\setminus Z_0,Z_0)\le0.
```

Thus every such divergence is zero and no edge enters $`Z_0`$. Since
these are nonisolated selected vertices with indegree at most one,
they form isolated neutral directed cycles. Delete those components.
All remaining support vertices now have a directed J path to $`P_R`$.
The support satisfies every QM hypothesis. Its reversal gives

```math
\Delta\Psi\le-2(c_{P_R}+|P_U|+|T_U|)\le-2.\tag{BT8}
```

All unused original incidences remain. At a full-class $`\Psi`$ minimum,
BT5 is therefore impossible for every normalized basin system and
permitted selected path system above.

## 5. A computable second-order improvement

For a normalized polynomial $`A=\sum_a c_aX^a`$ in $`\mathbb F_3[H]`$, define its
first moment $`\mu(A)=\sum_a c_a\,a`$ in H. Multiplication satisfies
$`\mu(AB)=\mu(A)+\mu(B)`$ when both augmentations are one. Thus

```math
\mu(B_v)=\sum_{e\text{ a port of }v}\mu(A_e).\tag{BT9}
```

The canonical identification $`I/I^2`$ with W sends $`X^a-1`$ to a.
It follows exactly that

```math
\sum_e\mu(A_e)=0\quad\Longrightarrow\quad1-B_v\in I^2.\tag{BT10}
```

This requires no choice of a single physical arm per port.
The moments can be computed recursively from the finite basin
polynomials. At an ordinary four-child vertex a normalized choice
$`F=\sum_i\alpha_iF_i+\gamma\prod_iF_i`$ has

```math
\mu(F)=\sum_i(\alpha_i+\gamma)\mu(F_i),\qquad\sum_i\alpha_i+\gamma=1.
```

The resulting moment coefficients sum to one in $`\mathbb F_3`$. The actual
support and its signed coefficients, not just those moments, must
still be used in BT3--BT6. Moment cancellation alone is not a
physical packet.

With k candidates satisfying BT10 and the others given order one,
the directly usable sufficient condition becomes

```math
|P_0|+k+|F_*|>2r.\tag{BT11}
```

The rank r is the span of the actual polynomial support exponents
and path columns, not merely the rank of the first moments.
Higher augmentation orders may be used only after verifying BT4.

For an algebraic illustration, suppose two candidates each have
q-free arm alternatives at their three ports with respective tail
sets containing {a,b}, {b,c}, {c,a}. Ignore other available entries
and use for each candidate

```math
A_1=X^{e_b},\qquad A_2=-X^{e_b}-X^{e_c},\qquad A_3=X^{e_c}.
```

All three augmentations are one. Put $`z=X^{e_b-e_c}`$. Then
$`B_v=-z-z^{-1}`$, and $`1-B_v=1+z+z^2=(z-1)^2`$ in $`\mathbb F_3[z]/(z^3-1)`$.
With no selected paths, W has rank one and each star factor has
order two. The two factors force a physical packet by BT5.
By contrast, two fixed nonzero star columns on this rank-one
support do not satisfy the old strict count $`2>2r`$. This illustrates
a strict improvement of the sufficient criterion under the stated
arm-availability hypothesis; it does not assert that this pattern
occurs in a minimal counterexample or construct a global source.

The overall forcing gap remains. Normalized polynomial support can
have large rank, and no argument here guarantees enough first-moment
cancellations or higher-order factors. The theorem supplies a larger
nonvanishing mechanism with literal rooted exchanges; it does not
bound graph order or prove the original three-flow conjecture.

## 6. The actual three port-entry sets

Use BT's weak source, orientation D, q-free predecessor basins, and
eligible candidates in R. For a physical port e let $`L_e`$ be the set
of selected vertices other than q with an actual entry edge into
its basin, or the singleton tail for a direct selected port.
An entry edge followed by the unique basin path is a physical arm.
These are nonempty sets for every good candidate. Two occurrences
of the same selected tail at different ports use different outgoing
physical edges, because the basins and direct ports are disjoint.

For a candidate v with ports $`e_1,e_2,e_3`$, let its overlap graph have
these three PORTS as vertices, adjacent when their L sets intersect.
Suppose this graph is connected. Choose a length-two spanning path,
relabel the ports accordingly, and choose

```math
a\in L_1\cap L_2,\qquad b\in L_2\cap L_3.\tag{BC1}
```

If $`a=b`$, there is an actual one-candidate packet: take one arm from a
at each of the three ports. It has divergence $`+3`$ at a, divergence $`-3`$
at v, and neutral unselected interiors. It is rooted and satisfies
DR, contradicting minimum $`\Psi`$. Thus at that minimum every choice
in BC1 has $`a\ne b`$. In particular no candidate has a common tail
in all three sets.

Fix actual entry edges and arms for the four availability statements
in BC1. The two arms at the middle port may share an unselected
suffix; they are ALTERNATIVES and never used together below.
The three different port basins are disjoint.

Use the fixed a arm at port 1 and b arm at port 3. At port 2 choose its
a arm or its b arm. These two actual states have selected-entry
multiplicities respectively

```math
2e_a+e_b,\qquad e_a+2e_b.\tag{BC2}
```

Their only unselected vertices are neutral relays. Every state uses
all three physical ports at v and is rooted at v.

The normalized middle-port polynomial $`-X^{e_a}-X^{e_b}`$ is permitted
by BT's LOCAL recursion, not only by an arbitrary formal linear
combination. Follow the two entry paths to their first common basin
vertex, assign coefficients -1,-1 to the two relevant child branches
there, and choose the unique relevant child at every other traversed
vertex. No full merge is used. This yields precisely that polynomial.
If the middle port were direct it could not offer distinct a,b.
Hence with the two fixed outside ports the normalized star is

```math
B_v=-X^{e_a-e_b}-X^{e_b-e_a},\qquad1-B_v=(X^{e_a-e_b}-1)^2.\tag{BC3}
```

## 7. Every simultaneous connector choice is a path forest

For any collection of connected-overlap candidates make choices BC1
independently and form a multigraph K on their selected labels.
The edge a--b is tagged by its candidate and all four fixed physical
entry choices. Parallel edges remain distinct; loops have already
been excluded by the immediate packet above.

Each incidence of a connector edge at a selected vertex s needs TWO
distinct outgoing physical edges at s: one into its outer port and
one into its middle port. Availability edges for different candidates
are distinct, since different R ports have disjoint basins, and a
direct port has its own physical edge. All these edges point out of s.
The actual selected outdegree away from q is at most four. Therefore

```math
2\deg_K(s)\le\mathop{\mathrm{out}}_D(s)\le4,\qquad\deg_K(s)\le2.\tag{BC4}
```

This counts the two AVAILABLE edges, not merely the edges selected
in one of the alternative states. It remains valid if selected
labels occur repeatedly in other unused parts of the graph.
A selected minority owner has outdegree three, so its connector degree
is at most one.

Suppose K contains a cycle, including a two-edge parallel cycle.
Orient this connector cycle cyclically. For every candidate on it
choose the state in BC2 contributing one unit at the tail and two
units at the head. Each selected vertex on the cycle receives
exactly three selected-entry incidences, from two different
candidate stars. Distinct stars use disjoint unselected interiors;
all chosen physical edges are distinct. Their common selected tails
have exactly three outgoing J edges and no incoming J edge.
Thus their union is a literal rooted DR support: all chosen R
candidates have divergence $`-3`$, all cycle labels have divergence $`+3`$,
and all other vertices are neutral unselected relays. It avoids q
and chooses no internal R edge. The saved DR potential inequality
is strictly negative, contradicting minimum $`\Psi`$.

Consequently, for EVERY simultaneous choice BC1,

```math
K\text{ is a disjoint union of paths and isolated vertices}.\tag{BC5}
```

Equivalently BC3 and BT give the same contradiction: the cycle's
candidate factors have total augmentation order twice its edge
count, exceeding twice the rank of its incidence span. The direct
physical proof above makes the conclusion independent of that
algebraic shortcut. Neither proof bounds the number or length of
the remaining connector paths.

## 8. Exact restricted response of a whole connector path

Fix a nontrivial path $`v_0v_1\cdots v_m`$ in K, with m candidate
edges and all their tagged availability data. Select EVERY one of
those m candidates. At each candidate allow just its two BC2 states.
Choose no selected-to-selected edge, and require divergence zero
modulo3 at the internal selected labels $`v_1,\ldots,v_{m-1}`$.

Each internal label receives one or two entry incidences from each
of its two adjacent stars. Their sum is two, three or four, so the requirement
forces exactly one adjacent contribution one and the other two. It
propagates along the entire path. There are exactly two choices of
state pattern, with endpoint-entry multiplicities

```math
(1,2)\text{ or }(2,1)\quad\text{at }(v_0,v_m).\tag{BC6}
```

Every internal selected label has actual divergence $`+3`$, every chosen
candidate has divergence $`-3`$, and all unselected support vertices are
one-in/one-out relays. In particular the path has m roots and m-1
internal selected positive-divergence vertices, leaving exactly
three units at its two endpoints. All its support has a directed
path to one of its chosen R roots.

The path's two-state normalized polynomial on its named endpoints is

```math
\begin{aligned}B_{\mathrm{path}}&=-X^{e_{v_0}-e_{v_m}}-X^{e_{v_m}-e_{v_0}},\\1-B_{\mathrm{path}}&=(X^{e_{v_0}-e_{v_m}}-1)^2.\end{aligned}\tag{BC7}
```

This is obtained by retaining the two valid physical patterns and
assigning each coefficient $`-1`$. If instead one starts with the product
of all the BC3 polynomials and extracts only the terms balanced at
internal labels, both surviving terms have coefficient $`(-1)^m`$;
rescaling that extracted polynomial to augmentation one gives BC7.
Extraction here is ONLY a way to describe the two-state response;
no ideal-preservation assertion about extraction is made.

Thus any length of this actual connector path has the same two
endpoint patterns. It is an atomic permitted support, with all its
physical roots and internal vertices retained when unfolded.

## 9. Selected reachability cannot reconnect a connector component

Suppose a positive-length actual directed path in $`\Gamma[S\setminus\{q\}]`$ joins
two distinct labels x,y of one connector component. Choose a simple
such path and two successive occurrences of labels of that component.
Its resulting segment has internal vertices outside the entire
connector component. Let $`C_{xy}`$ be the unique connector subpath between
its two endpoints, relabelled x,y. Use the BC6 state on $`C_{xy}`$ with
entry counts two at x and one at y, and include the selected directed segment.

The segment changes divergences by $`+1`$ at x and $`-1`$ at y. Thus x has
actual divergence three, y has divergence zero, all internal connector labels
have divergence three, and every internal selected path vertex is neutral.
The segment interiors avoid every selected tail used by the chosen
connector stars. Its physical edges are disjoint from their arms.
Every vertex is rooted at a chosen R candidate, including the selected
path since its terminal y has an active arm toward R. This is an exact
DR packet, with the same number of positive-divergence vertices and
R roots. It strictly decreases $`\Psi`$.

Hence at minimum $`\Psi`$ the following global restriction holds for EVERY
simultaneous connector choice:

```math
\text{No directed path in }\Gamma[S\setminus\{q\}]\text{ joins distinct labels of one }K\text{ component}.\tag{BC8}
```

An internal connector label cannot be the tail of such a path anyway:
BC4 uses all four of its outgoing incidences for unselected basin or
R entries. The substantive exclusion includes paths from a connector
endpoint to an internal label or to its other endpoint, of arbitrary
physical length. The proof needs no selected induced-subgraph
connectivity assumption and removes no unused original edge.

## 10. A precise permissible use of the path atom

One can use disjoint connector paths as composite star factors in
BT if their roots, unselected support interiors and internal selected
labels are disjoint from the other permitted objects. Only the two
named endpoints may be shared. In particular a selected relay path
or another basin entry is not silently allowed through an internal
selected label of an atom. These are restrictions on the chosen
packet system; all unused physical edges remain in $`\Gamma`$.

A chosen path atom contributes -3 at each of its m roots and $`+3`$ at
its m-1 internal selected labels, and the endpoint exponent BC7.
For any binary selection of such atoms and selected path columns,
the augmentation argument applies to the actual endpoint support
span. A star-free identity coefficient is still the even-PATH-cycle
coefficient. If a nonempty selection of atoms is forced, the endpoint
physical divergences are zero or three, because its chosen edges are distinct
and the original selected indegrees and outdegrees still bound them.
The internal labels already have divergence three. Integer summation gives
balance between ALL selected roots and positive-divergence vertices.
Every arm and internal label is rooted; nonrooted selected relay
cycles are removed exactly as in BT. Therefore the result is a full
DR packet, not a graph with replacement edges.

There is a useful physical guard behind the restriction above. An
internal connector label has degree two in K, so BC4 consumes all four
of its outgoing original incidences in the two adjacent stars'
availability data. It has no outgoing original selected-to-selected
edge. It may, however, have its one incoming original edge from a
selected vertex. Using that edge changes the internal balance rule
from three outgoing chosen entries to FOUR. BC6 does not cover that
larger response, and no such incoming edge is discarded from $`\Gamma`$.

Section 11 extends this restricted atom by including its canonical incoming basin responses. The path-forest exclusion is an actual structural consequence of
minimum $`\Psi`$. The two-end response removes arbitrary path length
from this restricted packet system. It does not control candidates
whose three port-overlap graph is disconnected, incoming selected
attachments at path interiors, the actual remaining support rank,
or original graph order. The source remains the conditional seven-
owner source with every earlier upstream gate.

## 11. Incoming basin responses retain the two-state path transfer

Continue at the actual full-class potential minimum of the preceding sections, with its orientation and connector forest. This extends the restricted response of Section 10 by retaining every possible incoming incidence at an internal connector label. The two-state transfer does not bound its actual selected-tail support or rank.

### 11.1. Every internal connector label has exhausted its outgoing edges

Fix a connector component path $`v_0\cdots v_m`$, $`m\ge1`$, and all the
physical availability choices used in BC. Each of its internal
selected labels has two connector incidences. Each requires two
distinct physical outgoing entry edges into the corresponding
candidate's R-port basins or direct ports. Therefore an internal
label has exactly four outgoing original edges, all already among
those availability edges. It is an ordinary quintic or a selected
majority owner. It cannot be a selected minority owner. Its original
indegree is respectively one or zero.

The same statement holds for every internal label of the entire K.
In particular no such label has an outgoing edge into a selected
vertex or into an unselected basin whose first selected exit is a
selected vertex. This is a statement about ALL four physical edges,
not only the three outgoing entries used in a zero-attachment state.

At an ordinary internal label $`v_j`$ denote its unique incoming edge by
$`h_j`$. This edge is disjoint from all original R-port basin edges.
The majority-owner case has no $`h_j`$ and admits no incoming state.
All unused original incidences will stay in $`\Gamma`$.

### 11.2. Canonical predecessor basins for incoming incidences

If $`h_j:s\to v_j`$ with s selected, it is a direct incoming arm. It is
disabled when s=q. Otherwise its active polynomial is $`X^{e_s}`$.

Suppose $`h_j:u\to v_j`$ with u unselected. Define $`C_j`$ to be all unselected
vertices outside R whose unique outgoing path first meets a selected
vertex by traversing this particular physical edge $`h_j`$. It contains
u. Every vertex has outdegree one and its forward path reaches $`v_j`$;
there is no minority owner, no q and no directed cycle in $`C_j`$.
Its induced physical graph is a tree with $`|C_j|-1`$ edges and exactly
one outgoing boundary edge, $`h_j`$. Any other boundary edge is incoming
from a selected vertex: an unselected tail would belong to $`C_j`$ by
ancestor closure, and R has no outgoing edge.

Thus $`C_j`$ is exactly the same kind of physical rooted tree as BT's
port basin, except that its output goes to $`v_j`$ rather than R.
If $`b=|C_j|`$ and $`c=|M\cap C_j|`$, its selected entry count is

```math
\#\{\text{selected entries of }C_j\}=3b+1-c\ge2b+1.\tag{AT1}
```

Different physical incoming edges $`h_j`$ have disjoint $`C_j`$. No $`C_j`$
meets any original R-entry basin: the unique outgoing trajectory
cannot first terminate at a selected label and first enter R.
These disjointness assertions apply across different connector
components as well.

A selected entry tail of $`C_j`$, or a selected direct tail of $`h_j`$,
cannot be an internal label of ANY connector component. Section 11.1
exhausted all its outgoing edges in original R-port availability.
Thus all these tails are connector endpoints or other selected
vertices outside the connector interiors. They can coincide with
each other and with $`v_0`$ or $`v_m`$; each physical entry remains distinct.

Disable all q entries. If $`C_j`$ has a q-free active state, choose a
normalized BT active polynomial $`A_j`$. This permits neutral one-child
relays at ordinary or majority vertices and full four-child merges
only at ordinary quintics. Every active state has one outgoing $`h_j`$,
$`b_j`$ full quintic merges, and exactly

```math
\#\{\text{selected entry incidences in an active state}\}=1+3b_j.\tag{AT2}
```

If there is no enabled state, set $`A_j=0`$. Also set $`A_j=0`$ at a
majority internal label or a disabled direct q edge. These are
omissions from the permitted support, not deletions from $`\Gamma`$.
For a fixed nonzero $`A_j`$ each actual state has a directed chosen
path to $`v_j`$. All its selected tails avoid every connector interior.

### 11.3. Exact two-state transfer with incoming activity

For candidate edge i of the connector path, let $`t_i\in\{1,2\}`$ be
its contribution at the right endpoint $`v_i`$; its contribution at
the left endpoint is $`3-t_i`$. For $`1\le j<m`$ let $`y_j`$ be one when an active
$`h_j`$ state is chosen and zero otherwise. At $`v_j`$ the actual divergence is

```math
\mathop{\mathrm{div}}_J(v_j)=t_j+(3-t_{j+1})-y_j.\tag{AT3}
```

If $`y_j=0`$, requiring this divergence to be zero modulo three forces
 $`t_{j+1}=t_j`$ and gives integer divergence three. If $`y_j=1`$, it forces
 $`t_j=2`$ and $`t_{j+1}=1`$ and again gives integer divergence three.
There is no allowed transition from one to two. Consequently at most ONE
incoming state can be active on the entire connector path.

There are precisely the following possibilities:

* no incoming state: all $`t_i`$ are equal, with endpoint counts $`(1,2)`$
  or $`(2,1)`$, exactly as in BC;
* one active incoming state at j: $`t_i=2`$ for $`i\le j`$ and $`t_i=1`$ for $`i>j`$,
  with endpoint counts $`(1,1)`$.

At the active internal label all four original outgoing entries
are used and its one incoming edge is used; its divergence is three.
Every other internal label has three chosen outgoing edges and no
incoming chosen edge, again with divergence three. All these selected
vertices remain literal positive-divergence vertices, not suppressed
vertices of a smaller ordinary graph.

The transfer at j, with rows $`t_j=1,2`$ and columns $`t_{j+1}=1,2`$, is

```math
T_j=\begin{pmatrix}1&0\\A_j&1\end{pmatrix},\qquad\prod_{j=1}^{m-1}T_j=\begin{pmatrix}1&0\\\sum_jA_j&1\end{pmatrix}.\tag{AT4}
```

This is an identity over the actual finite group algebra on all
selected entry labels. It holds because the off-diagonal matrix
unit squares to zero. It describes possible active states with
signed coefficients; a surviving monomial still has a literal
physical witness, by the BT expansion argument.

### 11.4. Normalization and literal physical content

Put $`a=v_0`$ and $`b=v_m`$. The path has the two no-incoming monomials
$`X^{2e_a+e_b}`$ and $`X^{e_a+2e_b}`$. Its active-j states have endpoint
monomial $`X^{e_a+e_b}`$ times $`A_j`$. For arbitrary coefficients choose

```math
\begin{aligned} B_C&=c_0X^{2e_a+e_b}+c_1X^{e_a+2e_b}+X^{e_a+e_b}\sum_j\lambda_jA_j,\\ c_0+c_1+\sum_{j:A_j\ne0}\lambda_j&=1.\end{aligned}\tag{AT5}
```

Only nonzero normalized $`A_j`$ appear in the coefficient sum; terms
with $`A_j=0`$ are simply omitted. Then $`\mathop{\mathrm{aug}}(B_C)=1`$, every exponent has
coordinate sum zero, and every term selects ALL m candidate roots
of the connector path. A term either selects no incoming state or
one full active incoming-basin state. Assigning coefficients to
these alternatives does not assert simultaneous use of different
incoming incidences within one atom.

For an active state with $`b_j`$ merges, the selected boundary entries
count $`2+(1+3b_j)=3+3b_j`$. Its m-1 internal connector labels have
divergence $`+3`$, its m candidate roots have divergence $`-3`$, and the
$`b_j`$ ordinary unselected merges have divergence $`-3`$. All other
unselected vertices are neutral. The external integer debt is
therefore exactly three per one net unmatched root plus merge:

```math
\text{Boundary divergence total}=3(1+b_j),\qquad(m-1)+(1+b_j)=m+b_j.\tag{AT6}
```

AT6 is a ledger, not an assumption that distinct external labels
already have divergence zero or three. Their contributions can coincide,
and the full endpoint equation must still be solved. If a tail is
a or b its occurrence is added at that same physical selected
vertex; no duplicated boundary variable is introduced.

Every chosen path-atom edge lies on a chosen directed path toward
one of its candidate roots: original port arms lead there, each
internal connector label has an active port arm, and every incoming
basin state leads to its internal selected target and then to R.
This includes every full quintic merge in an incoming basin.

### 11.5. Compatibility with the weighted nonvanishing argument

Use pairwise disjoint connector component paths as atoms, or use
connector subpaths with disjoint roots, unselected interiors and
internal selected labels. Endpoints may be shared. The canonical
incoming basins are disjoint across all chosen $`h_j`$ and disjoint
from all original port basins. Their selected entry tails may be
shared, but their physical entry edges are different. None is an
internal connector label. Therefore arbitrary choices of one state
per selected atom have simultaneous physical realizations.

Any additional active R-port stars must have disjoint root ports
from the atoms. Their selected entries cannot be an internal connector
label, since those four outgoing edges are exhausted by the atom's
availability data. Choose additional selected path columns with
pairwise disjoint interiors, avoiding q, all connector interiors,
and all named selected entry tails. They share only named endpoints
and no physical edge. In particular their edges exclude any direct
$`h_j`$ already represented as an incoming state. This last exclusion
is necessary: otherwise the same incoming physical edge could be
selected independently twice. As in BT, omit one permitted path
column from each odd endpoint PATH cycle, retaining only the even
cycles for the signed star-free coefficient. This omits no original
graph edge.

Let $`W_C`$ be the span of the NONZERO SUPPORT exponents of the chosen
$`B_C`$ polynomials, any further $`B_v`$ polynomials, and the selected path
columns. Orders are measured in the augmentation ideal of $`\mathbb F_3[W_C]`$.
If the sum of the verified positive factor orders plus the number
of permitted selected paths exceeds twice $`\dim W_C`$, the product is
zero. Its star-free identity coefficient is the same nonzero
$`2^{e_*}`$, where $`e_*`$ counts retained even path cycles. Thus some identity term
chooses a nonempty atom or rooted star. The simultaneous physical
realization has divergence $`-3`$ at every chosen R root and unselected
full merge. Its named selected vertices have divergence zero or three by
the actual indegree-at-most-one and outdegree-at-most-four bound, and the hidden connector
interiors have the already checked divergence three. Integer summation
balances the total number of negative and positive vertices.

All active basin and connector vertices are rooted toward R. As
in BT, any support vertices without a directed path to R must be
selected and form isolated neutral directed cycles; remove them.
The resulting physical J satisfies every QM hypothesis. Its flip
strictly decreases the same full-class $`\Psi`$, including the original
negative-family filter and the full physical energy terms.

This gives a precise extension of BC's restricted path atom:

```math
\begin{gathered}\text{Every incoming incidence at a connector interior has its canonical, possibly disabled, active response;}\\\text{the connector transfer has two states.}\end{gathered}\tag{AT7}
```

It does NOT bound the selected entry-label set in $`\sum_jA_j`$, its
actual support rank, the number of connector components, or the
remaining disconnected-overlap candidates. The small matrix is not
a smaller ordinary flow graph, and it does not force the weighted
inequality. Original physical ports, actual source minima and all
upstream conditional gates remain.

## Written-proof review

The coordinating researcher wrote and read the complete weighted basin proof BT1–BT11. The three-flow and five-flow researchers independently read all of that proof and the actual QM, PC and BA interfaces and passed it. The three-flow researcher then wrote and read the complete connector continuation BC1–BC8; the coordinating and five-flow researchers independently read and passed it. These reviews cover q-disabled branches, owner profiles, actual support rank, the signed even-cycle discriminator, rooted physical reconstruction, local connector realization, all availability incidences, and the restricted path response and selected-reachability exclusion.

The present note retains both complete proofs. The author, coordinating reviewer and independent five-flow reviewer each read the complete saved proof and both navigation diffs and passed the final package. No numerical tests or formal verification are claimed.

The author wrote and read the complete incoming-basin transfer AT1–AT7. The coordinating and independent five-flow reviewers read that entire proof, its physical interfaces and the explicit odd-path-cycle guard, and passed it. Section 11 retains the proof. The author, coordinating reviewer and independent five-flow reviewer each read the complete saved addition and all three navigation/scope diffs and passed the final continuation.
