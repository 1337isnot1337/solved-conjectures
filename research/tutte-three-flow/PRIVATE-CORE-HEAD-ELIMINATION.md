# Recursive private cores and balanced selected sharing

**Reviewed partial research, 2026-12-01.** A finite sequence of physical
support reductions removes every shared double head and every full
two-plus-one-plus-one head. The reductions preserve three incoming
socket families, actual rooted states and nondecreasing weighted excess
against a compatible initial sector. Selected private vertices may be
shared only through independent balanced physical contributions.

Use the [actual weak source and basin states](WEIGHTED-ROOTED-BASIN-TENSORS.md#1-physical-data-and-active-basin-states),
the [augmentation discriminator](WEIGHTED-ROOTED-BASIN-TENSORS.md#4-weighted-order-forcing-and-its-literal-reconstruction),
the [physical path convention](SELECTED-RELAY-RANK-AUGMENTATION.md#8-physical-path-columns-remove-relay-interior-rank-cost),
and the [rooted quintic return](DIRECTED-EXCESS-CORE-EXCHANGE.md#9-rooted-full-quintic-merges-outside-the-core).
The [original conditional source gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates)
remain. Fix one actual weak partition and orientation, its original
negative core and excluded error vertex, and the full-class potential
minimum. No graph edge is deleted and no smaller graph is returned to
the original marked class.

The [earlier three-root comparison](THREE-ROOT-FUSION-AND-RANK-GAIN.md#5-exact-oldnew-support-spaces-and-the-quantitative-gain)
supplies the same actual-support filtration convention. The conclusion
here is an iterative support reduction, not a bound on graph order or
a proof that the weighted excess becomes positive. Genuine three-way
blocks, remaining single memberships and physical attachment rank stay
unbounded.

The [tight middle-island reversal](TIGHT-MIDDLE-ISLAND-REVERSAL.md)
uses a refinement of the same potential minimum to exclude an arbitrary
owner-free middle region whose entire boundary lies in C, with three
edges at each touched vertex. It calculates the full new negative family and forces
a one-or-two-incidence boundary witness for every eligible island union;
neither the boundary condition nor a graph-order bound is forced.

## 1. A private core with three independent incoming port families

An active block consists of a fixed private core frame and three
independent active port-state families. The frame has three distinct
physical incoming socket edges, which are supplied by the three
port states. Its inactive state uses none of its edges or vertices.

The frame contains at least one original eligible R root. When one
copy of each incoming socket edge is supplied, its vertices have the
following exact physical profiles:

* every active R root uses all three of its ORIGINAL exterior edges,
  no internal-R edge, and has support divergence -3;
* every unselected vertex outside R is either a one-in/one-out relay
  or an ordinary full quintic merge using all five original edges
  with divergence -3; no owner is treated as a quintic merge;
* every selected vertex is a neutral one-in/one-out relay or has
  divergence +3; q never belongs to the frame;
* every frame support vertex has a directed chosen path to an
  original active R root within the frame.

The only vertices of R permitted in a frame or port state are its
active eligible original R roots. No relay lies in R and no original
R edge is part of the support. Every state below is a simple physical
edge subset, with each incidence used at most once.

This is a FRAME condition after its three incoming edges are attached,
not a claim that the frame is an induced subgraph or a cubic vertex.
If $`p_0`$ counts its original-core and quintic roots and $`q_0`$
its selected divergence-three vertices, summing divergences gives
```math
p_0-q_0=1.\tag{HC1}
```

Each port family has a private physical support domain and one fixed
socket edge directed into the frame. An active port state uses that
socket edge exactly once. It may contain optional additional original
R roots or even an entire previous block, but each such active root
uses all three original ports. Its other private vertices have the
same full-quintic/neutral/selected-divergence profiles above. Every
port support vertex reaches an active private R root or the frame.
At visible selected boundary vertices it uses only outgoing D edges,
and never an incoming edge. There is no q in any port state.

Different port domains have disjoint edges and private vertices.
They meet their own frame only at their specified sockets, and
different blocks reserve disjoint original R-root sets and private
vertices. Port families can share visible selected boundary tails;
their physical entry edges remain distinct. No private vertex is a
visible boundary vertex of another domain. All original unused edges,
including edges between these private sets, remain in Gamma. The
domains describe PERMITTED SUPPORT, not induced subgraphs. (HC2)

Keep a common permitted path system F_* from BT/PC: positive-length
directed D paths entirely among selected vertices, avoiding q,
edge disjoint from all frame/port domains, with pairwise disjoint
interiors avoiding every visible boundary label and private vertex.
Paths share only endpoints. The endpoint graph has indegree <=1.
As before, omit one path from each odd endpoint PATH cycle. No new
path is introduced during the reductions below.

For a port state let m be its number of visible boundary incidences,
p its private R-root plus full-quintic count and q0 its private
selected-divergence-three count. The one outgoing socket gives

```math
m=1+3(p-q_0)>0.\tag{HC3}
```

The strict positivity follows because $`m\ge0`$ and $`m\equiv1\pmod3`$. At each
visible tail the physical incidence count is at most its actual D
outdegree, at most four. A normalized port polynomial is a finite
signed state sum over $`\mathbb F_3`$ with augmentation one. Its exponent records
the boundary incidence vector modulo three. Surviving monomials
retain physical state certificates; signed counts need not be kept.

We require the ONE-ENTRY ACCESSIBILITY property: every boundary entry
edge used by any permitted state has a certified permitted state with
that SAME physical edge as its only visible boundary incidence.
Let L_i be the labels of these actual one-entry states in port i.
Each L_i is nonempty. This is stronger than seeing a monomial X_a:
four boundary edges at a have that same residue, and are not a
one-entry certificate. Under this property L_i also contains every
boundary label of every state in port i.                  (HC4)

Initial BT blocks belong to this class: the fixed frame is one
eligible R root, and its three port families are its actual predecessor
basins. Following the unique branch to a given selected entry edge,
using one child at every vertex, gives its one-entry certificate.
This works at ordinary and majority-owner basin vertices and keeps
q disabled. Full-merge choices remain allowed as other states.

## 2. The physical head budget

A shared double head a means that a belongs to two port availability
sets of one block V and two sets of another block W. Four distinct
port domains then contain four distinct outgoing D edges at a.
These exhaust its outdegree; each domain has exactly one such edge.
The label is ordinary selected or a selected majority owner, never
a minority owner or q. It belongs to no other port domain and to
exactly those two ports at each endpoint block. In particular it
cannot occur in either third port, in ANY state.            (HC5)

All four outgoing edges already lie in the four port domains.
Consequently a remaining permitted selected path cannot start at
or pass through a. At most one such path can end there, because
actual indegree is at most one. If present denote it f:c->a.
It is a terminal edge in the endpoint pseudoforest, lies on no
endpoint cycle, and its start c differs from a.

This is an edge-domain statement. It is NOT the original assertion
that a has no selected outgoing graph edge: an entry edge can now
start a previously absorbed selected path. Private-domain disjointness
is what excludes it from the remaining path system.

## 3. A two-block fusion when one paired port has an alternative

Suppose, after exchanging V and W if needed, that one of W's paired
ports has a certified one-entry label b different from a. Call that
port W2 and its other a-port W1. Choose and fix the two a states
at V, the a state at W1, and the b state at W2. These are four
independent private state choices, not new routes. Restrict their
permitted domains to those fixed states. Unused edges, notably a's
fourth entry edge in W2, remain in Gamma but cease to be permitted
support in this sector.

Let C_V,C_W be normalized polynomials for the unpaired third ports.
The old block polynomials and optional path column are

```math
B_V=X^{2e_a}C_V,\qquad B_W=X^{e_a+e_b}C_W,\qquad
a_f=e_c-e_a.\tag{HC6}
```

Other block factors and unabsorbed paths have zero a-coordinate.
The binary head equation is $`2x_V+x_W-y=0`$. Its solutions are:

* $`x_W=0`$ forces $`x_V=y=0`$;
* $`x_W=1`$ forces either $`x_V=1,y=0`$, or $`x_V=0,y=1`$.

The second alternative is available only when f is present. At a
the first active alternative has three outgoing edges and is Q;
the second has one incoming path and the W1 outgoing entry and
is a neutral relay.

Keep W's fixed frame as the new fixed frame. Its W2 port is the
fixed b-state, and its third port is unchanged. Its new W1 family
contains the fixed old W1 state plus either:

* the whole active V block, with its two paired states fixed and
  its third state arbitrary; or
* the incoming path f, when available.

Thus an ENTIRE old core can turn on or off inside this port family.
The family is not being identified with a single graph edge or a
tree. Nevertheless it always supplies exactly the same old W1
socket edge to the unchanged new frame. In the first alternative
the private roots of V and the private Q at a have balanced extra
debt; in the second a is neutral. All old profiles remain literal,
all active R roots keep their three ports, all full merges retain
five edges, and all private support reaches an active original R
root or the new frame. The new domains are private. The hidden a
is removed from every other availability and from the remaining
path system by HC5 and the fixed-state restriction.        (HC7)

The new side's one-entry states are exactly the old third-port
one-entry states, plus the path entry at c if present. Accessibility
for an outer-block boundary edge follows by its old one-entry state;
accessibility for the path follows by that path alternative alone.
The other two new ports retain accessibility. Hence HC1--HC4 close.

A normalized new active polynomial is

```math
B_{\rm new}=X^{e_b}C_WK,\qquad
K=\begin{cases}C_V,&f\text{ absent},\\-C_V-X^{e_c},&f\text{ present}.\end{cases}
\tag{HC8}
```

More generally K may be reweighted arbitrarily subject to augmentation
one and exponent support contained in $`\mathop{\mathrm{Supp}}(C_V)\cup\{e_c\}`$, using
certified physical states. This freedom is useful in Section6.

## 4. The rigid pair, with and without an incoming path

The only remaining case is that the four paired availability sets
at V and W all equal {a}. Accessibility HC4 says that every paired
state has all its boundary incidences at a. HC5 says there is only
one physical a-entry edge in each such domain. Since the state is
nonempty and its boundary count is 1 mod3, it uses exactly that
single edge. Every normalized paired polynomial is therefore $`X^{e_a}`$,
regardless of possible hidden physical state choices.

The old polynomials are $`X^{2e_a}C_V`$ and $`X^{2e_a}C_W`$. If no incoming
permitted path ends at a, its binary balance is $`2x_V+2x_W=0`$.
Only $`x_V=x_W=0`$ is possible. Both blocks are INERT in every balanced
support of this chosen system. Remove their two factors and their
permitted domains from the system. All original vertices and edges
remain unused in Gamma. No factor that could participate in an
actual balanced support has been discarded.                (HC9)

If f:c->a is present, the equation is $`2x_V+2x_W-y=0`$. Its only
solutions are 000 and 111. Fix any certified one-entry states on
the four paired ports. The new fixed core comprises the two old
cores, these four fixed states, and a. Its three incoming sockets
are the old two unpaired sockets and the incoming socket at a.
The first two are supplied by the old third-port families; the
third is supplied by the selected path f.

At a, all four original outgoing edges and the incoming edge are
used, giving selected divergence +3. All other frame profiles are
the already valid profiles of the two old cores and fixed states.
The frame contains active original R roots and is rooted to them.
Its root count minus Q count is one, as required by HC1. The new
port families C_V,C_W,$`X^{e_c}`$ are private and accessible, so the class
again closes. Its active polynomial is

```math
B_{\rm new}=C_VC_WX^{e_c}.\tag{HC10}
```

This construction explains why a fixed core with three sockets is
necessary: the two old R roots and the common selected head form
the new internal frame. They cannot be silently replaced by a
single R vertex or three disjoint arms ending at such a vertex.

## 5. Actual support rank and the weighted comparison

At every move, the old actual support projects nontrivially onto
the a-coordinate. Every new exponent is a sum of old exponents
whose a-coordinate vanishes. In HC8 use B_W and either B_V or f;
in HC10 use B_V,B_W,f; in HC9 retain only the unchanged factors.
All unchanged factors have zero a-coordinate. Therefore

```math
W_{\rm new}\subseteq W_{\rm old}\cap\ker(a),\qquad
\dim W_{\rm new}\le\dim W_{\rm old}-1.\tag{HC11}
```

This concerns ACTUAL surviving support, not moments or a dimension
bound for the physical core. Every consumed block factor has exact
augmentation order one because its moment has head coordinate 1
or 2. A consumed path factor also has exact order one. All unchanged
verified orders survive in the new algebra by
$`I_{\rm old}^n\cap\mathbb F_3[W_{\rm new}]=I_{\rm new}^n`$.

Let $`\mathcal E`$ be the sum of assigned block orders plus remaining path count,
minus twice the actual support rank. If $`j\in\{0,1\}`$ records an incoming
path in the nonrigid case, any new verified order $`\nu\ge1`$ gives

```math
\begin{aligned}
\text{nonrigid fusion: }&\mathcal E_{\rm new}-\mathcal E_{\rm old}\ge\nu-j\ge1-j,
\\ \text{rigid incoming fusion: }&\mathcal E_{\rm new}-\mathcal E_{\rm old}\ge\nu-1\ge0,
\\ \text{rigid inert deletion: }&\mathcal E_{\rm new}-\mathcal E_{\rm old}\ge0.
\end{aligned}\tag{HC12}
```

No comparison is made to an arbitrary previously optimized sector.
The four paired states in HC6 are restrictions that must be fixed
before the old support space and orders are assigned.

The usual forcing discriminator applies at every stage. In
$`\mathbb F_3[W]`$, augmentation order exceeding $`2\dim W`$ makes the full factor
product zero. The star-free coefficient is the nonzero $`2^e`$ from
the retained even endpoint cycles. All absorbed incoming paths
were terminal, so that cycle count is unchanged. A selected active
block contains an original R root in its fixed frame. Its private
profiles are already valid; at visible vertices $`\mathbb F_3`$ balance and
the actual divergence range $`[-1,4]`$ give 0 or +3. Any selected-path
support not reaching an R root is, by the BT sum-of-divergences
argument, an isolated neutral cycle and can be removed. This gives
the literal full QM packet and $`\Delta\Psi\le-2`$.

If inert deletions remove ALL blocks, no false forcing follows.
The remaining factor product has only the same star-free even-cycle
coefficient, which is nonzero. Its assigned weighted excess therefore
cannot be positive by the same nilpotence identity. No surviving
root or packet is asserted in that case.

## 6. A finite plan and compatible backward polynomial choices

First carry out any finite sequence of the PHYSICAL moves above,
recording all fixed paired one-entry states and all path absorptions.
State families, not possibly canceled polynomial coefficients, decide
accessibility. No new remaining path is introduced. Every move
reduces the block count, so repeatedly choosing a shared double head
terminates and yields a plan with no shared double head.

Choose the actual normalized polynomials only after this entire plan
is fixed, working backwards. At final ports choose the desired finite
normalized signed state sums. At a nonrigid move the unchanged third
port is passed back literally and the fixed b port is its certified
monomial. For the side family, choose a contributing outer or path
state for each required surviving exponent. Choose the old C_V to
contain all required outer exponents with nonzero coefficients;
if no outer exponent is required, choose any legal one-entry state.
Use the desired new coefficients independently, as allowed in HC8.

Such an old normalized polynomial always exists: any nonempty finite
set of exponents can be given nonzero $`\mathbb F_3`$ coefficients summing to one.
With two terms use -1,-1; in general signs can be chosen according to
the size modulo three. Canceled state sums do not certify availability;
the chosen exponents each have an actual contributing state. A rigid
incoming move passes its two third-port requirements back literally;
its four paired polynomials are already $`X^{e_a}`$. For inert deletions,
choose any normalized third-port states. Recurse through the finite
private-domain construction. All domains are disjoint, so no backward
choices impose conflicting restrictions on another current block.

This realizes a compatible initial sector for which every forward
move is HC11--HC12, with no intervening polynomial restriction.
A block destined to be consumed has exact order one at that stage;
higher orders are used only where compatible with its chosen
polynomial, and unchanged orders are retained.

In particular, if N0 nonrigid steps have no incoming path, then

```math
\mathcal E_{\rm final}\ge\mathcal E_{\rm initial}+N_0.\tag{HC13}
```

The number of eliminated visible head coordinates is the total
number of moves, and actual support rank decreases by at least
that number. Heads are never reintroduced. At the stated minimum
$`\mathcal E_{\rm final}\le0`$, hence $`\mathcal E_{\rm initial}+N_0\le0`$ for every such compatible plan.
Neither statement estimates the initial rank for an arbitrary
original normalization or forces the excess to become positive.

## 7. Connected overlap and the irreducible interface

The resulting blocks still have private cores, accessible port
families and one fixed actual orientation/path system. No selected
label belongs to two ports in two distinct surviving blocks.
Also no label belongs to all three ports of one block: choosing
those three one-entry states would already give a full rooted QM
packet, since its visible divergence is three at that label.

For a surviving block whose port-overlap graph is connected, choose
a in L1 intersect L2 and b in L2 intersect L3. They are distinct.
The physical BC choice of one-entry states gives

```math
B=-X^{2e_a+e_b}-X^{e_a+2e_b},\qquad
1-B=(X^{e_a-e_b}-1)^2.\tag{HC14}
```

It has exact augmentation order two, two endpoint patterns (2,1)
and (1,2), and its actual private-core roots and edges remain in
each state. This BC extension uses no tree or singleton-root premise.
Desired final connector polynomials can be chosen before the backwards
assignment of Section6, so promotion is not an unrecorded later
restriction of an already measured sector.

Choose one such connector from each connected-overlap block. Their
endpoint labels are DISJOINT: an endpoint shared by two connectors
would belong to two ports of both blocks, contradicting the completed
elimination. Thus the connector graph is a matching of single edges,
not an unbounded path forest with hidden incoming attachments.

Every other surviving three-port block has either three disjoint
availability sets or exactly one overlapping port pair. A double
label of such a block is not a double label of any other block or
a connector endpoint. At a visible selected vertex there are at
most four distinct port memberships, each costing a distinct actual
outgoing incidence. The only maximal interblock membership patterns
left are therefore

```math
2+1+1\qquad\text{and}\qquad1+1+1+1,
```

with their subpatterns and all actual edge multiplicities retained.
Remaining selected paths consume their actual separate incidences;
their incoming endpoint constraints are not discarded. Single-port
memberships at connector endpoints can still couple these components.

This is an actual finite reduction to an irreducible packet interface.
It does not bound the number of surviving blocks, private heads,
single-port couplings, selected paths, or original graph vertices.
The 2+1+1 and genuine three-way interface still require a nonvanishing
or forcing argument. All reductions may be inert in a restricted
sector and may remove every block. No ordinary graph realization,
smaller original-T return, or unconditional upstream flow theorem
is claimed.

## 8. The controlled relaxation of private domains

Keep every physical edge domain disjoint, and keep all R roots and
all unselected private vertices in disjoint block domains. Relax
only the disjointness of SELECTED PRIVATE vertices: two parts may
share such a vertex if each part, separately in every active state,
is already balanced there with divergence zero or three. Here a
part is a frame with its sockets attached, or an active port state.
The shared vertex is strictly internal to these parts, not a socket
attachment point, a visible boundary label, or any vertex of a
remaining selected path. Inactive parts contribute no incidences.

Every such vertex is selected and different from q, so its original
indegree is at most one and its original outdegree at most four.
Its nonempty balanced physical profile is therefore exactly either
one-in/one-out, three-out, or four-out/one-in. At most two private
parts can use it nontrivially: if two do, one uses three outgoing
edges and the other uses the remaining outgoing and incoming edge.
Two neutral parts would need two distinct incoming edges, and two
positive-divergence parts would need at least six outgoing edges.
Both are impossible with the disjoint physical edge domains. (BS1)

Consequently independent state choices remain simultaneously legal.
At a shared vertex the combined divergence is zero or three, never
six, and every edge is used once. A four-out/one-in state already
exhausts all physical incidences and permits no other nonempty part
there. Rootedness is retained: each nonempty part supplies its own
directed route to an active R root or its own rooted frame. If parts
are later combined, the route is still present in their union.

This is not arbitrary overlap of private vertices. In particular no
unbalanced visible tail is identified with a private vertex, no
unselected relay or root is shared, and all selected private states
are balanced BEFORE they are combined. Each selected Q vertex is
counted in exactly the part contributing divergence three; adding
a neutral contribution does not count it twice. The HC core and
port debt sums therefore remain literal.                    (BS2)

The original HC class is a special case. Its fusions and inert
deletions remain valid in this relaxed class: they take unions or
discard permitted parts, retain all edge disjointness, and only add
the already verified balanced profiles at the newly hidden head.
If two old balanced contributions become part of one new frame or
port, their sum is one of the profiles in BS1. All original R-root
reservations remain disjoint across current blocks. The one-entry
accessibility property continues to refer to actual physical entry
edges and actual one-entry state certificates.

## 9. The full 2+1+1 head

Suppose a visible selected label a belongs to exactly two port
availability sets of a block V and one set each of two other blocks
W and Z. These are four distinct port domains and four distinct
outgoing D edges. They exhaust a's outdegree. No other port state
can use a, by HC one-entry accessibility, and no remaining selected
path starts at or passes through a. There is at most one incoming
permitted path f:c->a. It is terminal in the endpoint graph and
belongs to no endpoint PATH cycle. The label c differs from a and
is not an old private vertex.                              (BS3)

Fix certified one-entry a states in all four ports. The third V
port has normalized polynomial A; the two free W ports have product
B; the two free Z ports have product C. The old active polynomials
and optional path column are

```math
B_V=X^{2e_a}A,\qquad B_W=X^{e_a}B,\qquad B_Z=X^{e_a}C,
\qquad a_f=e_c-e_a.\tag{BS4}
```

The factors A,B,C have zero a-coordinate in every state. Paired
state restrictions are recorded before assigning the old support
space. Full state choices in the remaining free ports are retained.

First fuse V and Z. The new fixed frame consists of their two old
frames, the fixed two a states at V and fixed a state at Z, and a.
Its three free incoming sockets are V's third socket and Z's two
free sockets. The three outgoing edges at a make it Q. The new
frame is rooted, contains active original R roots and has root
count minus Q count one. Every fixed one-entry state contributes
equal numbers of extra roots and Q vertices, so the old HC debt
identity proves this even when the fixed states contain absorbed
cores. The new three-port block has polynomial

```math
B_{\rm pair}=AC.\tag{BS5}
```

If f is absent, discard W from the permitted system. It need not be
inert in every old balanced support: this is an explicit restriction
to the V+Z branch, not a claim of equal full boundary response. All
edges and vertices of W remain in the original graph. The selected
a has no remaining boundary occurrence and is now private to the
paired frame. Every new balanced support has a literal old lift.

If f is present, keep W's frame and its two free port families.
Replace its fixed a port by the path f followed by that same old
fixed port state. The output socket into W is unchanged; its one
visible entry is now c. At a this port state is a neutral relay,
using the unique incoming edge and the fourth outgoing edge.
At the newly shared vertex a it meets the paired frame's Q profile;
any pre-existing permitted sharing is still balanced. This is exactly
BS1, so the two new blocks can be activated in any
combination without conflicting currents or reused physical edges.
The transferred block has active polynomial

```math
B'_W=X^{e_c}B.\tag{BS6}
```

Its port is a certified actual one-entry state, not a residue-only
assertion. Every unused incidence stays in Gamma. The old a disappears
from all visible interfaces and from the remaining path system; f
has been absorbed. Neither new block loses a nonempty fixed rooted
frame. In particular this move does not require an arbitrary packet
tensor with a varying number of boundary ports.            (BS7)

## 10. Actual support rank and the exact weighted cost

Let W_old and W_new be the ACTUAL surviving support spans, including
all unchanged block polynomials and remaining path columns. The
projection of W_old onto coordinate a is nonzero. All new support
has coordinate a zero. A surviving exponent of B_pair is the sum
of a surviving exponent of B_V and one of B_Z; when f is present,
an exponent of B_W' is an exponent of B_W plus a_f. Thus

```math
W_{\rm new}\subseteq W_{\rm old}\cap\ker(a),\qquad
r_{\rm new}\le r_{\rm old}-1.\tag{BS8}
```

Each consumed old block factor has exact augmentation order one,
because its first moment at a is respectively 2,1,1. The absorbed
path factor also has exact order one. As in HC, unchanged verified
orders are retained by the subspace augmentation-filtration identity.
If nu_pair and nu_W' are any new verified positive orders, then

```math
\begin{aligned}
\text{no incoming path: }&\mathcal E_{\rm new}-\mathcal E_{\rm old}\ge\nu_{\rm pair}-1\ge0,
\\ \text{incoming path: }&\mathcal E_{\rm new}-\mathcal E_{\rm old}\ge\nu_{\rm pair}+\nu'_W-2\ge0.
\end{aligned}\tag{BS9}
```

The second line removes the unit loss from discarding W together
with an incoming path: the path is retained physically inside W's
new port instead. If either new factor has higher verified order,
the corresponding excess gain is strict. Such higher order is not
asserted automatically.

No endpoint cycle was changed, since f was terminal. The usual
nonzero star-free coefficient $`2^e`$ is preserved. Every selected
active factor has a nonempty original R root in its frame. At each
new private selected vertex BS1 gives the exact allowed profile,
and at visible vertices the original $`[-1,4]`$ bound still applies.
The BT removal of isolated neutral selected cycles therefore gives
the full rooted QM packet whenever the final excess is positive.
Selected private sharing cannot create a rootless active block.

For a finite combination of HC and BS moves, first record the whole
physical plan and all fixed one-entry states. Assign polynomials
backwards. A paired block passes its three free port choices back
literally. A transferred port is the fixed physical f-plus-a state
with polynomial $`X^{e_c}`$; its two other ports pass back literally. A
discarded W can use any normalized free-port polynomials. Apply
the HC backward rule at HC moves. Thus BS8--BS9 compare one compatible
initial sector to the final one without an intervening restriction
of already measured polynomials. No comparison to every arbitrary
previous normalization is claimed.                        (BS10)

## 11. Termination and the retained interface

Every BS move reduces the number of current blocks: with an incoming
path three become two, and without one three become one. HC moves
also reduce that number. Therefore repeatedly processing shared 2+2
heads by HC and 2+1+1 heads by BS terminates. All physical cores and
port families stay in the same three-socket class with controlled
balanced selected sharing. No increase of boundary arity is hidden.

At the source minimum, no one block has a label available in all
three ports, since its three one-entry states would give a rooted
QM packet immediately. At termination a selected label that belongs
to two ports of one block can consequently belong to at most one
port of one other block. The maximal remaining interblock membership
patterns are 2+1 and 1+1+1+1, with their subpatterns and all repeated
physical incidences retained. The total original outdegree remains
at most four, including any separate remaining selected paths.

This handles an arbitrarily long incoming chain without charging
its length. If a transferred singleton port arrives at a path tail
c carrying one double and one single membership in two other current
blocks after the recorded restrictions, the new membership is again
2+1+1 and can be processed next. Coincidences with the transferred
block can instead produce a shared 2+2 head or three ports of one
block; the first is an HC case and the second already forces a packet.
Such a chain can stop at a genuine three-single predecessor (now four
single memberships), a different physical port pattern, or a
selected-path branch. The assertion is iterative closure and the
nondecreasing weighted excess, not that these endpoints are bounded.

Remaining 2+1 heads can have outgoing selected paths. Joining paths
through them may change endpoint PATH-cycle parity, and simultaneous
head choices must not reuse a physical port. Those further operations
have not been imported here. Genuine three-way blocks, four-single
labels, actual support rank and original graph order remain unbounded.
If all blocks are discarded, the HC nonzero star-free argument still
prevents a false positive-excess claim. No ordinary graph return or
unconditional upstream flow theorem follows.               (BS11)

## 12. Written-proof review and remaining scope

The complete HC1–HC14 draft was author-read and independently read
by the five-flow researcher at SHA-256
`8141a462f6d6748163c5826ea37980f9be1bf9508b40b9c08292acbedb7b13e5`.
The complete BS1–BS11 continuation was read by the author, coordinating
reviewer and five-flow reviewer at SHA-256
`5e39add21ba3b31b2f146bd4057356bf714f10fea856fff2b2b96467115c9b58`.
Those reviews checked the actual private-domain invariant, independent
balanced sharing, one-entry certificates, full physical support and
the compatible-sector rank comparison. The coordinating reviewer also
reopened HC's rank and weighted-excess interface.

For this integration the author reopened BT's physical states and
complete augmentation/rootedness argument, QM1–QM10 and the original
conditional source gates. The only draft prose correction removes a
stray word before the shared-head sentence in Section 9. The author,
coordinating reviewer and five-flow reviewer read the complete combined
saved proof and both navigation diffs and passed them. The six local
proof targets, exact saved hashes and scoped documentation checks also
passed. This final change records those completed reviews only.

The final interface still has unbounded three-way blocks, single
memberships, physical attachment rank and graph order. A compatible
plan may discard every block. No unreviewed rooted-transfer extension,
ordinary graph replacement, forced positive excess or full-conjecture
claim is included. No numerical experiment or Lean verification is
claimed.
