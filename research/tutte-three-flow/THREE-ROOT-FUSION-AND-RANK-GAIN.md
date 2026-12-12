# Three-root fusion reduces actual support rank

**Reviewed partial research, 2026-12-01.** Three overlapping physical roots can eliminate two selected head coordinates. Absorbing zero, one or two incoming selected paths improves the weighted excess by at least two, one or zero, respectively, against an explicitly fixed old sector. All original edges, owners and ports remain; this compresses packet support and does not contract the graph.

The [original conditional source gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates) remain. The argument uses the full weak-class potential minimum of BT/AC/QM, and gives no fusion-packing or graph-order bound.

## 1. A physical overlap path of three roots

Use the [actual orientation D, negative core R, excluded q and eligible good roots](WEIGHTED-ROOTED-BASIN-TENSORS.md#1-physical-data-and-active-basin-states). The [one-pair availability convention](ALL-CHOICE-ACYCLICITY-AND-INCOMING-FUSION.md#1-source-port-availability-and-the-neutral-route-relation) gives a root v q-free selected availability
sets L_v1,L_v2,L_v3 with

```math
A_v=L_{v1}\cap L_{v2}\ne\varnothing,\qquad
B_v=L_{v3},\qquad B_v\cap(L_{v1}\cup L_{v2})=\varnothing.
```

Each membership means an actual selected entry edge and its unique
unselected single-arm path to the specified physical port of R. The
predecessor basins of distinct physical R ports are disjoint. Different
selected entry tails can coincide only as actual vertices; their
physical edges are never identified.

Suppose three distinct such roots v1,v2,v3 satisfy

```math
a\in A_{v_1}\cap A_{v_2},\qquad b\in A_{v_2}\cap A_{v_3}.\tag{TH1}
```

At a, the two memberships use at least four distinct outgoing physical
edges, one into each of four different R-port basins (direct ports
included). Every selected vertex other than q has outdegree at most
four. Thus these are all outgoing edges at a, exactly one per port.
The same holds for b. In particular a and b are ordinary selected
vertices or selected majority owners, never minority owners or q.
They are distinct: a=b would require six different outgoing edges.
Neither can be a double head of any third root.

Their four-edge exhaustion has two further consequences. Neither head
can be an entry tail of any other root port outside the four just
listed. Also neither has an outgoing edge to a selected vertex: each
outgoing edge either enters its unselected R-port basin or ends
directly in R. In particular no directed path among selected vertices
can start at, or pass internally through, a or b.                (TH2)

Fix the two a-arms at v1, the two b-arms at v3, and at v2 fix the
a-arm through its first paired port and the b-arm through its second
paired port. These six chosen arms are physically compatible: they
use six distinct R ports and disjoint unselected interiors. At a the
chosen arms use three of its four outgoing incidences, as they do at b.
The fourth outgoing incidence and every incoming incidence remain
unused original edges in this first sector; none is deleted.

On the isolated third port of vi choose any normalized active basin
polynomial C_i allowed by BT, including permitted full quintic merges.
Its augmentation is one; every surviving monomial has a physical
active state and exponent-coordinate sum one. These three isolated
basins are disjoint from all six chosen paired-port basins. Their
selected entry tails avoid a,b by TH2. A state with t_i full merges
uses 1+3t_i selected entry incidences.

## 2. The no-incoming fusion

Activate all three roots with the fixed six paired arms and one state
from each C_i. Both a and b have three outgoing chosen edges and no
incoming chosen edge. They are therefore two hidden Q vertices of
divergence +3. The three roots have divergence -3, and each full
unselected quintic merge has divergence -3. All other unselected
vertices on the arms are neutral relays. The actual boundary polynomial
of this restricted active support is

```math
C_1C_2C_3.\tag{TH3}
```

The hidden a,b coordinates cancel modulo three. With t full merges,
there are 3+3t selected boundary incidences. If these are balanced
modulo three, their actual counts are zero or three, because they
are distinct outgoing edges at selected vertices of outdegree at most four.
There are 1+t external Q vertices. Together with the two hidden Q,
this balances the three R roots and t full merges.

Every chosen arm and merge has a directed path to an active R root.
Thus any balanced boundary state here is a literal rooted QM packet.
The construction uses no incoming basin at a or b and works when
either head is a majority owner or has only q as an incoming source.
In particular a common selected label in B_v1,B_v2,B_v3 is impossible:
three single arms at that label would already balance TH3. The complete
original graph, including the two unused outgoing head incidences,
is retained.                                                 (TH4)

## 3. Incoming selected paths and the exact four-state response

Now take a [permitted positive-length selected-path system](SELECTED-RELAY-RANK-AUGMENTATION.md#8-physical-path-columns-remove-relay-interior-rank-cost) F_*. Its paths are directed D paths entirely among selected vertices,
avoid q, have pairwise disjoint interiors, share only endpoints and
no physical edge, and their interiors avoid all permitted basin-entry
tails. The endpoint graph has indegree at most one. As in BT, one path column
has already been omitted from every odd endpoint PATH cycle; physical
length parity is not substituted for path-column parity.

By TH2, at most one path in F_* can end at each of a,b, and neither
head can occur anywhere else in F_*. Denote the paths, when present,
by f_a:c->a and f_b:d->b. Their starts are outside {a,b}; they may
coincide with each other or with other permitted selected tails. All
their physical interiors obey the preceding disjointness conditions.
Let j be the number of these present paths, so 0<=j<=2. Each is a
terminal edge of the endpoint pseudoforest, hence lies on no endpoint
cycle. Removing them does not change the retained even-cycle count.

Consider exactly the following old three-root sector:

```math
B_1=X^{2e_a}C_1,\qquad B_2=X^{e_a+e_b}C_2,\qquad
B_3=X^{2e_b}C_3.\tag{TH5}
```

together with the optional old path columns e_c-e_a and e_d-e_b.
Every root factor uses its fixed paired arms when active. Let x_i
indicate selection of root vi, and let y_a,y_b indicate the incoming
paths; an absent path has indicator zero. Modulo-three balance at the
two heads is exactly

```math
2x_1+x_2-y_a=0,\qquad x_2+2x_3-y_b=0\quad\text{in }\mathbb F_3.\tag{TH6}
```

All five indicators are binary. If x_2=0, these equations force
x_1=x_3=y_a=y_b=0. If x_2=1, each side independently has exactly two
possible choices when its path is present:

- outer root active, incoming path inactive;
- outer root inactive, incoming path active.

Without the path only the first choice is available. At a chosen
outer-root side, its head has divergence 3. At an incoming-path side,
its head has one incoming path and the one outgoing arm to v2, and is
a neutral relay. Thus these are the complete binary head-balanced
states of this specified old sector, not a claim about every $`\Gamma`$
boundary response.

For a side without its path put K_a=C_1 or K_b=C_3. For a side with
its path put

```math
K_a=-C_1-X^{e_c},\qquad K_b=-C_3-X^{e_d}.\tag{TH7}
```

These polynomials have augmentation one over $`\mathbb F_3`$, since -1-1=1.
The normalized active macro-polynomial is

```math
C=C_2K_aK_b.\tag{TH8}
```

Every monomial with a nonzero coefficient has a physical realization
from TH6. Cancellation cannot create an illegal state: choose any
nonzero contributing term and then a physical state in each active
C_i. Its exponent has coordinate sum zero, and a,b are absent from
its boundary support. Different choices can have the same exponent;
neither counts nor an unsigned bijection of coefficients is claimed.

If k outer roots are active, the support has 1+k R roots, k hidden
Q vertices, and 2-k incoming paths (with unavailable alternatives
simply forbidden). Its selected boundary incidence count is

```math
(1+k)+3t+(2-k)=3+3t.\tag{TH9}
```

where t counts full merges in the actually active isolated basins.
The starts of incoming paths each contribute one actual outgoing
edge to this count. Modulo-three balanced boundary gives 1+t external
Q vertices, balancing 1+k+t total roots with k hidden Q. All incoming
paths run through their neutral heads to v2. Other active states run
to their own R roots. Thus every nonempty balanced macro support is
rooted. Every unused root port, head incidence and path remains in
$`\Gamma`$; it is only absent from the chosen physical support.

## 4. Simultaneous physical compatibility and weighted forcing

Choose vertex-disjoint triples of candidate R roots satisfying TH1.
Their hidden head labels are automatically disjoint: each head can
belong to only its two specified roots by the four-edge budget. No
head can be an isolated-port entry of any root in another triple, or
of any remaining root. All R-port basin interiors remain disjoint.
Incoming paths are taken from the one common permitted F_* system,
and each belongs to only one triple. Their simultaneous compatibility
is therefore literal, not a choice of different orientations or paths
for different states.

Replace each triple and its j incoming path columns by its macro C.
Keep all remaining root factors and all remaining paths. At a hidden
head, no remaining path is incident, by TH2 and indegree at most one. No other
active root can use one of its outgoing incidences. Thus the hidden
balance calculation remains valid in every simultaneous macro state.
Boundary labels may coincide, but their physical outgoing edges are
distinct and their total counts remain bounded by actual D outdegrees.

Let W_new be the actual $`\mathbb F_3`$ span of every surviving monomial exponent
in the new macros and remaining root factors, and all remaining path
columns. Write $`F_{\rm rem}`$ for the remaining path family and
$`e_*`$ for its unchanged even-cycle count. For any assigned
augmentation orders nu in $`\mathbb F_3[W_{\rm new}]`$, the inequality

```math
\sum_{\text{macros and remaining roots}}\nu
  +|F_{\rm rem}|>2\dim W_{\rm new}\tag{TH10}
```

forces a rooted physical QM packet. Indeed the same augmentation
ideal has nilpotence index 2 dim W_new+1. The star-free coefficient
is still $`2^{e_*}`$, which is nonzero: the
absorbed incoming paths lay on no cycle. Some identity term must
therefore select a root or macro factor. A selected macro contains
its central R root, so the R support is nonempty.

Unfold every selected macro using TH6--TH9 and every remaining root
using BT. At all selected boundary labels the modulo-three identity
and the actual divergence interval [-1,4] give divergence 0 or 3.
All unselected support vertices already reach an active R root.
The selected vertices not reaching an R root have no outgoing edge
from their set. Summing their nonnegative divergences forces no
incoming edge either; they form isolated neutral directed cycles.
Remove those components. This is exactly the [automatic-rootedness argument in BT](WEIGHTED-ROOTED-BASIN-TENSORS.md#4-weighted-order-forcing-and-its-literal-reconstruction) and gives every [QM hypothesis](DIRECTED-EXCESS-CORE-EXCHANGE.md#9-rooted-full-quintic-merges-outside-the-core), including all three
physical ports of each selected R root, all five incidences of every
full quintic merge, q avoidance and the original complete potential.
Thus $`\Delta\Psi\le-2`$. TH10 is impossible at the stated $`\Psi`$ minimum.

## 5. Exact old/new support spaces and the quantitative gain

For one triple, let W_old be the actual support span of the old sector
TH5, the original F_*, and all other unchanged root polynomials.
The linear projection to coordinates (a,b) is surjective on W_old:
every monomial of B_1 projects to (2,0) and every monomial of B_3
projects to (0,2), and these supports are nonempty by normalization.

Every monomial exponent of the new C is a sum of old exponents:
use the exponent of B_2 and, independently on each side, either
an exponent of its outer B_i or the corresponding incoming path
column. The two head coordinates sum to zero in all these cases.
All unchanged roots and unabsorbed path columns have zero head
coordinates by TH2 and the complete removal of the incoming paths.
Consequently

```math
W_{\rm new}\subseteq W_{\rm old}\cap\ker(\mathop{\mathrm{pr}}_{a,b}),
\qquad \dim W_{\rm new}\le\dim W_{\rm old}-2.\tag{TH11}
```

This statement uses actual surviving supports, not first moments.
For t disjoint triples, the same projection to their 2t head
coordinates is surjective: an outer root at each side supplies a
nonzero vector on exactly its own head coordinate. Thus the rank
drop in TH11 is at least 2t simultaneously.

Every one of the three old root factors 1-B_i has augmentation
order EXACTLY one: its first moment has nonzero head projection
(2,0), (1,1), or (0,2). Each absorbed path factor also has exact
order one, since its column has nonzero head projection. This
remains true even when its C_i alone has special higher-order data.

All assigned orders of the unchanged factors are retained in the
new support algebra. To see this, extend a basis of W_new to one
of W_old. The group-algebra presentation by truncated variables
then gives $`I_{\rm old}^n\cap\mathbb F_3[W_{\rm new}]=I_{\rm new}^n`$
for every n.

Define weighted excess as sum of the assigned root/macro orders,
plus the path-factor count, minus twice the actual support rank.
For one triple, any verified new macro order nu_C>=1 gives

```math
\mathcal E_{\rm new}-\mathcal E_{\rm old}
 \ge\nu_C-3-j+4=\nu_C+1-j\ge2-j.\tag{TH12}
```

For a disjoint packing these gains add. In particular no-incoming
fusion improves the excess by at least two, one incoming path by
at least one, and two-path absorption never decreases it. Higher
verified macro orders improve this inequality further. At a $`\Psi`$
minimum the old sector therefore satisfies the strengthened bound

```math
\mathcal E_{\rm old}+\sum_{\text{triples }T}(2-j_T)\le0.\tag{TH13}
```

This comparison is for the explicit old sector TH5. It does not
assert that restricting an arbitrary previously optimized basin
polynomial to these paired-arm choices preserves its old rank or
augmentation order. Orders of all unchanged factors are retained.
The support ranks in both spaces must be those of the actual
chosen polynomials and path system.

## 6. Packing scope and the residual interface

Form the multigraph on one-pair roots whose edges are their shared
double heads; one label can join at most two roots. A path of two
edges with three distinct root vertices is eligible for TH1. A
maximal vertex-disjoint packing of such paths leaves an induced
graph with at most one distinct neighbor at every remaining root,
otherwise another triple could be added. Parallel head labels
between a pair of roots may still be numerous. The packing need
not cover most roots, and the theorem gives no bound for the
number or size of its unused isolated/pair components.

Incoming-path absorption retains their chosen physical paths and
all original unselected basins. It does not include arbitrary
additional incoming-basin states unless their simultaneous physical
compatibility and old support-space comparison are separately proved.
Genuine three-way junctions, remaining private heads and the actual
support rank remain open. No ordinary graph replacement, reduction
of the original T measure, bound on $`\Gamma`$'s order, or unconditional
upstream flow theorem follows.

## Written-proof review

The three-flow researcher wrote and read the complete TH1–TH13 proof and reopened the physical basin, path and rooted-quintic return interfaces. The coordinating and independent five-flow reviewers each read the full actual draft and passed its proof and dependencies. The reviews include all inactive outer-root alternatives, physical disjointness, terminal-path cycle guards, actual support projection, augmentation-filtration intersection and the fixed-old-sector limitation.

The author, coordinating reviewer and independent five-flow reviewer each read the complete saved proof and all three navigation diffs and passed the final package. No numerical test or formal verification is claimed.
