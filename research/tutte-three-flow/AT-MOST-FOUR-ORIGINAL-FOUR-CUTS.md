# At most four nontrivial original four-cuts

**Reviewed partial theorem, December 1, 2026.** Let $`G`$ be a globally
vertex-minimum four-edge-connected loopless multigraph without a
nowhere-zero $`\mathbb F_3`$-flow, allowing parallel edges in the
minimum class. Then $`G`$ has at most four distinct unoriented
nontrivial four-edge cuts. The count includes all crossing cuts:
in fact no two of these cuts cross.

The proof uses the original source and the already proved
[four-port replacement and positive-gluing arguments](TENSOR-SECTIONS.md#support-replacement-across-four--and-five-edge-cuts).
It does not impose a marked-core minimum, regularity, or essential
five-edge connectivity. No bound on the sizes of the resulting
pieces follows.

## 1. Support order and the crossing exclusion

Put $`n=|V(G)|`$. For a nontrivial four-cut shore $`S`$, cap its
four ports by one vertex. This is a smaller four-edge-connected
graph, so its flow gives a nonempty projective boundary support
$`P_S`$. The four nonzero ternary currents have two signs of
each kind, giving three projective types. The two original
shore supports are disjoint, so
```math
                       |P_S|\in\{1,2\}.                    \tag{FCT1}
```

Every induced four-cut shore is connected and bridgeless. It
cannot have two components, each needing at least four ports.
For a proper nonempty internal split with internal cut size
$`c`$ and $`t`$ of the four ports on one side, original
connectivity gives $`c+t\ge4`$ and $`c+4-t\ge4`$, hence
$`c\ge2`$.

Suppose $`S,T`$ are any two nontrivial four-cut shores and
$`|P_S|\le|P_T|`$. Port permutations induce all permutations of
the three projective types, so a fresh copy of $`S`$ can be
relabeled to have its support contained in that of $`T`$.
Replace $`T`$ by this copy. The inserted piece and retained
exterior are both connected and bridgeless. A cut splitting both
has at least two internal crossing edges in each; cuts splitting
only one have the size of an original cut of that piece or its
complement. The joining cut has size four. Thus the replacement
is four-edge-connected.

A flow on it would extend across the original $`T`$, contrary
to absence on $`G`$. Comparing orders gives
```math
 |P_S|\le|P_T|\quad\Longrightarrow\quad |S|\ge|T|.           \tag{FCT2}
```
Equal support cardinalities force equal shore orders. Along a
strictly nested chain, support cardinality strictly decreases.
By FCT1 such a chain has at most two shores.

Now suppose two original four-cuts $`A,C`$ cross, with four
nonempty regions $`X=A\cap C`$, $`Y=A\setminus C`$,
$`Z=C\setminus A`$, $`W=V(G)\setminus(A\cup C)`$.
Cut submodularity and original four-edge connectivity give
```math
 |\delta_G(X)|=|\delta_G(Y)|=
 |\delta_G(Z)|=|\delta_G(W)|=4.                            \tag{FCT3}
```
For example $`|\delta_G(X)|+|\delta_G(W)|\le8`$, while each
summand is at least four; use the other uncrossing for $`Y,Z`$.
The original minimum has no degree-four vertex by
[OR8](ORBIT-SEPARATION-FORCES-A-SMALLER-CUT.md#3-a-six-port-contraction-excludes-orbit-separation).
Consequently none of these regions is a singleton, and all
four cuts are nontrivial. But
```math
                    X\subsetneq A\subsetneq V(G)\setminus W
```
is a strict three-shore chain of four-cuts, contradicting FCT2.
Hence:

**FCT4.** All nontrivial original four-cuts are mutually compatible.
This uses the original degree-four exclusion; it is not asserted
for arbitrary four-edge-connected graphs.

## 2. The common size pair and the last possible five cuts

If every four-cut shore has one supported type, equal support
cardinalities force all their orders to be $`n/2`$. Distinct
unoriented bisections cross, so FCT4 permits at most one cut.

Otherwise let $`a`$ be the common order of the two-type shores,
and $`b`$ the common order of the one-type shores. FCT2 gives
$`a\le b`$. The complement of a two-type shore must have one
type, so $`a+b=n`$. If $`a=b`$, every cut is a bisection,
again permitting at most one cut. A cut with one-type support
on both sides would give $`2b=n`$, forcing this same equality.

It remains to consider $`a<b`$. Every four-cut then has one
two-type shore of size $`a`$ and one one-type shore of size
$`b`$. The smaller shores of distinct cuts are pairwise
disjoint: they cannot contain one another, their union has size
less than $`n`$, and any intersection would make the cuts cross.

The existing
[duplicated-port and five-copy proof](TENSOR-SECTIONS.md#support-replacement-across-four--and-five-edge-cuts)
applies to each such four-port fragment: its cap is
four-edge-connected and a type is missing. It constructs a
four-edge-connected nonflowable graph on $`5a+1`$ vertices,
without a regularity assumption. Therefore
```math
                           n\le5a+1.                      \tag{FCT5}
```
Since $`a\ge2`$, disjointness already bounds the number of cuts
by five.

Suppose there are five. Their five disjoint two-type shores use
$`5a`$ vertices, so FCT5 leaves zero or one vertex outside.
If none is left, the original graph is a complete wiring of
four-port fragments supporting two types each. Every such wiring
has a nowhere-zero three-flow. Here is the direct positive-gluing
proof: if a fragment's missing type is $`12\mid34`$, internally
pair ports $`1,2`$ and $`3,4`$. These chosen pairs and the
external wires form disjoint alternating circuits. Orient them.
Each fragment then receives one of its two supported types,
which extends internally; the extensions glue.

If one vertex $`v`$ is left, its degree is even. Summing the
five fragment boundaries counts every edge between fragments
twice and every edge at $`v`$ once, so
```math
             \deg_G(v)=20-2e(\text{between the five shores}).
```
Pair the incidences at $`v`$ arbitrarily and replace each pair
by a wire between its two other endpoints. This gives a complete
wiring of the same five four-port fragments. The preceding
circuit argument permits wires between ports of the same fragment,
so loops in the wiring cause no exception. Lift its nonzero
currents back through $`v`$. Each pair has opposite outward
currents there, restoring conservation and producing a flow on
the original graph.

Both cases contradict absence. We conclude
```math
 \boxed{\#\{\text{nontrivial unoriented four-cuts of }G\}\le4.}
                                                               \tag{FCT6}
```
If all such cuts are bisections, the sharper bound is one.
The conclusion counts original cut interfaces, not a number of
vertices inside a remaining region.

## Review and scope

The author read the complete saved proof and reopened the
complete earlier support-order, five-copy and positive-gluing
arguments. An independent reader checked all 152 lines at SHA-256
8b1eae9a9f7dec0c55945657cbba00cf0532be86d8e306c2276328a87fa902a8,
reopening those complete source arguments and using its current
OR8 review. The crossing exclusion, both-one and equal-size cases,
and the last even-degree vertex with possible self-wires all passed.
The author read the final status, receipt and navigation changes.
Scoped Markdown, repair idempotence, Pandoc mathematical conversion,
heading targets, controls, whitespace and EOF checks passed.
No new external theorem, numerical enumeration or formal verification
is used.
This closes the crossing-cut gap for the original four-cut
family only; it does not bound all five-cuts or original order.
