# Paired middle patches have an effective boundary-dependent order bound

**Partial research (2026-11-30).** In an original minimum counterexample,
any union of paired middle atoms with $`B`$ entering and $`B`$ leaving
edges contains fewer than

```math
Q_B=(2B)^{2B}(B+1)^B\,2^{16^B}\,3^{4\cdot2^{2B}}
```

pairs. Their directed structure forces a bounded frontier. A finite parser
then supplies an actual smaller replacement preserving the complete
nonzero boundary-flow support and all cuts of size zero or one after
gluing to the same exterior. This contradicts the original minimum when
the bound is exceeded. **The boundary size and nonpaired remainder are
not bounded here.**

## 1. The atom quotient and its charge equation

Use a unit-defect bisection $`A`$ of the
[original vertex-minimum graph](ONE-UNIT-CUT-OBSTRUCTION.md#1-a-private-integer-flow-leaves-at-most-one-unit-of-deficit),
its negative family $`\mathcal B(A)`$ and the complete physical interface
$`J_A=\bigcup_{S\in\mathcal B(A)}\delta_G(S)`$.
Choose the [common corrected allocation](MIDDLE-REGION-RESIDUAL-EXCHANGE.md#1-a-corrected-integral-allocation):
each edge has endpoint allocations summing to three, and the vertex totals
are two on selected vertices and seven on unselected vertices, with
corrections $`+1_p-1_q`$. At every interface incidence the allocation
is zero on the selected end and three on the unselected end.

Every edge outside $`J_A`$ has endpoints of identical negative-shore
membership. Each component $`X`$ of $`G-E(J_A)`$ is therefore homogeneous
for these memberships. Orient interface edges from unselected to selected.
The number of negative shores containing a vertex strictly increases along
each such edge. Contracting the components of $`G-E(J_A)`$ gives a DAG;
no interface edge becomes a loop.

Let $`n_S,n_U`$ count selected and unselected vertices in $`X`$, and let
$`k_S,k_U`$ count its boundary incidences of these colours. Put
$`\eta_X=\mathbf1_{p\in X}-\mathbf1_{q\in X}`$.
Internal edges contribute three allocation units and the external
allocation is $`3k_U`$. Combining this with the cubic degree sum gives

```math
3(k_U-k_S)=5(n_U-n_S)+2\eta_X. \tag{PP1}
```

In particular, a pole-free atom has degree imbalance divisible by five.
A [paired middle atom](MIDDLE-PAIR-SPLICE-RESPONSES.md#1-opposite-colour-third-neighbors-form-middle-pairs)
is exactly two opposite-colour vertices joined by their sole non-interface
edge. Its four other incidences belong to $`J_A`$, so its quotient node
has two entering and two leaving arcs. Both poles lie outside every such
pair, since it lies in $`W\setminus R`$.

## 2. A paired patch forces a bounded frontier

Let $`U`$ be any nonempty union of paired atoms, not necessarily connected,
and let $`N`$ be its number of pairs. Retain all original edges between
the chosen pairs. Every boundary edge belongs to $`J_A`$. After contracting
each pair, the patch is acyclic with two incoming and two outgoing
incidences at every node, counting boundary legs. Its boundary therefore
has $`B`$ inputs and $`B`$ outputs. Here $`B\ge2`$, since the first
node in a topological order has both inputs outside the patch.

Inputs point from the retained exterior to selected pair vertices;
outputs point from unselected pair vertices to the exterior. Process
the pairs in topological order. Initially there are $`B`$ live input
wires. Each pair consumes two live wires and produces two. A produced
boundary output remains in a slot marked as finished and is never
consumed. Thus exactly $`B`$ slots are live after every pair. Within a
pair, process its selected vertex first; the slot count changes
$`B\longrightarrow B-1\longrightarrow B`$.

This counts current slots, not the full cut around the processed internal
vertices. If $`i`$ exterior input legs have been consumed at a completed
pair stage, directed degree conservation gives exactly $`i`$ outgoing
frontier incidences, including finished outputs. The physical cut has
$`2i\le2B`$ edges; between the two vertices its size is $`2i-1`$,
where $`i`$ now includes the newly consumed inputs. Placing the exterior
input owners first instead gives an extended-network frontier at most
$`B`$. The parser below keeps $`B`$ permanent input labels and $`B`$
live slots and respects both conventions.

## 3. A finite parser retaining the full response and low cuts

Label the input legs $`I_1,\ldots,I_B`$ and output legs
$`O_1,\ldots,O_B`$. In the graph parser each input label is represented
by its fixed exterior owner vertex. Identify input labels with the same
owner. The exterior stays fixed, and the patch response imposes no
conservation equation at these exterior owners. Output legs become graph
edges only when attached to their fixed exterior owners at the end.

A live slot records the owner of a pending edge. Initially slot $`i`$
is owned by $`I_i`$ and carries its unconsumed input. A letter consumes
two active slots, adds fresh vertices $`u,v`$, joins the old owners to
$`u`$, adds $`uv`$, and places the two new outgoing slots at $`v`$.
The selected vertex $`u`$ has two inputs and one output, and $`v`$ has
one input and two outputs. Each new slot is active or marked with its
distinct finished-output label. A letter specifies the consumed slots,
ordered replacements and finish labels. For fixed $`B`$ the alphabet is
finite.

The state consists of the following four items.

1. **Owner partition.** Retain the partition of the $`B`$ permanent input
   labels and $`B`$ live slots into equal owners. This includes repeated
   owners and owners of finished outputs. An owner can be forgotten only
   after losing its last slot and having no permanent input label.

2. **Finished outputs.** Each slot has an output label or zero for active.
   There are at most $`(B+1)^B`$ assignments. Requiring distinct nonzero
   labels only decreases this count.

3. **Complete flow support.** Retain the relation between all $`B`$
   nonzero input currents and all $`B`$ nonzero slot currents over
   $`\mathbf F_5`$. It is a subset of a universe of size $`16^B`$.
   Initially it is the identity relation. Each letter uses the entire
   two-cubic response (PP2) below. The sum is the nonzero internal-edge
   value. All earlier conservation
   equations are already imposed. This is exact Boolean support;
   it does not retain extension counts or discard any magnitude sector.

4. **Low-cut profile.** For every zero/one assignment to the at most
   $`2B`$ owner labels consistent with their partition, and two flags
   recording whether a forgotten processed vertex exists on each side,
   retain the minimum number of crossing processed edges, capped at two.
   Values at least two and unattainable flag assignments may both be
   recorded as two: only cuts of size zero or one will be used. Exterior
   edges and pending output wires are not counted yet.

The full response used in item 3 is

```math
a+b=c+d\ne0,
\qquad a,b,c,d\in\mathbf F_5^\times. \tag{PP2}
```

To update the cut profile, choose sides for the fresh vertices $`u,v`$.
The three newly processed edges contribute

```math
[\mathop{\mathrm{owner}}(s_1)\ne u]
+[\mathop{\mathrm{owner}}(s_2)\ne u]+[u\ne v], \tag{PP3}
```

where brackets compare sides. Retain the unconsumed owners, give both new
slots owner $`v`$, and forget $`u`$ and any old owner losing its last
label. Update the two flags by the newly forgotten vertices. Minimize
over their sides and the old flags with the new boundary bits fixed,
and cap at two. All added costs are nonnegative, so the sentinel two
cannot produce a false cut of size zero or one. Conversely every such
low cut is represented. Edges with the same old owner are counted
separately.

The flags retain disconnected prefix pieces and components without a
live owner. Finished outputs remain live owners. No connectivity of a
prefix is assumed. There are at most $`(2B)^{2B}`$ owner partitions,
$`2^{16^B}`$ support relations and $`3^{4\cdot2^{2B}}`$ cut profiles.
Thus the number of states is at most

```math
Q_B=(2B)^{2B}(B+1)^B\,2^{16^B}\,3^{4\cdot2^{2B}}. \tag{PP4}
```

No unbounded internal vertex name is part of the state. Its partition
of current boundary labels is sufficient for every later letter.

## 4. Repeated prefixes give an admissible smaller graph

If $`N\ge Q_B`$, two of the $`N+1`$ prefix states agree. Delete the
nonempty interval of pair letters between them and execute the unchanged
suffix on the earlier prefix. Equal owner partitions and finish labels
make every suffix operation valid. Remaining letters introduce fresh
vertices, producing a concrete cubic patch with fewer pairs and exactly
the same labelled interface and owner coincidences. Deterministic state
composition preserves its final support relation and low-cut profile.

Glue it to the **same exterior** $`G-U`$. Input edges are oriented from
their original exterior owners into the patch; output edges go from their
recorded patch owners to the original exterior endpoints. The labels
retain these orientations. Full support equality proves equivalence of
nowhere-zero five-flow existence after gluing, because the exterior's
feasible boundary-current relation is unchanged.

The glued graph also retains connectedness and bridgelessness. For a
proposed nontrivial cut of size zero or one, fix the sides of all exterior
vertices and boundary-owner labels. Its crossing count is the sum of the
fixed exterior/output-edge contribution and the processed-edge
contribution. The latter has an attained profile minimum zero or one
with the prescribed flags. Equal profiles realize a corresponding cut
in the original glued graph, with both shores nonempty: the exterior
vertices, owner bits and forgotten-side flags retain that information.
The converse is identical. The exterior includes the distinct poles
$`p,q`$, so this is not a vacuous one-vertex cut test.

Every retained internal vertex is cubic and every exterior vertex keeps
the same incidences. The shorter graph need not retain simplicity, girth,
cyclic connectivity or the bisection. The original minimum is among
bridgeless non-five-flow graphs, and the replacement preserves membership
in that class. Any loops or parallel edges are permitted in this comparison.
The smaller nonflow graph contradicts that minimum. Hence

```math
N\lt Q_B \tag{PP5}
```

for every paired-only patch with $`B`$ entering and $`B`$ leaving legs.
This is an explicit replacement theorem, not just finiteness of an
abstract set of boundary responses.

## 5. The remaining nonpaired part

If paired atoms exist, take $`U`$ to be their union, even if disconnected.
Every one of its $`2B`$ boundary incidences is incident with a remaining
vertex, so

```math
2B\le3|V(G)\setminus U|.
```

Thus the number of paired vertices is controlled in terms of the order
of the nonpaired remainder. Neither that remainder nor $`B`$ is bounded.
The charge identity PP1 allows nonpaired balanced atoms and nonzero
imbalances divisible by five. This proof does not exclude either case
or establish a universal finite core.

The [bridge-path extension](MIDDLE-BRIDGE-PATH-COMPRESSION.md) applies the
same parser to a larger actual pair network. It removes long middle tree
paths and pendant bridge paths from that remainder, leaving the extremal
shores, middle two-core size and number of nonpaired tree atoms as the
three uncontrolled parameters.

## Written-proof review

On November 30, 2026, the coordinating researcher and independent
three-flow researcher read and passed the complete actual PP1–PP5 draft.
They checked the charge equation, both frontier conventions, repeated
input owners and finished outputs, full support relation, capped cut
profile and flags, literal prefix splice and same-exterior minimum
comparison. Both reviewers also passed the complete saved proof and its
navigation on November 30, 2026. No enumeration, numerical test or formal
verification is claimed.
