# Surplus-path exclusions for a prescribed pole reversal

Refine the full joint minimum by first minimizing physical leaf
deficiency and then maximizing the number of flexible pole edges.
Under the exact internal-neighbor hypotheses of the saved two-edge
pole reversal, its discarded leaf and the old pole's saturated leaf
neighbors cannot belong to the specified surplus-colour path
components. The proof constructs a matching after the reversal before
invoking either added objective. It does not force a reversal or bound
the number of surplus components.

Use the [full variable-pole minimum GI12](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum),
[PT2 pole components](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md#2-the-two-pole-components-are-explicit),
and the [physical leaf graph and deficiency](PHYSICAL-LEAF-DEFICIENCY.md#2-the-exact-matching-deficiency).
The selected bisection is $`A`$, the endpoint allocation is $`x`$,
and its totals are $`d_A+1_p-1_q`$. Flexible edges have allocations
one and two; saturated edges have allocations zero and three.
Write $`Z`$ for the pole-free flexible leaves and $`u`$ for their
physical leaf graph's maximum-matching deficiency.

## 1. Refine the minimum while retaining both original objectives

Among all full GI12 minimizers, minimize $`u`$. Among those, maximize
$`f_p+f_q`$, where PT2 gives $`f_p,f_q\in\{0,1\}`$, the flexible
degrees of the two poles. These choices are finite and nonempty. They
retain the full GI12 minimum and every PT conclusion.

Assume exactly the [PL1 hypotheses](LEAF-DEFICIENCY-EXCHANGES.md#1-a-zero-cost-pole-reversal):
the positive pole $`p`$ is selected and isolated in the flexible
forest; its tail-three edge leads to an ordinary selected
**flexible-internal** vertex $`b`$; and a flexible neighbor $`c`$
of $`b`$ is ordinary, unselected and **flexible-internal**.
The two-edge transport $`p\to b\to c`$ gives another full GI12
minimizer, with new positive pole $`c`$ and new unselected pole edge
$`cd`$. By the [exact physical leaf replacement PL2](LEAF-DEFICIENCY-EXCHANGES.md#2-the-physical-leaf-graph-changes-by-one-vertex-replacement),

```math
 Z'=(Z\setminus\{d\})\cup\{p\},\qquad
 f_p'=1,\quad f_q'=f_q,\quad f_p=0.
 \tag{PX1}
```

Here $`f_p'`$ denotes the flexible degree of the new positive pole.
The vertex $`d`$ is an old ordinary unselected leaf, and the old
component through $`b,c,d`$ is pole-free. The physical leaf graph
changes exactly by deleting $`d`$ and adding $`p`$ with its saturated
edges to retained leaves.

Thus any construction showing $`u'\le u`$ contradicts the fourth
objective: third-objective minimality would give $`u'=u`$, whereas
$`f_p'+f_q'=f_p+f_q+1`$.

## 2. The removed leaf avoids unselected-surplus paths

Suppose $`d`$ belongs to an odd-order physical leaf path whose surplus
colour is unselected. Choose a maximum old leaf matching $`N`$
exposing $`d`$. This is possible at every surplus-colour vertex of an
odd bipartite path, including an isolated vertex: deleting the vertex
leaves two even path pieces, each with a perfect matching.

Remove $`d`$ and add $`p`$ unmatched. Every edge of $`N`$ remains in
the new physical leaf graph. The vertex count is unchanged, so
$`u'\le u`$, contradicting PX1. Consequently

```math
 d\text{ lies in no unselected-surplus odd physical leaf path.}
 \tag{PX2}
```

Because $`d`$ is unselected, PX2 also says that every maximum matching
of its old leaf component covers $`d`$. That component is an even
path, an even cycle, or an odd selected-surplus path.

## 3. The old pole's saturated leaf neighbors avoid those paths

Suppose an old saturated neighbor $`z`$ of $`p`$ is an unselected
leaf in an odd unselected-surplus component $`H`$ of the old physical
leaf graph. By PX2, $`z\ne d`$ and $`H`$ differs from $`d`$'s
component. Choose a maximum old matching $`N`$ exposing $`z`$.
In $`d`$'s separate component it covers $`d`$ by an edge $`dy`$.

Delete $`dy`$ and $`d`$, add $`p`$, and add the physical edge $`pz`$.
PL2 guarantees that every retained $`N`$ edge and $`pz`$ belongs to
the new physical leaf graph. The resulting matching has exactly
$`|N|`$ edges on $`|Z|`$ vertices. Hence again $`u'\le u`$, and
PX1 gives a contradiction. Therefore

```math
 \text{No old saturated neighbor of }p\text{ lies in an odd}
 \quad\text{unselected-surplus physical leaf component.}
 \tag{PX3}
```

This assertion concerns physical leaf neighbors. It does not restrict
neighbors outside $`Z`$ or identify different owners or parallel
incidences. In the simple original graph the physical edges used above
are distinct; $`z\ne d`$ was proved from PX2, not assumed.

The negative-pole statement follows by replacing $`A`$ with its
complement, $`x`$ with $`3-x`$ and swapping $`p,q`$. The excluded
surplus colour is then selected. This preserves the corrected-demand
convention and all four objectives.

## 4. The internal-neighbor hypothesis remains necessary

PX2–PX3 strengthen the conditional PL obstruction: under its actual
internal-neighbor hypothesis, the new pole's discarded ordinary leaf
and every old pole leaf neighbor avoid the specified surplus paths.

The old pole's tail-three neighbor may instead be a flexible leaf,
including a whole two-vertex opposite-colour flexible component.
Neither that case nor a globally forced route to the PL configuration
is addressed. The number of surplus components and all external
incidences remain unbounded. No full-cover, deficiency upper bound,
packet-existence or finite-core conclusion follows.

A [three-edge continuation](THREE-EDGE-POLE-MATCHING-COMPARISON.md)
handles one selected-leaf/selected-internal route separately. It
replaces two old leaves and computes the exact matching change through
an incidence matching on the remaining surplus path components. Its
rank must fall short of the deletion loss at this refined minimum;
the opposite-colour relay and the global forcing question remain.

## Written-proof review

Two independent collaborators read and passed the complete PX1–PX3
draft. They checked that the refined objectives retain the full GI12
minimum, the exact PL leaf replacement, exposure of a chosen surplus
vertex, and the remove-$`dy`$/add-$`pz`$ matching construction. Both
checked the distinct-component and corrected-demand guards using the
previously reviewed PT/PB/PL dependencies. Both then read and passed
the complete saved proof and both navigation diffs at the recorded
physical hashes; the independent flow reviewer also verified all five
local proof targets. Scoped Markdown, control bytes, final newlines
and whitespace checks passed. The final change records only these
completed reviews. No numerical test, enumeration or formal
verification is claimed.
