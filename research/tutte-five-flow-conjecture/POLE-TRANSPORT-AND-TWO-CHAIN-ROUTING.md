# Choosing the correction poles removes flexible branching

**Partial research (2026-11-30).** At the full joint minimum over
bisections, allocations **and pole positions**, the flexible graph is a
union of paths. Each pole component is either an isolated vertex or one
monochromatic edge. For every legal cycle packet, the updated union
$`F\cup N`$ consequently has maximum degree two, including at the
poles. Under the separate physical leaf-cover hypothesis, the routing
defect improves from six open chains to two.

This uses the [full variable-pole minimum GI12](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum),
not its weaker fixed-pole variant. It does not construct a physical
cover, a graphic-closure-certified interface packet or a finite core.
The [physical-deficiency continuation](PHYSICAL-LEAF-DEFICIENCY.md)
now excludes a full cover in the assumed minimum counterexample;
the incomplete-cover bound PT7 retains the relevant unmatched-leaf cost.
The [earlier six-chain theorem](CONNECTOR-ROUTING-AND-SELECTION.md#7-the-pole-exception-has-weighted-boundary-at-most-six)
retains its wider fixed-pole scope.

## 1. Moving a correction preserves the bisection

Use the original simple cubic minimum counterexample and GI12.
End allocations lie in $`\{0,1,2,3\}`$, sum to three on every edge,
and have totals $`d_A+\mathbf1_p-\mathbf1_q`$, where $`d_A`$ is two
on selected vertices and seven on unselected ones. Minimize
$`(|\mathcal B(A)|,|F_x|)`$ over **all** admissible quadruples
$`(A,p,q,x)`$. Either pole colour is allowed: their totals are
$`\{3,8\}`$ and $`\{1,6\}`$.

The negative family is nonempty. For each negative shore $`S`$,
the [allocation identity](MIDDLE-BRIDGE-PATH-COMPRESSION.md#1-positive-allocation-reachability-identifies-the-middle-atoms)
gives
```math
 \sum_{\substack{e\in\delta_G(S)\\v\in e\cap S}}x(v,e)
                  =-1+\mathbf1_{p\in S}-\mathbf1_{q\in S}.
```
Nonnegativity forces $`p\in S`$, $`q\notin S`$, and zero inside
boundary allocation. Every flexible edge has positive allocations at
both ends, so its ends have identical membership in every negative
shore. In particular $`p,q`$ lie in different components of $`F`$.

For a flexible edge $`e=pv`$, subtract one from $`x(p,e)`$ and
add one to $`x(v,e)`$, leaving $`A`$ and all other allocations
unchanged. The old $`1/2`$ or $`2/1`$ allocations stay in
$`[0,3]`$. The old pole becomes ordinary and $`v`$ receives exactly
the positive correction. Also $`v\ne q`$, by component separation.
This is another admissible quadruple.

If $`x(p,e)=1`$, this deletes one flexible edge. If $`x(p,e)=2`$,
it leaves the flexible edge set unchanged. The negative family is
literally unchanged in both cases because $`A`$ is fixed.

Dually, for $`e=qv`$, add one at $`q`$ and subtract one at $`v`$.
This moves the negative correction. An old allocation two at $`q`$
deletes the flexible edge; an old allocation one retains it. Therefore
the joint minimum satisfies
```math
 \begin{gathered}
 \text{no flexible incidence at }p\text{ has allocation }1,
 \\ \text{no flexible incidence at }q\text{ has allocation }2.
 \end{gathered}
 \tag{PT1}
```
These are single-edge updates, not two-arc walks on one physical edge.
A cost-zero transport produces another full minimizer, so PT1 also
holds at its new poles.

## 2. The two pole components are explicit

If $`p`$ is selected, its total three permits
$`(3,0,0),(2,1,0),(1,1,1)`$. PT1 excludes the last two, so
$`p`$ is isolated in $`F`$. If $`p`$ is unselected, its total
eight gives $`(3,3,2)`$: it is a flexible leaf with allocation two.

In that second case its flexible neighbor $`v`$ is ordinary, with
allocation one on $`pv`$. If selected, $`v`$ has ordinary multiset
$`(1,1,0)`$. Transport $`p`$ to $`v`$ across $`pv`$, a
cost-zero move. The new pole has allocation two on $`pv`$ and
allocation one on its other flexible edge, contradicting PT1 at that
equally minimizing quadruple. Thus $`v`$ is unselected, with multiset
$`(1,3,3)`$, and is also a flexible leaf. The entire component is
the single edge $`pv`$, with both vertices unselected.

If $`q`$ is unselected, its total six permits
$`(3,3,0),(3,2,1),(2,2,2)`$; PT1 leaves only the first, so
$`q`$ is isolated in $`F`$. If selected, it has multiset
$`(1,0,0)`$ and a single flexible incidence one. Its ordinary
neighbor $`v`$ has allocation two. If unselected, that neighbor has
$`(2,2,3)`$. A cost-zero negative-pole transport would leave
allocation two on its other flexible edge, contradicting PT1. Hence
$`v`$ is selected with multiset $`(2,0,0)`$, and this entire
component is the single selected-selected edge $`qv`$.

The exhaustive alternatives are
```math
 \begin{array}{c|cc}
 &\text{isolated in }F&\text{one-edge component of }F\\ \hline
 p&\text{selected}&\text{both vertices unselected}
 \\ q&\text{unselected}&\text{both vertices selected}.
 \end{array}
 \tag{PT2}
```
The pole components are disjoint. All other flexible degrees are one
or two, and $`F`$ is a forest by GI12. Thus every component of
$`F`$ is a path; only poles can be isolated. This is a consequence
of the global choice, not a statement about every corrected allocation.

## 3. Every packet has a path-and-cycle closure test

For any legal vertex-disjoint $`D_+`$ cycle packet, write $`N`$ for
its newly flexible physical edges, $`L`$ for its flexible losses,
and $`B=F\cup N`$. The
[ordinary endpoint lemma](FLEXIBLE-LEAF-PACKET-CERTIFICATE.md#1-added-flexible-edges-attach-at-ordinary-flexible-leaves)
makes $`N`$ a matching at ordinary vertices, attached only at old
flexible leaves.

An isolated pole has at most two packet incidences and hence at most
two $`N`$ incidences. At a non-isolated positive pole the saturated
allocations are both three, so it cannot be the head of an $`N`$
traversal, whose old head allocation is zero. It has at most one
$`N`$ incidence, the outgoing one. At a non-isolated negative pole,
both saturated allocations are zero, so only the incoming $`N`$
incidence is possible. In every case the degree in $`B`$ is at most
two.

Thus every $`B`$ component is a path, a cycle or an isolated vertex.
The [componentwise graphic criterion](FLEXIBLE-LEAF-PACKET-CERTIFICATE.md#2-the-closure-test-is-componentwise-connectedness)
is exactly
```math
 \begin{gathered}
 L\text{ contains no edge of a path component of }B,
 \\ |L\cap E(Q)|\le1\quad\text{for each cycle component }Q\text{ of }B.
 \end{gathered}
 \tag{PT3}
```
Isolated vertices carry no loss. This removes the branching-pole case
at the full global minimum. It does not prove existence of a legal
packet satisfying PT3. In particular open $`B`$ paths may still
carry interface connectors.

## 4. A physical leaf cover leaves at most two open chains

Now impose [FR1](CONNECTOR-ROUTING-AND-SELECTION.md#6-a-physical-leaf-cover-gives-an-explicit-fractional-routing):
$`N`$ is a matching of physical saturated edges covering **all** leaves
$`Z`$ of the pole-free flexible paths. A projected perfect matching
using artificial path objects does not suffice.

Delete these physical edges from $`D_0`$. Give the remaining
$`M`$ arcs weight $`2/3`$ and $`L`$ arcs weight $`1/3`$, as in
FR2. Let $`R`$ be the union of the two pole components in PT2.
Then $`|R|\le4`$, and all vertices outside $`R`$ are chosen leaves
or ordinary flexible-internal vertices.

Put $`f=f_p+f_q`$. There are exactly $`f\le2`$ exceptional ordinary
leaves in $`R`$ and exactly $`f`$ internal flexible edges. Each pole
has weighted incident degree $`2-f_p/3`$ or $`2-f_q/3`$; each
exceptional leaf contributes $`5/3`$. The sum of weighted degrees in
$`R`$ is $`4+4f/3`$. Subtract twice the weight of its $`f`$
internal flexible edges, each of weight $`1/3`$. Any internal
saturated edge only decreases the boundary further. Hence
```math
                     w(\delta(R))\le4+\frac{2f}{3}\le\frac{16}{3}.
 \tag{PT4}
```
This counts each incoming or outgoing boundary arc once. No chosen
connector meets $`R`$. Chosen sources and sinks have equal total
weight $`m=|N|`$; all other vertices outside $`R`$ balance. Therefore
$`R`$ has zero net divergence and
```math
                   w(\delta^-(R))=w(\delta^+(R))\le\frac83.
 \tag{PT5}
```

The [FR flow decomposition](CONNECTOR-ROUTING-AND-SELECTION.md#8-integral-routing-leaves-at-most-six-open-chains)
now loses path weight at most $`8/3`$: contract $`R`$ solely for
bookkeeping, discard paths through it, and lift the rest literally to
$`D_0-N-R`$. Unit vertex-capacity integrality gives disjoint routes
with number
```math
            k\ge\max\!\left(0,\left\lceil m-\frac83\right\rceil\right)
                     =\max(0,m-2).
 \tag{PT6}
```
Restoring all $`m`$ chosen connectors gives genuine directed cycles
and exactly $`m-k\le2`$ open chains. The physical reverse edges
were deleted before routing, so no null two-cycle is introduced.
This bounds chain count, not chain lengths or flexible-loss budgets.

For a physical matching leaving $`u`$ vertices of $`Z`$ unmatched,
add them to $`R`$. Each adds weighted degree $`5/3`$; additional
internal edges only decrease the boundary. The same argument gives
routing deficiency at most
```math
                       \left\lfloor\frac83+\frac{5u}{6}\right\rfloor.
 \tag{PT7}
```
The parameter $`u`$ is unbounded. After discarding any open chains,
the retained closed packet's $`N`$ and $`B`$ must still be
[recomputed](CONNECTOR-ROUTING-AND-SELECTION.md#10-recompute-the-closed-packet-before-testing-its-subpackets)
before using its implication-and-conflict test.

## 5. Scope

Variable pole positions are essential. This is not an improvement under
the weaker fixed-pole assumptions alone. Each transport keeps $`A`$
and its negative family literally fixed; it is not a colour-changing
augmentation. A [full physical cover is now excluded](PHYSICAL-LEAF-DEFICIENCY.md#6-consequence-and-the-remaining-matching-problem)
at this minimum. An upper bound on unmatched leaves, closure-compatible
routing, a valid interface seed and a finite core remain open.

The [deficiency-exchange continuation](LEAF-DEFICIENCY-EXCHANGES.md#1-a-zero-cost-pole-reversal)
uses a two-edge zero-cost transport to replace one physical leaf by
another. Under its explicit incidence condition this reduces the
unmatched count by two while preserving both GI12 objectives. The
condition is not proved to occur.

## Written-proof review

The coordinating and independent three-flow researchers each read and
passed the full actual PT1–PT7 draft and reopened the precise saved GI12
minimum. Both checked pole separation, cost-zero transports, all pole
multisets, packet incidences, the internal-edge subtraction and integer
two-chain bound. Both reviewers then read and passed the complete saved
proof and all three navigation changes at the reviewed hashes. Scoped
Markdown, local dependency targets, control bytes, EOF and whitespace
checks passed. The final change records only these completed reviews.
No graph enumeration, numerical test or formal verification is claimed.
