# Internal rematching gives a conditional flow return

Assume **both correction poles are reversed** at the full four-objective
minimum. A physical perfect matching on a specified internal graph can
make every flexible path even while preserving all four objectives.
Those even paths give a nowhere-zero five-flow of the **original** graph,
so the corresponding Hall hypotheses cannot all hold in the assumed
counterexample.

The result does not force the matching or bound graph order. It retains
all frozen leaf incidences and gives their exact obstruction. In the
case where every internal vertex's saturated partner is internal, the
physical leaf deficiency is exactly four, independently of the Hall test.
The subsequent [saturated-cycle exclusion](SATURATED-CYCLE-CLEAN-CASE-EXCLUSION.md)
now rules out that entire clean case in the assumed joint minimum.

Use the [full variable-pole minimum](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum),
[PT pole profiles](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md#2-the-two-pole-components-are-explicit),
[third and fourth objectives](POLE-REVERSAL-SURPLUS-EXCLUSION.md#1-refine-the-minimum-while-retaining-both-original-objectives),
and the [physical internal rematching](INTERNAL-MATCHING-FOREST-OBSTRUCTION.md#2-every-perfect-matching-preserves-all-four-objectives).
The original simple cubic minimum $`G`$ is cyclically six-edge-connected,
with its [saved source scope](README.md#target-and-sources).
Write $`S=A`$, $`U=V(G)\setminus A`$ and $`F`$ for its flexible graph.

## 1. Even flexible paths give an original-graph return

Ordinary totals are two at $`S`$ and seven at $`U`$. The reversed
positive pole has profile $`(3,3,2)`$ and the reversed negative pole
has profile $`(1,0,0)`$. Thus every saturated physical edge joins
$`U`$ to $`S`$: its endpoint allocations are three and zero.

Ordinary internal flexible vertices have allocations $`(1,1)`$ at
$`S`$ and $`(2,2)`$ at $`U`$. Edges between two such vertices
are bichromatic. An ordinary two-vertex flexible component is also
bichromatic. In a longer ordinary flexible path, precisely its two end
edges are monochromatic, by the leaf profiles. The two separate pole
edges are monochromatic as well.

Suppose every component of $`F`$ has even vertex order. Both poles
are reversed, so there are no isolated pole components. The union
$`M_F`$ of the unique perfect matchings of these physical paths is a
perfect matching of $`G`$. On a path with $`k`$ even vertices it
uses edges $`1,3,\ldots,k-1`$, including both end edges. It also
contains every whole two-vertex component and both pole edges. Hence
$`M_F`$ contains every monochromatic edge of $`G`$.

The actual graph $`G-M_F`$ is bipartite and two-regular. Alternating
its even cycles gives two further perfect matchings $`M_1,M_2`$.
Orient the cycles of $`M_F\cup M_1`$ and $`M_F\cup M_2`$ to
obtain integer unit circulations $`f_1,f_2`$. Their sum $`f_1+2f_2`$
has values $`\pm1`$ on $`M_1`$, $`\pm2`$ on $`M_2`$, and
$`\pm1\pm2`$ on $`M_F`$. Every value is nonzero modulo five.
Therefore, with $`t_{\mathrm{odd}}`$ counting odd ordinary flexible paths,

```math
 t_{\mathrm{odd}}=0
 \quad\Longrightarrow\quad
 G\text{ has a nowhere-zero }\mathbb F_5\text{-flow}.
 \tag{SE8}
```

This is a literal flow of $`G`$, without a typed-core or graph-tensor
return assumption. In the counterexample $`t_{\mathrm{odd}}\ge2`$,
since the total number of odd flexible components is even.

## 2. The fixed physical matching domain

Let $`Y`$ consist of the ordinary flexible-internal vertices. Let
$`M_0`$ be the saturated physical edges with both ends in $`Y`$,
let $`X`$ be their endpoints, and put $`H=G[X]`$. The saved IM
construction makes $`M_0`$ a perfect matching of the bipartite
$`H`$; every other edge of $`H`$ is flexible. All exterior
incidences at $`X`$, every leaf and both pole components are frozen.

For Sections 3–4 assume $`X=Y`$. Every edge from $`Y`$ to its
complement is then a flexible edge to an ordinary pole-free leaf. A
pole cannot be that neighbor because its flexible component is already
a separate fixed edge.

Leave every whole ordinary two-vertex flexible component unchanged.
Let $`Z_*`$ be the leaves of all other ordinary flexible components,
and let $`E_*`$ be their actual flexible leaf edges. Require that
the internal endpoints of $`E_*`$ be distinct; denote their set
by $`D\subseteq Y`$. Thus $`E_*`$ is a matching between $`Z_*`$
and $`D`$. The excluded collision is exactly a three-vertex flexible
path with its two leaves attached to the same internal vertex.

The additional matching hypothesis is

```math
 H-D\text{ has a physical perfect matching }R_0.
 \tag{SE1}
```

No attachment multiplicity or owner identification is omitted.

## 3. The rematching makes every flexible path even

Let $`Q`$ be the physical graph on $`Y\cup Z_*`$ with edges
$`E(H)\cup E_*`$. Its internal vertices have degree three and its
leaves degree one. It is bipartite after reversing the old colour label
of every leaf and retaining the old colours on $`Y`$: each flexible
leaf edge was old-monochromatic. These temporary graph-colouring labels
do not change the bisection or allocation.

The matching $`R=R_0\cup E_*`$ is a perfect matching of $`Q`$.
The graph $`Q-R`$ has degree two at every internal vertex and degree
zero at the leaves. Its edges all lie in $`H`$, and its cycles are
even. Alternate each cycle into two disjoint perfect matchings of
$`H`$, called $`M,L`$. This also covers the case $`H-D`$ is empty.

Apply IM1 with $`M`$ as the new saturated matching. Every exterior
incidence remains fixed. On the components under consideration,

```math
 F_{\mathrm{new}}=R\cup L.\tag{SE2}
```

Restore the unchanged two-vertex components and the two pole edges.
IM1–IM2 preserve $`A,p,q`$, all corrected totals, the whole negative
family and $`|F|`$. Every physical vertex retains its flexible degree.
No modified edge has a leaf endpoint, so the physical leaf graph and
its deficiency $`u`$ remain unchanged, as does any chosen maximum
physical leaf matching $`N`$. Both reversed pole components are fixed.
All four objectives have therefore been preserved before invoking any
cycle exclusion.

By [IM3](INTERNAL-MATCHING-FOREST-OBSTRUCTION.md#3-the-full-flexible-remainder-must-always-be-acyclic),
the complete new flexible graph is a forest. Otherwise a circulation
on a flexible cycle would strictly reduce $`|F|`$ with the bisection
fixed. Each internal vertex of $`R\cup L`$ has one edge of each
matching, while each leaf has only its $`R`$ edge. Every path thus
alternates and begins and ends with $`R`$. It has an odd number of
edges and an even number of vertices. The untouched two-vertex
components are even too. Consequently

```math
 t_{\mathrm{odd}}^{\mathrm{new}}=0,
 \qquad o^{\mathrm{new}}=0.\tag{SE3}
```

Here $`o`$ counts odd nonpole components of $`F\cup N`$; with the
same $`N`$, the new components concatenate even flexible paths. The
physical graph $`F\cup N`$ need not remain unchanged.

SE8 now contradicts the original counterexample. Thus $`X=Y`$,
distinct internal leaf-neighbors and SE1 cannot all hold. The result
supplies a conditional flow return, not a proof of the Hall hypothesis.

## 4. An exact physical Hall obstruction

Continue with $`X=Y`$ and distinct internal leaf-neighbors. Since
SE1 is impossible in the counterexample, $`H-D`$ has no perfect
matching. The [physical leaf-balance identity](PHYSICAL-LEAF-DEFICIENCY.md#1-the-exact-minimum-and-the-signed-path-counts)
gives equal numbers of selected and unselected leaves when both poles
are reversed. Removing the ordinary two-vertex components removes one
of each. Their remaining leaf edges are monochromatic, so $`D`$ has
equally many vertices of both old colours. Since $`H`$ has $`M_0`$,
$`H-D`$ is balanced bipartite.

Hall gives a nonempty $`T\subseteq (Y\cap S)\setminus D`$ with

```math
 W=N_{H-D}(T),\qquad h=|T|-|W|\ge1.\tag{SE4}
```

Choose $`T`$ inclusion-minimal if desired. Then $`h=1`$: deleting
any vertex must leave at least $`|T|-1`$ neighbors, all inside $`W`$.
The singleton case has the same value. Minimality also makes the
induced graph on $`T\cup W`$ connected and gives every $`W`$
vertex at least two neighbors in $`T`$.

Every vertex of $`H-D`$ has all three physical incidences inside
$`Y`$. Put

```math
 a=e_H(T,D\cap U),\qquad
 b=e_H(W,(Y\cap S)\setminus T).
```

There are no other neighbors of $`T`$ in $`H-D`$. Degree counting,
with every incidence toward $`D`$ retained, gives

```math
 \begin{aligned}
 e(T,W)&=3|T|-a=3|W|-b,
 \\a-b&=3h,
 \\|\delta_G(T\cup W)|&=a+b=3h+2b.
 \end{aligned}\tag{SE5}
```

Every $`D`$ vertex has two $`H`$ incidences, so $`a\ge3h`$
requires at least $`\lceil3h/2\rceil`$ distinct neighbors in
$`D\cap U`$. This is a lower bound on frozen leaf attachments.

For minimal $`T`$ the cut has odd size $`3+2b`$. If it has size
at most five, its complement contains all four distinct pole-component
vertices and cannot be a cubic forest: such a forest has cut size at
least six. Cyclic six-edge-connectivity therefore makes $`T\cup W`$
acyclic. Its order is $`2|T|-1`$. The cubic forest identity leaves
exactly

```math
 \begin{array}{c|c}
 \text{cut size}&G[T\cup W]\\\hline
 3&\text{one vertex}
 \\ 5&\text{a three-vertex path, with its ends in }T.
 \end{array}\tag{SE6}
```

Every other inclusion-minimal obstruction has physical cut at least
seven. No upper boundary or order bound follows. For larger cuts,
both shores are not automatically cyclic. Neither the small tree
cases nor the larger Hall cases have been excluded.

## 5. The general frozen-exterior parity condition

Drop $`X=Y`$. Let $`V_0`$ be all vertices outside **both** fixed
pole components, including neither ordinary pole partner. Let $`Q`$
have vertex set $`V_0`$ and exactly the physical edges of
$`F\cup M_0`$ there. Its degrees are three at $`X`$, two at
$`Y\setminus X`$, and one at ordinary leaves. Flipping the temporary
colour of every leaf makes it bipartite; an ordinary two-vertex
flexible edge has both ends flipped and stays bichromatic.

An IM rematching with all ordinary flexible paths even exists exactly
when $`E(Q)`$ partitions into three matchings satisfying

```math
 \begin{array}{c|l}
 M&\text{covers exactly }X\text{ and is a perfect matching of }H,
 \\ R&\text{covers every vertex of }V_0,
 \\ L&\text{covers exactly }Y.
 \end{array}\tag{SE7}
```

For necessity, take $`M`$ as the new saturated matching. On every
even flexible path its unique perfect matching belongs to $`R`$,
and its other alternating edges belong to $`L`$. Conversely IM with
$`M`$ has flexible remainder $`R\cup L`$; IM3 makes it a forest,
and every path begins and ends with $`R`$. SE8 again gives the
original flow contradiction. Thus SE7 is impossible in the source.

A perfect matching $`R`$ of $`Q`$ alone is insufficient. In
$`Q-R`$, vertices of $`X`$ have degree two and those of
$`Y\setminus X`$ degree one. Every path component must have odd
edge length so its two endpoint edges can both lie in $`L`$;
cycles are even automatically. This is exactly the additional parity
condition for assigning $`M`$ only inside $`H`$. All frozen
paths and exterior incidences remain. No arbitrary reconnection or
three-edge-colouring extension is assumed.

## 6. Deficiency counts actual saturated incidences

Let $`Z`$ be all ordinary pole-free flexible leaves, including the
ordinary two-vertex components, and let $`P_0`$ be the four vertices
in the two pole components. Every $`z\in Z`$ has two saturated
incidences. The physical leaf graph $`E`$ consists of the saturated
edges with both ends in $`Z`$. Every other saturated neighbor lies
in $`Y`$ or $`P_0`$. Counting actual incidences gives

```math
 \sum_{z\in Z}(2-\deg_E(z))
 =e_{\mathrm{sat}}(Z,Y)+e_{\mathrm{sat}}(Z,P_0).
 \tag{SE9}
```

A path component of this bipartite graph of maximum degree two
contributes two to the sum, including an isolated vertex; a cycle
contributes zero. Its matching deficiency $`u`$ counts only the odd
paths. Each $`Y`$ vertex has one saturated incidence, and it belongs
to $`X`$ exactly when its partner is internal. Therefore

```math
 2u\le e_{\mathrm{sat}}(Z,Y)+e_{\mathrm{sat}}(Z,P_0)
      \le|Y\setminus X|+8.\tag{SE10}
```

Eight is the total saturated degree of the four pole-component
vertices. Edges inside $`P_0`$ or from it to $`Y`$ only decrease
the counted contribution. There is no upper bound on $`|Y\setminus X|`$.

## 7. The clean case has exactly four unmatched leaves

If $`X=Y`$, no saturated edge joins $`Y`$ to $`Z\cup P_0`$.
The saturated graph consists of its internal matching edges and a
2-regular graph on $`Z\cup P_0`$. The latter components are literal
physical cycles. By the [full saturated-cycle bridge theorem](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#5-saturated-cycles-force-interface-edges-to-be-bridges),
every edge of a negative-shore cut is a bridge in the entire saturated
graph. None of these cycle edges can cross any negative shore; membership
in every negative shore is constant around each cycle.

Both vertices of the unselected positive-pole component belong to every
negative shore. Both vertices of the selected negative-pole component
belong to none. The flexible pole edges propagate these memberships.
The negative family is nonempty, so no saturated cycle contains vertices
from both pole components.

A cycle containing $`r\in\{1,2\}`$ positive-component vertices has
all of them in its $`U`$ part and no negative-component vertex.
Deleting them produces exactly $`r`$ nonempty paths with both endpoints
in $`S`$, hence odd order. They cannot be empty because two unselected
vertices are not adjacent on a bipartite cycle. Summing over those cycles
gives exactly two odd selected-surplus paths of $`E`$. Deleting the
two selected negative-component vertices similarly gives exactly two
odd unselected-surplus paths. Every other component is an unchanged
even saturated cycle. Thus

```math
 X=Y\quad\Longrightarrow\quad u=4.\tag{SE11}
```

This exact count holds independently of the Hall test. The later
[saturated-cycle exclusion](SATURATED-CYCLE-CLEAN-CASE-EXCLUSION.md#4-the-contradiction-and-remaining-incidence-debt)
contradicts $`X=Y`$ directly at the joint minimum, so the clean case is
now excluded in the source. The conditional count and Hall calculations
remain valid, with no original-order bound.

## Written-proof review

The coordinating and independent three-flow reviewers read the complete
actual SE1–SE7 proof against the saved IM/PT/PW inputs. They passed the
physical matching construction, all four preserved objectives, Hall cut
ledger and general frozen-exterior parity condition. The direct original-
graph return and the saturated-incidence count were then written and
independently reviewed as SE8–SE11. The coordinating reviewer then read and passed the complete saved proof
and both navigation diffs. No numerical test, formal verification, general Hall
feasibility or resolution of the five-flow conjecture is claimed.
