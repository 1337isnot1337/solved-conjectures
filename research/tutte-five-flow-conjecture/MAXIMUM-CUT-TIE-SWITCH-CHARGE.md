# Global path and cycle charges from maximum-cut ties

**Reviewed partial research, December 1, 2026.**
The original smallest five-flow counterexample admits a maximum cut
whose matching-interaction graph obeys a global path-endpoint budget.
A further refinement charges every interaction cycle of length
$`r`$ to $`r`$ distinct long path components and ultimately to at
least $`2r(r-2)`$ internal matching edges. This is a necessary
structural condition; it gives neither an absolute core-order bound
nor a nowhere-zero flow. Every switch takes place in the same
original graph and preserves the primary maximum-cut value.

## 1. Source, notation and the two-vertex tie

Use the original smallest bridgeless cubic nonflow graph $`G`$ and
the full physical maximum-cut construction in
[MX1--MX8](MAXIMUM-CUT-CROSS-CORE-AND-MATCHING-INTERACTIONS.md#1-the-original-source-and-the-complete-cut-inequality).
In particular $`G`$ is simple and has girth at least eleven.
For a maximum cut let $`H`$ be the cross graph, $`F`$ its internal
matching, $`M=V(F)`$, and $`Z=V(G)\setminus M`$. Keep every original
incidence. The complete maximum-cut inequality and its consequence are
```math
 |\delta_F(S)|\le|\delta_H(S)|\quad(S\subseteq V(G)),
 \qquad H[M]\text{ is a matching}.                         \tag{MT1}
```
Suppressing $`M`$ in $`H`$ gives the simple cubic graph $`K`$ on
$`Z`$. Its edge $`a`$ represents an original path $`P_a`$ of
length one, two or three. The interaction graph $`J`$ has vertex
set $`E(K)`$ and one edge for each edge of $`F`$, as in the
[literal construction](MAXIMUM-CUT-CROSS-CORE-AND-MATCHING-INTERACTIONS.md#3-the-matching-interaction-graph).
It is simple and has maximum degree two, with
```math
 \deg_J(a)=|E(P_a)|-1,
 \qquad k:=|F|=|E(J)|,
 \qquad t:=|E(H[M])|=|\{a:\deg_J(a)=2\}|.                 \tag{MT2}
```
Call a $`K`$ edge **long** when $`P_a`$ has length three and
**short marked** when it has length two. These are respectively
the degree-two and degree-one vertices of $`J`$. Every cycle of
$`J`$ has even length at least six. An alternating path component
of $`G[M]=F\cup H[M]`$ corresponds to a nontrivial path component
of $`J`$, with the same number of $`F`$ and $`J`$ edges. Its two
end vertices lie on the two short marked $`K`$ edges at the ends
of that $`J`$ path.

For a long edge write its physical path as $`u-x-y-v`$, and let
$`c,d`$ be the respective $`F`$ partners of $`x,y`$. Flipping
the two vertices $`x,y`$ changes two cross edges to internal edges
and two internal edges to cross edges. Hence it is a maximum-cut
tie, with exact new data
```math
 F'=F\setminus\{xc,yd\}\ \cup\ \{ux,yv\},
 \qquad M'=(M\setminus\{c,d\})\cup\{u,v\}.               \tag{MT3}
```
The vertices $`u,v`$ are distinct, since $`K`$ has no loop.
The four vertices $`x,y,c,d`$ are distinct: $`F`$ is a matching
and $`xy`$ is already an $`H`$ edge. None is $`u`$ or $`v`$.
Thus MT3 is a literal operation on the original graph.

## 2. Restrictions holding for every maximum cut

First, each endpoint of a long edge has at most one other incident
subdivided $`K`$ edge. At $`u`$, two such edges would give two
other $`H`$ neighbors $`w,z\in M`$. Neither can be $`c`$ or
$`d`$: together with $`u-x-y`$ and the appropriate $`F`$ edge,
such an equality gives an original cycle of length at most four.
After MT3 the unchanged $`H'`$ path $`w-u-z`$ would therefore
have all three vertices in $`M'`$, contradicting MT1. The same
argument applies at $`v`$. **MT4**

Second, the long edges form a matching in $`K`$. If another long
path at $`u`$ starts $`u-w-z`$ with $`w,z\in M`$, flip
$`x,y`$. Neither $`w`$ nor $`z`$ can equal $`c`$ or $`d`$:
the two distinct physical paths and the indicated $`F`$ edge
would give an original cycle of length at most five. Thus
$`u-w-z`$ remains an $`H'`$ path on three vertices of $`M'`$,
again impossible. Consequently the possible other subdivided
edge from MT4 is short marked. **MT5**

Third, a short marked edge cannot join endpoints of two distinct
long edges. Suppose its physical path is $`u-w-v`$, where $`u`$
is on long edge $`a`$ and $`v`$ is on long edge $`b`$. MT5 makes
their four $`K`$ endpoints distinct. No $`F`$ edge can join the
two internal vertices of $`P_a`$ to those of $`P_b`$: such an
edge, the respective subpaths to $`u,v`$, and $`u-w-v`$ form
an original cycle of length at most $`2+2+2+1=7`$.

Flip simultaneously the two internal vertices on each long path.
The four-vertex set has four outgoing $`H`$ edges and four
outgoing $`F`$ edges. There are no other internal $`H`$ edges
by MT1, or internal $`F`$ edges by the preceding paragraph.
It is therefore another maximum-cut tie. The vertices $`u,v`$
become members of $`M'`$, while $`w`$ remains in $`M'`$.
Indeed an $`F`$ edge from $`w`$ to either selected pair would
give an original cycle of length at most four. The unchanged
$`H'`$ path $`u-w-v`$ now contradicts MT1. We have proved
```math
 \text{each short marked edge is incident with at most one
 endpoint of a long edge}.                                 \tag{MT6}
```
Its two endpoints cannot be those of the same long edge either,
since $`K`$ is simple. All three restrictions hold before any
secondary optimization.

## 3. A global endpoint budget

Among all maximum cuts of this same original $`G`$, minimize
$`t=|E(H[M])|`$. For $`u-x-y-v`$ as above let $`p_u,p_v`$
count the other $`H`$ neighbors in $`M`$ at $`u,v`$.
By MT4--MT5 these counts belong to $`\{0,1\}`$ and count
incident short marked edges. Let $`q_c,q_d\in\{0,1\}`$
indicate whether $`c,d`$ have an $`H[M]`$ neighbor. They
indicate precisely whether the two $`J`$ neighbors of $`a`$
have degree two.

The tie MT3 has the exact change
```math
       t'-t=p_u+p_v-q_c-q_d\ge0.                            \tag{MT7}
```
To verify this without dropping attachments, $`xy`$ remains
in $`H'[M']`$. Demoting $`c,d`$ removes exactly their old
$`H[M]`$ incidences, and promoting $`u,v`$ adds exactly the
$`p_u+p_v`$ counted incidences. The edges $`xc,yd`$ become
cross edges with one endpoint outside $`M'`$, while $`ux,yv`$
become internal. An $`H`$ edge $`cd`$, an edge $`uv`$, or an
edge from $`u,v`$ to $`c,d`$ would give an original cycle of
length at most four. These exclusions prevent any doubled loss,
uncounted gain or overlap in this ledger.

Let $`P_m`$ be the number of path components of $`J`$ having
$`m\ge1`$ edges, let $`P=\sum_{m\ge1}P_m`$, and let
$`\mathcal C`$ be its set of cycle components, of lengths
$`r_C`$. Isolated $`J`$ vertices contribute none of these counts.
Summing MT7 over the long edges gives the exact left-hand count
```math
 \sum_a(q_c+q_d)
   =2\left(\sum_{m\ge1}(m-2)_+P_m+
                    \sum_{C\in\mathcal C}r_C\right).
```
Here $`(x)_+=\max(x,0)`$: each edge between two degree-two
$`J`$ vertices is counted twice. By MT6 each short marked
edge contributes to at most one term on the right of MT7.
There are exactly $`2P`$ such edges. Consequently
```math
 \boxed{\sum_{m\ge1}(m-2)_+P_m+
                     \sum_{C\in\mathcal C}r_C\le P.}       \tag{MT8}
```
Since $`k=\sum mP_m+\sum r_C`$ and $`t=k-P`$, equivalent
forms useful for the whole graph are
```math
 \begin{gathered}
       k\le3P-P_1,
 \qquad t\le2P-P_1,
 \\ \sum_{m\ge4}(m-3)P_m+
                 \sum_{C\in\mathcal C}r_C\le P_1+P_2.
 \end{gathered}                                               \tag{MT9}
```
In particular if $`P_1=P_2=0`$, all nontrivial components of
$`J`$ are three-edge paths. More generally every long-path excess
and every cycle is charged to one- or two-edge path components.

## 4. A distinct long path for every cycle vertex

Refine the choice further, still within maximum cuts minimizing
$`t`$: first minimize the number of cycle components of $`J`$,
then their total length. No original allocation minimum or flow
objective is used or asserted to be preserved.

Take a long edge $`a`$ on an $`r`$-cycle of $`J`$. Its two
$`J`$ neighbors have degree two, so MT7 forces
$`p_u=p_v=1`$. Let $`w,z`$ be the old $`M`$ neighbors on the
other subdivided edges at $`u,v`$. These edges are short marked;
thus $`w,z`$ are endpoints of alternating path components of
$`G[M]`$, with no $`H[M]`$ neighbor. They are distinct: a single
short marked path joining $`u,v`$ together with $`P_a`$ would
give an original five-cycle. Neither belongs to the old cycle.

Now apply MT3 and follow the entire induced graph $`G[M']`$.
The old alternating cycle loses the four vertices $`c,x,y,d`$
from that component, and its remaining vertices form an alternating
path with $`r-2`$ internal-matching edges. The vertices $`x,y`$
are retained in $`M'`$ but transferred to the new chain
```math
                         w-u-x-y-v-z.                        \tag{MT10}
```
Its edges alternate as $`H',F',H',F',H'`$. There are no
additional $`G[M']`$ incidences at its vertices: this follows
from cubic degree, MT1, and the exact $`p=q=1`$ ledger.
The vertices $`c,d`$ leave $`M'`$, so no dangling old incidence
is retained in $`G[M']`$.

If $`w,z`$ were on two different old alternating path components,
MT10 would join them into a path, while the old cycle becomes a
path. All other components stay unchanged and $`t'=t`$; the
cycle count would decrease. Therefore $`w,z`$ are the two
endpoints of one old path component, say $`P(a)`$, with
$`m(a)`$ edges in $`J`$. MT10 closes it into a cycle with
$`m(a)+2`$ matching edges, replacing the old $`r`$-cycle.
Minimality of the total cycle length gives
```math
                         m(a)\ge r-2.                        \tag{MT11}
```
Every vertex $`a`$ of every cycle has such a path. These paths
are distinct for distinct $`a`$, even on different cycles: both
short marked edges at the ends of $`P(a)`$ are incident with
endpoints of $`a`$, and MT6 prevents either from serving another
long edge. Thus an $`r`$-cycle requires $`r`$ distinct path
components of length at least $`r-2`$.

All $`r\ge6`$, so the assigned paths have length at least four.
Their contribution to the last line of MT9 is at least
$`\sum_C r_C(r_C-5)`$. Adding the cycle term in that inequality
and then counting all matching edges yields
```math
 \begin{gathered}
   \boxed{\sum_{C\in\mathcal C}r_C(r_C-4)\le P_1+P_2,}
 \\ k\ge
   \sum_C r_C+
   \sum_C r_C(r_C-2)+(P_1+P_2)
   \ge\boxed{\sum_C r_C(2r_C-5)}
   \ge42|\mathcal C|.
 \end{gathered}                                               \tag{MT12}
```
The three counted groups are disjoint: cycle edges, edges of the
distinct assigned paths, and edges of one- or two-edge paths.
Using one edge per short component only weakens the count.

## 5. Two long edges coupled through a short arm

For each long edge $`a`$, write
```math
       q_a=q_c+q_d,\qquad p_a=p_u+p_v,\qquad
       \delta_a=p_a-q_a\ge0,
```
using MT7. Thus $`q_a`$ is the number of degree-two neighbors
of $`a`$ in $`J`$, and $`p_a`$ counts the short marked
$`K`$ edges incident with the endpoints of $`a`$.

Write $`a\to b`$ when such a short marked edge at an endpoint
$`u`$ of $`P_a`$ has its single $`M`$ vertex $`w`$
$`F`$-paired to an internal vertex $`b_0`$ of a long path
$`P_b`$. This is a physical relation, not an orientation of
$`J`$: its short marked edge is a leaf of $`J`$ adjacent to
$`b`$. A leaf used by $`a`$ need not have a long neighbor;
the other possibility is a one-edge path component of $`J`$.

If $`a\to b`$, then $`a\ne b`$. Otherwise $`u-w-b_0`$
and the subpath of $`P_a`$ from $`b_0`$ to $`u`$ give an
original cycle of length at most four. The paths $`P_a,P_b`$
have disjoint endpoints by MT5 and disjoint interiors by the
physical suppression. Their union with $`u-w-b_0`$ is therefore
a tree $`T`$ of eight edges and diameter at most seven.
The extra endpoint of the short marked edge is outside these two
paths by MT6 and simplicity of $`K`$.

There is no $`F`$ edge between the two selected internal pairs:
its endpoints have $`T`$-distance at most five, so it would
complete a cycle of length at most six. Consequently flipping
both internal pairs simultaneously is a maximum-cut tie. Denote
the four promoted $`Z`$ endpoints by $`U_0`$ and the four
demoted $`F`$ partners by $`R_0`$. All these vertices are
distinct within their respective sets, and neither demoted set
meets the selected internal pairs.

There are three possible interaction corrections to the sum of
the two individual changes. Writing $`e_H(X)`$ for induced
$`H`$ edges and $`e_H(X,Y)`$ for edges between disjoint sets,
the exact induced-edge ledger is
```math
 t'-t=\delta_a+\delta_b+
       e_H(R_0)-e_H(U_0,R_0)+e_H(U_0).                    \tag{MT13}
```
Indeed an old edge between two demoted vertices is counted twice
in the two individual losses but disappears only once. A promoted
vertex's old $`M`$ neighbor cannot supply a new induced edge if
that neighbor is also demoted. An edge between two promoted
vertices supplies the last correction. The changed cross edges
at the selected pairs themselves are never new induced edges:
the old ones become internal, and the new cross ones end at a
demoted vertex. This proves the ledger with all original incidences.

Each term is fixed by the girth and the physical arm structure:

* $`e_H(U_0)=0`$: an extra edge between endpoints in $`T`$
  gives a cycle of length at most eight.
* $`e_H(R_0)=0`$: a purported edge gives an $`F,H,F`$ path
  of length three between selected internal vertices. Within one
  pair it completes a four-cycle. Between the two pairs it
  combines with their $`T`$ path of length at most five to give
  a cycle of length at most eight. The exceptional demoted
  vertex $`w`$ cannot intervene: as a short-arm vertex it has
  no $`H[M]`$ neighbor.
* $`e_H(U_0,R_0)=1`$: $`uw`$ is one such edge. Any other
  such edge would have its demoted endpoint on a short marked
  path. Otherwise that endpoint has an $`H[M]`$ neighbor, and
  its long $`K`$ edge would share a promoted endpoint with
  $`a`$ or $`b`$, contrary to MT5. The corresponding
  length-two $`H,F`$ path cannot return to its own selected
  long path, by a cycle of length at most four. It cannot give
  a second or reverse connection between $`P_a,P_b`$: its
  endpoints have $`T`$-distance at most six, so it would give
  a cycle of length at most eight. A common intermediate vertex
  would instead give a short marked edge incident to both long
  edges, excluded by MT6, or a short edge parallel to one long
  edge in the simple graph $`K`$.

Thus every arrow has the exact consequence
```math
          t'-t=\delta_a+\delta_b-1\ge0,
 \qquad a\to b\ \Longrightarrow\ \delta_a+\delta_b\ge1.
                                                               \tag{MT14}
```
In particular a short arm used by a zero-slack long edge cannot
belong to another zero-slack long edge.

## 6. A stronger global path budget

Put
```math
 I=\sum_{m\ge4}(m-3)P_m+\sum_C r_C,
 \qquad h=\sum_{m\ge3}P_m.
```
There are exactly $`I`$ long vertices with $`q_a=2`$,
$`2h`$ with $`q_a=1`$, and $`P_2`$ with $`q_a=0`$.
The first group has zero slack because $`p_a\le2`$.
Let $`E_+`$ and $`O_+`$ count the positive-slack vertices in
the second and third groups, and put $`\sigma=E_++O_+`$.

The zero-slack long vertices use exactly $`2I+2h-E_+`$
short marked edges. These edges are all distinct by MT6.
By MT14 each is either one of the $`2P_1`$ leaves in one-edge
components, or a leaf adjacent to a positive-slack long vertex.
A positive-slack vertex with $`q_a=1`$ has one $`J`$ leaf
neighbor; one with $`q_a=0`$ has two. Therefore
```math
 2I+2h-E_+\le2P_1+E_++2O_+,
 \qquad I+h\le P_1+\sigma.
```
On the other hand $`\sum_a p_a\le2P`$ and
$`\sum_a q_a=2I+2h`$. Every positive slack is a positive
integer, so
```math
 \sigma\le\sum_a\delta_a
       \le2(P_1+P_2-I).
```
Combining the two inequalities and using
$`k=P_1+2P_2+3h+I`$ gives
```math
 \boxed{3I+h\le3P_1+2P_2,}
 \qquad
 \boxed{3k\le8P-2P_1.}                                    \tag{MT15}
```
Unlike MT9, this excludes a nonempty interaction graph whose
only nontrivial components are three-edge paths. It still permits
unbounded numbers of short components.

## 7. The improved simultaneous cycle charge

Use the cycle-count and cycle-length refinement from MT10--MT12.
Every vertex $`a`$ of an interaction cycle has $`q_a=p_a=2`$,
hence $`\delta_a=0`$. Its two short arms are the leaves of its
assigned path $`P(a)`$. The long vertex adjacent to either leaf
has $`q_b=1`$, because $`|E(P(a))|\ge r-2\ge4`$.
MT14 forces $`\delta_b=1`$. The two such long vertices are
distinct, and the assigned paths are distinct over all cycle
vertices. Consequently
```math
                       \sum_a\delta_a\ge2\sum_C r_C.
```
Keeping this slack in the MT8 sum yields
```math
 \sum_{m\ge4}(m-3)P_m+\sum_C r_C+
                         \frac12\sum_a\delta_a\le P_1+P_2.
```
The assigned paths contribute at least $`\sum_C r_C(r_C-5)`$
to the first term. Counting their edges, the cycle edges, and
at least one edge from each short component proves
```math
 \boxed{\sum_C r_C(r_C-3)\le P_1+P_2,}
 \qquad
 \boxed{k\ge\sum_C2r_C(r_C-2)\ge48|\mathcal C|.}           \tag{MT16}
```
This strengthens the existing global cycle charge, without changing
the original graph, the maximum-cut value or the stated refinement.
Neither MT15 nor MT16 bounds the supply of short components, and
neither establishes simultaneous nonvanishing of the actual flow
transition functionals.

## 8. Scope and the remaining step

MT8--MT16 are simultaneous necessary conditions for one refined
maximum cut of the actual original counterexample. They constrain
all interaction components at once; they do not enumerate small
cut tensors. In particular a cycle cannot occur unless the same
cut has many other internal matching edges and short path components.

The counts still scale with $`k`$. They do not bound $`k`$,
$`|V(K)|`$ or $`|V(G)|`$, force $`J`$ to be a forest, or
show that the independent physical transition constraints in
[MX9--MX12](MAXIMUM-CUT-CROSS-CORE-AND-MATCHING-INTERACTIONS.md#4-an-exact-description-of-every-flow)
can all be made nonzero. The argument uses the original physical
girth and the full maximum-cut inequality; it does not transfer
criticality or an absent boundary to $`K`$ or $`J`$. A useful
next step must control the supply of short components or combine
these ties with the simultaneous actual private-flow constraints.

**Review and verification.** The author read the entire saved proof
and actual MX source. An independent reader checked all 251 lines
of MT1--MT12 at SHA-256
5eb5a533f9bcb0a880aeda53fb4e95138c829183dcc795a80090658f1c167696,
reopening the complete MX1--MX8 source and physical construction.
All three tie exclusions, the possible five-cycle coincidence,
the exact change in the secondary objective, the distinct-path
injection and the final charge inequalities passed. The author
checked the subsequent status, relative-link, receipt and navigation
conversion; the mathematical body is unchanged. Scoped Markdown,
repair idempotence, exact dependency headings, whitespace, EOF and
Pandoc mathematical conversion checks pass. No computational proof,
formal verification or core-order conclusion is claimed.

An independent reader checked the complete two-switch extension at
SHA-256 e677fb6dac5f6f0d6a6d6512a63916813e0f50f5e0ef43e683eb5c2d05d8a4b3
before its inclusion as Sections 5–7. This review covered the three
interaction terms, all coincidences permitted by the local tree, the
zero-slack incidence count and the charge from the assigned paths.
