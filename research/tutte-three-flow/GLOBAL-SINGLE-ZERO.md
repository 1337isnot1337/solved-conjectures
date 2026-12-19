# Global single-zero witnesses in the three-corner core

This continues the [minimum three-corner core](THREE-CORNER-CORE.md)
and its [five-cut reduction](THREE-CORNER-FIVE-CUTS.md). Every ordinary
edge with both endpoints away from the marked endpoints admits a forbidden-corner flow whose
only zero is that edge. If no such edge exists, the core has at most
eight vertices. The resulting affine hyperplane cover has private
points outside a bounded exceptional set. This bounds the size of a
zero defect, not the order of the core.

## 1. The minimum and support restoration

Let $`T`$ be the minimum one-cubic core, with cubic vertex $`r`$,
quintic vertices elsewhere, and distinct oriented ordinary marks
$`g,h`$. Its full nowhere-zero $`\mathbf F_3`$ support, normalized by
$`b_r=1`$, is

```math
\{(++),(+-),(-+)\}.
```

The saved minimum is among all loopless three-edge-connected graphs
with these degrees, only the $`r`$-star three-cut, no four-cut, this
exact support and measure at most $`\mu(P)-6`$. In particular,

```math
\mu(T)\le\mu(P)-6\le\mu(H)-40.
```

The four marked endpoints are distinct. Every cut through size five
is a vertex star, and every ordinary double edge meets a marked
endpoint. Write $`W`$ for $`r`$ together with those four endpoints.

The following algebraic support argument needs no flow-lifting
hypothesis. Suppose a smaller graph $`S`$ has the same clean degree
and cut conditions, with distinct ordinary marks, and its normalized
support is a nonempty subset of the three displayed corners. Every
proper subset satisfies one of

```math
g=b_r,\qquad h=b_r,\qquad g=-h.
```

The saved one-cubic phase/edge or one-old-cubic edge-pair conversion
then gives an admissible marked nonflow graph of measure at most
$`\mu(S)+5\lt\mu(H)`$. If all three corners occur, $`S`$ instead
contradicts the minimum of $`T`$. Therefore a smaller clean flowable
graph within this budget must have the fourth corner. This does not
initially assert that all its flows lift nowhere-zero to $`T`$.

## 2. Every eligible edge has a private one-zero witness

Let $`e=uv`$ be any edge with both endpoints outside $`W`$. It is an
ordinary edge and is simple, since a double away from all marked
endpoints has already been excluded.

Contract $`e`$ to a degree-eight vertex $`s`$. Local edge-connectivity
between ordinary survivors remains at least five, and between all
survivor pairs remains at least three. These bounds hold in $`T`$
because only the cubic-star cut has size below five. No bridge is
incident with $`s`$.

Completely split $`s`$ by [Mader's theorem](MARKED-CORE.md#there-are-exactly-three-cubic-marks), preserving these local
connectivities. The four ordinary marked endpoints survive and the
edges $`g,h`$ are untouched. A loop at a surviving quintic would leave
its cut degree at most three, contradicting its preserved local
connectivity of at least five to another marked endpoint. A loop at
$`r`$ would leave cut degree one, contradicting local connectivity
of at least three. Thus the result $`S`$ is loopless, with $`r`$
cubic and every other vertex quintic.

Any cut separating ordinary vertices has size at least five. A
nonempty shore without ordinary vertices is $`\{r\}`$. Consequently
$`S`$ has only the cubic-star three-cut and no four-cut, and its two
marks still have four distinct ordinary endpoints. Removing $`u,v`$
removes nine incident edges, while the complete splitting inserts
four new edges. Hence

```math
\mu(S)=\mu(T)-7.
```

Marking $`r`$ and any other vertex makes $`S`$ admissible for
$`H`$-minimality, so it is flowable. If it had no normalized $`--`$
flow, the support argument of Section 1 would give a contradiction.
It therefore has a nowhere-zero flow with $`b_r=1`$ and $`g=h=-1`$.

Lift this flow through the splitting to $`T/e`$, keeping every edge
other than $`e`$ nonzero. Separating $`u,v`$ produces opposite
divergences, so a unique value on $`e`$ restores conservation. It must
be zero: otherwise $`T`$ itself would have the forbidden corner.

Thus, for **every** edge $`e`$ with endpoints outside $`W`$, there is
an $`\mathbf F_3`$-flow $`f_e`$ on $`T`$ satisfying

```math
b_r=1,\qquad f_e(g)=f_e(h)=-1,\qquad
f_e(e)=0,\qquad f_e(a)\ne0\quad(a\ne e).
```

When an eligible edge exists, the minimum zero count in the
forbidden-corner affine space is exactly one.

## 3. The only alternative has at most eight vertices

If no edge has both endpoints outside $`W`$, the vertices outside
$`W`$ form an independent set of quintics. Every incident edge enters
$`W`$, whose total degree is $`3+4\cdot5=23`$. The two internal
edges $`g,h`$ already consume four of these incidences. Therefore

```math
5|V(T)\setminus W|\le23-4=19,
\qquad |V(T)|\le8.
```

Parallel edges do not affect this count. The all-odd degree sequence
makes the order even, so every minimum core of order at least ten
has the single-zero witnesses above. Neither alternative is excluded
by this argument.

## 4. An affine cographic cover with bounded exceptions

Put $`n=|V(T)|`$ and $`m=(5n-2)/2`$. Orient the $`r`$-star outward,
and let $`\mathcal A`$ be the affine space of all $`\mathbf F_3`$-flows
with the five prescribed coordinates

```math
f(a)=1\quad(a\in\delta(r)),\qquad f(g)=f(h)=-1.
```

The three star coordinates have their conservation dependency. To
check that there are no further dependencies, first observe that
$`T-r`$ is four-edge-connected. In any nontrivial partition of its
vertices, choose the shore incident with at most one of the three
edges from $`r`$. This is a proper ordinary shore of $`T`$, with cut
size at least five. Deleting $`r`$ removes at most one cut edge.
Thus

```math
\Gamma=T-r-\{g,h\}
```

is connected and bridgeless. The five fixed values induce a balanced
boundary on $`\Gamma`$, which its unrestricted flow space can realize
because it is connected. Consequently $`\mathcal A`$ is nonempty,
its direction is the cycle space of $`\Gamma`$, and

```math
d=\dim\mathcal A=(m-5)-(n-1)+1=\frac{3n}{2}-4.
```

For each edge $`a`$ of $`\Gamma`$, the equation $`f(a)=0`$ defines a
genuine affine hyperplane in $`\mathcal A`$: its linear part is
nonzero because $`\Gamma`$ has no bridge. These hyperplanes cover
$`\mathcal A`$, since an uncovered point would be a nowhere-zero
forbidden-corner flow. Their normals span the full dual of the
direction space, since its coordinate map is injective. Their exact
number is

```math
N=m-5=\frac{5n-12}{2}=\frac{5d+2}{3}.
```

Every edge outside the marked endpoint set has the private point
$`f_e`$ supplied by Section 2. Only edges incident with one of the
four marked endpoints can lack such a witness. Their degree sum is
twenty, and $`g,h`$ use four incidences without belonging to
$`\Gamma`$. Hence there are at most sixteen exceptional hyperplanes.
Every inclusion-minimal subcover retains all nonexceptional
hyperplanes; it deletes at most sixteen hyperplanes and loses at
most sixteen from the rank of their normal span.

The normals represent the cographic matroid of $`\Gamma`$. Its
prescribed boundary is supported at no more than seven vertices:
the three neighbours of $`r`$ and the four marked endpoints. The
boundary is nonzero. Four distinct marked endpoints cannot all be
neighbours of the cubic $`r`$, so at one endpoint its nonzero marked
contribution has no star contribution to cancel it.

Private-point irredundancy alone does not give a finite-order bound.
For comparison, Nagy, Pach and Tomon's
[Proposition 1.3](https://cs.bme.hu/~ppp/publications/Hyperplane_covers.pdf)
constructs irredundant spanning hyperplane covers with

```math
f_3(d)\le3\lceil d/2\rceil+1
=\frac32d+O(1).
```

This is below the present asymptotic ratio $`5/3`$. No general lower
bound of $`2d`$ is being used. A further argument must exploit the
cographic and cut structure and the bounded exceptional set, rather
than irredundancy alone.

## 5. Every ordinary pair has a boundary-transfer witness

Retain the prescribed boundary $`\beta`$ on $`\Gamma`$. For any
distinct $`u,v\notin W`$, there is a nowhere-zero flow on
$`\Gamma`$ with boundary

```math
\beta+\delta(\mathbf 1_u-\mathbf 1_v)
\qquad\text{for some }\delta\in\mathbf F_3^\times.
```

When $`u,v`$ are adjacent in $`T`$, both signs are available.
The nonadjacent case asserts only existence of some nonzero sign.
In either case the witness can be chosen with outdegrees
$`(2,3)`$ or $`(3,2)`$ at the two original quintics in its
unit-value orientation.

For nonadjacent $`u,v`$, identify them to a degree-ten vertex
$`s`$. No loop is created, although common neighbours can produce
parallel legs. Cuts pull back to $`T`$, so local connectivity is
at least five between ordinary survivors and at least three between
all survivors. The graph is bridgeless. Use these local requirements,
with maximum five and requirement zero at $`s`$.

An admissible pair of two old $`u`$-legs exists. Otherwise the
distinct neighbour set $`N_T(u)`$ is pairwise nonadmissible;
parallel copies do not change a pair's cut effect. This set has at
least two vertices by connectivity and the degrees. The common
dangerous-set lemma of
[Lau–Yung, Proposition 2.2 and Lemma 3.1, pp. 1188–1190](https://cs.uwaterloo.ca/~lapchi/papers/splitting-off.pdf)
gives a proper $`D\subseteq V(J)\setminus\{s\}`$ containing
all these neighbours with $`|\delta_J(D)|\le6`$, where
$`J=T/(u=v)`$. Their local-requirement and multigraph hypotheses
apply: $`\deg(s)=10`$ and no bridge is incident with $`s`$.
All five old $`u`$-legs enter $`D`$, so

```math
|\delta_T(D\cup\{u\})|=|\delta_J(D)|+5-2\cdot5\le1,
```

contradicting connectivity, since $`v`$ remains outside.
Split this $`u`$-pair first and complete Mader splitting. The
preserved survivor connectivities prevent an incident bridge during
completion; the even root cannot be a degree-one shore by itself.
If $`n_{uu},n_{vv},n_{uv}`$ count the completed pair types, then

```math
2n_{uu}+n_{uv}=5=2n_{vv}+n_{uv},
\qquad n_{vv}=n_{uu}\ge1.
```

Thus both old groups contain a pair. The four marked endpoints survive,
and $`g,h`$ are untouched. The loop exclusions from Section 2
apply verbatim: an ordinary loop would lower a quintic cut below
five, and a cubic loop would lower its cut below three.

The result $`S`$ consequently has the clean degree and cut
conditions of Section 1, with four distinct ordinary marked endpoints.
Parallel edges consistent with those conditions are allowed in the
minimum class. Identification and splitting remove two vertices and
five edges:

```math
|V(S)|=|V(T)|-2,\qquad |E(S)|=|E(T)|-5,
\qquad \mu(S)=\mu(T)-7.
```

Marking $`r`$ and another vertex makes $`S`$ flowable by
$`H`$-minimality. The algebraic support argument of Section 1
then supplies a normalized $`--`$ flow, with conversion budget
$`\mu(S)+5=\mu(T)-2\lt\mu(H)`$. This does not assume a
nowhere-zero lift before applying support restoration.

Lift through the splitting and separate $`u,v`$. Every old edge
is nonzero and the marked values remain fixed. Each splitting pair
lifts to opposite root incidences, so the two outdegrees sum to five,
and each lies between one and four because each group contains a pair.
The cases $`(1,4)`$ and $`(4,1)`$ would give a forbidden-corner
flow on $`T`$. Hence only $`(2,3)`$ and $`(3,2)`$ remain,
with opposite nonzero divergences.
Deleting the prescribed star and marks gives the displayed transfer.
Global negation would also change those prescribed coordinates, so it
does not prove both transfer signs.

For adjacent $`u,v`$, assign either nonzero value to the sole zero
of their private witness. Before this restoration the two degree-four
endpoints each have two edges in and two out in the unit-value
orientation. Afterward their outdegrees are $`(3,2)`$ or $`(2,3)`$.

## 6. Full partition criticality preserves a bounded boundary

### The partition restriction

Write $`M`$ for the four marked endpoints and put

```math
\Gamma=T-r-\{g,h\},\qquad B=M\cup N_T(r),\qquad b=|B|\le7.
```

Prescribing the forbidden corner and the normalized cubic star gives
the boundary $`\beta`$ on $`\Gamma`$. The bordered graph
$`(\Gamma,\beta)`$ is infeasible, connected and bridgeless. Its
vertices outside $`B`$ are quintic, and

```math
\sum_{v\in B}\deg_\Gamma(v)=5b-7\le28.
```

Section 5 gives the following crucial quantifier:
for **every** pair of distinct vertices $`u,v\in V(\Gamma)\setminus M`$,
including neighbours of $`r`$, there is a nowhere-zero flow with boundary

```math
\beta+\delta(\mathbf1_u-\mathbf1_v)
\quad\text{for some }\delta\in\mathbf F_3^\times.
```

Consequently, in any vertex partition $`\pi`$ for which the summed
boundary $`\beta/\pi`$ is infeasible, every part contains at most one
vertex outside $`M`$. Indeed, if one part contained distinct such
$`u,v`$, push their transfer flow through the identification and
discard loops. All retained edges remain nonzero, and the two transfer
charges cancel in that part. This would be a feasible
$`\beta/\pi`$-flow. No choice of the transfer sign is needed.

In particular, every nonsingleton part meets $`M`$, and

```math
|V(\Gamma/\pi)|\ge |V(\Gamma)\setminus M|
=|V(\Gamma)|-4.
```

### A fully critical quotient after at most four identifications

Starting from $`(\Gamma,\beta)`$, identify any pair of vertices
whose identification leaves the summed boundary infeasible, discarding
loops after each operation. Stop when no such pair exists. The partition
restriction applies to the composite partition at every stage, so there
are at most four identifications. Denote the final bordered graph by
$`(Q_*,\beta_*)`$ and the final partition by $`\pi_*`$.

This is full partition criticality: $`Q_*`$ is infeasible, but
every nontrivial vertex partition is feasible. To see the latter,
choose a pair merged by that partition. Its identification is feasible
by the stopping rule, and a feasible flow pushes through all further
identifications. This argument permits disconnected parts; it is not
only criticality under contraction of existing edges.

Every quotient cut is the corresponding original cut of $`\Gamma`$.
Thus connectedness and bridgelessness persist. Also,

```math
|V(T)|\le |V(Q_*)|+5.
```

The graph $`Q_*`$ is simple. If two vertices had at least two parallel
edges, identify them and lift a feasible quotient flow to all edges
outside that parallel bundle. Any required element of $`\mathbf F_3`$
is a sum of two nonzero elements; with more than two parallel edges,
assign arbitrary nonzero values to the others first. The bundle can
therefore be filled with nonzero values, making $`Q_*`$ feasible.
Loops have already been discarded.

Each edge $`e`$ now has a private one-zero witness. Lift a feasible
$`Q_*/e`$ flow to every edge except $`e`$. The unique value on
$`e`$ restoring $`\beta_*`$ must be zero, since a nonzero value
would give a feasible flow on $`Q_*`$.

For completeness, the original private edges also survive the whole
process as distinct nonloop edges. Their private witnesses push
forward. If one became a loop, freely giving it a nonzero value would
repair the only zero. If one became parallel to any other edge, the
two-nonzero-value repair would do the same. Thus only the original
at most sixteen exceptional edges can be lost as loops or participate
in surviving parallel bundles at intermediate stages.

### Boundary size, capacity and retained cuts

Let $`B_*`$ be the images of all original vertices of $`B`$, even
when the summed boundary vanishes at an image. Then $`|B_*|\le7`$.
Every vertex outside $`B_*`$ is an unchanged singleton of the final
partition and is quintic with boundary zero.

Let $`A`$ be the original vertices outside $`B`$ absorbed into
parts meeting $`B`$. Each such part is nonsingleton and meets $`M`$;
by the partition restriction it contains at most one vertex outside $`M`$.
In particular,
$`|A|\le4`$. Before discarding internal edges, the total degree
of all parts meeting $`B`$ is at most the original degree sum on
$`B\cup A`$. Hence

```math
\sum_{v\in B_*}\deg_{Q_*}(v)
\le \sum_{v\in B}\deg_\Gamma(v)+5|A|
\le28+20=48.
```

This argument also covers identifications of nonadjacent vertices:
it does not subtract an edge that may be absent.

If a nonempty shore of $`Q_*`$ avoids $`B_*`$, its vertices and
incidences are unchanged from $`T`$. Its cut therefore equals the
original cut in $`T`$. The saved low-cut conclusion implies that
such a shore with cut at most five is a single quintic vertex with its
five-star. As before, small cuts with boundary vertices on both sides
need not have their cut edges incident with the boundary.

The boundary $`\beta_*`$ is supported on $`B_*`$ and may vanish
at some designated vertices. Section 7 proves that at least three
entries remain nonzero. No zero-boundary assumption is made when
invoking criticality.

### Transfers and balanced defects coexist with full criticality

Full partition criticality gives a transfer between **any** two
distinct vertices $`x,y`$ of $`Q_*`$: lift a feasible flow from
$`Q_*/\{x,y\}`$, assigning any deleted edge a nonzero value.
The lifted divergence differs from $`\beta_*`$ only at $`x,y`$,
by opposite amounts. These amounts cannot be zero, or $`Q_*`$
would be feasible. Thus some nonzero transfer sign exists. For an
adjacent pair, its private one-zero witness gives both signs by
assigning either nonzero value to the missing edge.

For vertices outside $`B_*`$, the stronger balanced-transfer
property survives from the original $`\Gamma`$. These vertices
are singleton parts and none of their incidences is discarded, so
pushing the Section 5 witness down preserves their outdegrees
$`(2,3)`$ or $`(3,2)`$. For nonadjacent ordinary pairs, only
existence of some sign is asserted; for adjacent ordinary pairs,
both signs remain available. No balanced-outdegree assertion is made
at a merged boundary vertex.

The directed-cut consequences likewise remain on this same fully
critical graph. In a balanced witness with
$`d^+(u)=2,d^+(v)=3`$, reversing a directed $`u`$-to-$`v`$
path, or two edge-disjoint directed $`v`$-to-$`u`$ paths, would
repair the boundary. Their absence gives a zero-outgoing separating
shore in one direction and a shore with at most one outgoing edge in
the other. Incoming edges and compatibility across different witnesses
remain uncontrolled.

The retained global target is now a simple bridgeless fully
partition-critical bordered graph with at most seven designated
boundary vertices of total degree at most 48, ordinary quintics,
the saved boundary-free low-cut restriction, private witnesses at
every edge, and balanced transfers between every ordinary pair.
A finite order bound or feasibility theorem for this class remains open.

### Applicability of existing critical-density bounds

The definition of full criticality matches the arbitrary-partition
convention in [Flow-critical graphs, arXiv:2502.01451v3](https://arxiv.org/html/2502.01451v3).
Its Theorem 1.6 concerns zero boundary and at most one vertex of degree
at least seven, neither of which is guaranteed here. Its tame-canvas
theorems require degree at least seven at an odd-degree zero-boundary vertex.
Observation 7.1 does convert bordered critical graphs to tame canvases,
but adds a tip edge at every quintic; the resulting tip degree is not
bounded by 48. No order bound is imported from those results.

[Dvořák–Mohar, arXiv:2205.07498v3, Theorem 1.7](https://arxiv.org/html/2205.07498v3)
does apply to arbitrary prescribed boundaries under the weaker
connected-contraction criticality. It bounds edges by
$`(5|V|+5\gamma-8)/2`$, where $`\gamma`$ is Euler genus.
Here, writing $`b_*=|B_*|`$ and
$`D_*=\sum_{v\in B_*}\deg(v)`$, the exact identity is

```math
2|E(Q_*)|=5|V(Q_*)|+D_*-5b_*.
```

Thus that theorem only gives $`D_*-5b_*\le5\gamma-8`$;
the order cancels. The source's definition, bordered theorem and
the above limitations were checked directly on November 30, 2026.
This is a bounded applicability check, not an exhaustive literature audit.

## 7. Disjoint cut deficits and boundary support

### A simultaneous cut-packing bound

Use $`T,\Gamma,Q_*,\pi_*`$ from Section 6. Thus $`\Gamma=T-r-\{g,h\}`$, and $`Q_*`$ is an
infeasible vertex-identification quotient of $`\Gamma`$.

Let $`X_1,\ldots,X_t`$ be pairwise disjoint nonempty proper
shores of $`Q_*`$, and let $`S_i=\pi_*^{-1}(X_i)`$ be their
preimages in $`T-r`$. Each $`S_i`$ is proper in $`T-r`$.
The cut conclusion for $`T`$ gives

```math
|\delta_T(S_i)|\ge a_i,\qquad
a_i=\begin{cases}5,&|S_i|=1,\\6,&|S_i|\ge2.\end{cases}
```

Indeed, the only three-cut is the $`r`$-star, there are no
four-cuts, and every five-cut is an ordinary vertex star. A proper
ordinary shore with at least two vertices is neither side of any of
those stars.

Let $`k_i`$ count edges of the deleted $`r`$-star and the two
deleted marks that cross $`S_i`$. Quotient cuts pull back exactly, so

```math
|\delta_{Q_*}(X_i)|=|\delta_T(S_i)|-k_i.
```

Each star edge contributes to at most one $`k_i`$, since $`r`$
is in none of the disjoint preimages. Each deleted mark contributes
to at most two. Therefore $`\sum_i k_i\le3+2\cdot2=7`$, and

```math
\boxed{\ \sum_{i=1}^t
\max\{0,a_i-|\delta_{Q_*}(X_i)|\}\le7.\ }
```

In particular, dropping the distinction between singleton and
nonsingleton preimages gives the intrinsic quotient inequality

```math
\sum_{i=1}^t\max\{0,5-|\delta_{Q_*}(X_i)|\}\le7.
```

Taking all singleton shores yields

```math
\sum_{v\in V(Q_*)}\max\{0,5-\deg(v)\}\le7.
```

For example, at most three vertices can be cubic. The graph cannot
have one vertex of degree two and three cubic vertices. These are
consequences of a simultaneous packing bound, rather than separate
local cut restrictions. No inequality on the number of quintics follows
from them alone.

### At least three boundary entries remain nonzero

First note a consequence of the
[original marked minimum](MARKED-CORE.md#the-counterexample-class-and-source-scope).
Let $`J`$ be a simple connected bridgeless, fully partition-critical
graph for zero boundary,
with $`\mu(J)\lt\mu(H)`$ and

```math
\sum_{v\in V(J)}\max\{0,5-\deg_J(v)\}\le7.
```

These conditions are impossible. Each edge has a private one-zero
witness. Such a witness at an edge incident with a degree-two vertex
would leave exactly one nonzero incidence there, contradicting zero
boundary. Hence minimum degree is at least three.

A cut of size two or three whose two shores each have at least two
vertices gives two proper contractions, each obtained by capping one
shore with the other. Full criticality makes both capped graphs
flowable. A balanced nonzero two-tuple over $`\mathbf F_3`$ has
opposite entries; a balanced nonzero three-tuple has all entries equal.
Thus in either case the two cut tuples agree with the required
opposition after globally negating one flow if necessary. The flows
glue to a flow of $`J`$, a contradiction. It follows that there
are no two-cuts, and every three-cut is a cubic star.

The deficiency bound permits at most three cubic vertices. Mark all
of them, adding one other vertex if there is exactly one cubic; if
there are no cubics use no marks. Every three-cut now separates at
most three marks. This is the original admissible marked class,
independent of the other vertex degrees. Its smaller measure and
nonflow contradict the definition of $`H`$.

Apply this first to $`Q_*`$. If $`\beta_*=0`$, it has all the
displayed hypotheses, because

```math
\mu(Q_*)\le\mu(\Gamma)=\mu(T)-6\lt\mu(H).
```

Therefore $`\beta_*`$ is nonzero. Its support cannot have size
one because its total is zero.

Suppose its support consists of two vertices $`x,y`$. Add an
edge $`q=xy`$, oriented and valued so that its divergence is
$`-\beta_*`$, and call the resulting graph $`K`$. Any
zero-boundary nowhere-zero flow on $`K`$ restricts on $`Q_*`$
to either $`\beta_*`$ or $`-\beta_*`$. Both are infeasible,
the latter by global negation. Thus $`K`$ is nonflow; it remains
connected and bridgeless.

Moreover, $`K`$ is fully partition critical. For any pair
identification, take a feasible flow on the corresponding quotient
of $`(Q_*,\beta_*)`$. If the added edge survives, add it with
its fixed nonzero value to cancel the summed boundary. If its endpoints
are identified, its edge is discarded and the summed boundary is zero
already. Therefore every pair identification of $`K`$ is flowable,
and every further identification remains flowable. In particular,
the usual parallel-edge repair makes $`K`$ simple even if $`xy`$
was initially allowed to be an old edge.

Adding $`q`$ does not increase any singleton deficiency, and

```math
\mu(K)=\mu(Q_*)+1\le\mu(T)-5\lt\mu(H).
```

The preceding zero-boundary argument applied to $`K`$ is a
contradiction. Consequently the actual quotient satisfies

```math
3\le |\mathop{\mathrm{supp}}\beta_*|\le |B_*|\le7.
```

This conclusion uses the original marked minimum, not merely the
abstract transfer properties of a fully critical bordered graph.
It does not give a bound on the number of ordinary vertices.

The [classical critical-chain comparison](CRITICAL-CHAIN-COMPARISON.md)
shows why the packing data matter. An unbounded chain of $`K_4`$
two-sums has bounded boundary, quintic ordinary vertices, full partition
criticality, private witnesses and balanced transfers for every ordinary
pair. Its four cubic singleton shores have total deficit eight, so it
fails the packing inequality retained here. The comparison does not
show that the packing bound alone is sufficient for finite cores.

## 8. A bounded cubic closure sharpens the boundary reduction

The actual quotient has minimum degree at least three and between five
and seven supported boundary vertices. Adding one cubic tree and making
at most one further identification gives a zero-boundary fully critical
graph with four or five cubic vertices. Their positions in the added
tree remain specified. This bounds the added structure, not the ordinary
order.

Abbreviate the fully partition-critical bordered graph $`(Q_*,\beta_*)`$
by $`(Q,\beta)`$. Retain the original marked minimum $`H`$ and
least three-corner core $`T`$. The preceding conclusions give

```math
\mu(Q)\le\mu(T)-6,\qquad \mu(T)\le\mu(H)-40,
\qquad 3\le b:=|\mathop{\mathrm{supp}}\beta|\le7,
```
```math
D(Q):=\sum_v\max\{0,5-\deg_Q(v)\}\le7.
```

The graph is simple, connected and bridgeless, and every edge has a
private one-zero witness. There are at most seven designated boundary
vertices of total degree at most 48; other vertices are quintic.
We retain the original quotient map from $`T-r`$ and the stronger
weighted disjoint-shore cut budget above, rather than replacing it by the
singleton inequality above.

Every degree-two vertex of $`Q`$ has nonzero boundary. Otherwise a
private one-zero witness at either incident edge would leave one
nonzero incidence at a zero-boundary vertex.

Define

```math
a=
|\{v:\deg_Q(v)=3,\ \beta(v)=0\}|
+
|\{v:\deg_Q(v)=2\}|.
```

The degree-two vertices are in the support, so the two sets are
disjoint. Their contributions to $`D(Q)`$ are respectively two and
three. In particular $`a\le3`$.

### One tree realizes the prescribed boundary

Let $`p`$ and $`q`$ be the numbers of $`+1`$ and $`-1`$ entries
of $`\beta`$, so $`p+q=b`$ and $`p-q\equiv0\pmod3`$. Set

```math
m=b-2,\qquad
r_C=\frac{p+b-3}{3},\qquad
s_C=\frac{q+b-3}{3}.
```

These are nonnegative integers with $`r_C+s_C=m`$. If one of $`r_C,s_C`$
is zero, necessarily $`b=3`$; take a single cubic vertex with its
three external ports, all having the required sign.

Otherwise $`r_C,s_C\ge1`$. Put $`d=m-1`$. Then

```math
r_C\le d\le3r_C,\qquad s_C\le d\le3s_C,
\qquad 3r_C-d=p,\quad 3s_C-d=q.
```

The lower bounds follow from $`r_C+s_C=m`$ and positivity of both
parts; the upper bounds follow from $`p,q\ge0`$. Thus there are
positive integer degree sequences, each entry at most three, on
parts of sizes $`r_C,s_C`$, each with sum $`d`$.

Any such pair of degree sequences is realized by a bipartite tree.
For completeness, if $`m=2`$, both degrees are one. Otherwise
some requested degree is one. Choose it in one part and a requested
degree at least two in the opposite part; such a degree exists unless
the two-vertex base case applies. Delete the leaf request, decrease
that opposite degree by one, realize the smaller positive sequences
inductively, and restore the leaf. This preserves the upper bound three.

Let $`C`$ be the resulting tree, and add $`3-\deg_C(v)`$
ports at each vertex. Its two parts have respectively $`p,q`$
ports. Attach these ports bijectively to the support vertices of
$`Q`$, matching the signs of $`\beta`$. The tree has $`m=b-2`$
vertices and $`b`$ ports.

At any cubic vertex a nowhere-zero $`\mathbf F_3`$-flow has one
common outward incidence value. Across an internal edge the two
values are opposite. Since $`C`$ is a tree, its nonzero flow
assignments therefore have exactly two possible port tuples:
$`\beta`$ and $`-\beta`$, with a unique internal extension for
each. In this sentence the port values are oriented outward from $`C`$.
The same edge consequently contributes $`-\beta`$ at its old
$`Q`$ endpoint.

### Closure and restricted criticalization

Let $`K`$ be the graph obtained by the attachment just described.
Any nowhere-zero zero-boundary flow of $`K`$ restricts on $`Q`$
to $`\beta`$ or $`-\beta`$. Neither is feasible, the latter by
global negation. Thus $`K`$ is nonflow.

It is connected and bridgeless. Old $`Q`$ edges already lie on
cycles. Each added port edge lies on a cycle using another port and
paths in $`C`$ and $`Q`$. For an internal tree edge, each component
of its deletion contains at least two ports: a component on $`t`$
tree vertices has $`t+1`$ ports. A path in $`Q`$ between ports
on its two sides therefore gives a cycle through that tree edge.
The port endpoints in $`Q`$ are distinct.

The number of added vertices is $`b-2`$, and the number of added
edges is $`(b-3)+b=2b-3`$. Therefore

```math
\mu(K)=\mu(Q)+3b-5
\le\mu(T)+3b-11
\le\mu(T)+10
\le\mu(H)-30.
```

If a vertex partition of $`K`$ has two distinct old $`Q`$
vertices in the same part, its quotient is flowable. First identify
those two vertices in $`Q`$, use full criticality to obtain a
flow with the summed boundary, attach the fixed tree flow, and then
push through the remaining identifications, discarding loops.
All retained edges stay nonzero.

Consequently, every zero-boundary infeasible partition of $`K`$
has at most one old $`Q`$ vertex per part. Starting with $`K`$,
repeatedly make any pair identification that preserves infeasibility,
and stop. At most $`m=b-2`$ identifications are possible, since
all $`Q`$ vertices must remain in distinct parts. The final graph
$`J`$ is fully partition-critical for zero boundary: any further
pair identification is flowable, and flowability persists through
additional identifications.

Quotient cuts pull back, so $`J`$ is connected and bridgeless.
The usual parallel-edge repair shows that it is simple, and each edge has
a private one-zero witness. Thus it has no degree-two vertex.
The two-/three-cut gluing argument in Section 7
shows that its only three-cuts are cubic stars. Since $`\mu(J)<\mu(H)`$,
it must have at least four cubic vertices; otherwise marking its
at most three cubics (with a second arbitrary mark if there is only
one) contradicts the original marked minimum.

### Exact degrees of the contracted tree parts

Write $`F`$ for the set of tree vertices in a part of the final
partition. If $`F\ne\varnothing`$, let $`c(F)`$ be the number
of components of the forest $`C[F]`$.

A part containing only tree vertices has degree

```math
3|F|-2|E(C[F])|=|F|+2c(F).
```

It is cubic exactly when $`F`$ is one singleton. In particular,
a nontrivial identification of tree vertices never creates a cubic
vertex.

A part containing an old vertex $`v`$ and a nonempty set $`F`$
has degree

```math
\deg_Q(v)+\epsilon_v+|F|+2c(F)-2t_v(F),
```

where $`\epsilon_v=1`$ if $`\beta(v)\ne0`$, and zero otherwise,
and $`t_v(F)=1`$ if the unique added port at $`v`$ ends in $`F`$,
and zero otherwise. Here $`0\le t_v(F)\le\epsilon_v\le1`$.
The degree is at least $`\deg_Q(v)+2`$, and hence at least four.
This remains the exact cut degree after all other parts are identified;
only edges internal to the part are deleted as loops.

A singleton old vertex instead has degree $`\deg_Q(v)+\epsilon_v`$.
It is cubic exactly in the following two situations: it was a
zero-boundary cubic of $`Q`$, or it was a degree-two vertex of
$`Q`$. These are exactly the $`a`$ vertices counted above.

Let $`s_0`$ be the number of original tree vertices that remain
singleton parts, and $`a_0\le a`$ the number of those old
candidate cubic vertices that remain singleton parts. We obtain
the exact count

```math
n_3(J)=s_0+a_0.
```

Since $`n_3(J)\ge4`$, it follows that

```math
s_0\ge4-a\ge1,\qquad
4\le n_3(J)\le a+b-2\le8,
\qquad a+b\ge6.
```

Moreover, every old $`Q`$ vertex occupies a distinct part, and
the $`s_0`$ tree singletons occupy additional parts. If $`d_0`$
is the number of identifications, then

```math
d_0=|V(K)|-|V(J)|
\le m-s_0
\le a+b-6
\le b-3\le4.
```

Thus at least one added tree vertex survives as a cubic singleton
in every terminal infeasible quotient.

### Seven deleted incidences force five to seven supported vertices

For each old quotient vertex $`v`$, let $`U_v`$ be its original
preimage in $`T-r`$, and let $`k_v`$ count the deleted incidences
crossing $`U_v`$: the three old $`r`$-spokes and the two marked
edges $`g,h`$. These preimages partition $`V(T)\setminus\{r\}`$.
A spoke contributes once, and a marked edge contributes twice if its
ends belong to different parts and zero otherwise. Therefore

```math
\sum_v k_v\le3+2+2=7.
```

The prescribed boundary $`\beta(v)`$ is the signed sum of these
deleted incidences. Deleted edges internal to a part cancel. In
particular, every supported vertex requires $`k_v\ge1`$.

Let $`c_3`$ count the zero-boundary cubic vertices of $`Q`$, and
let $`c_2`$ count its degree-two vertices, so $`a=c_3+c_2`$.
A zero-boundary cubic requires $`k_v\ge2`$, since its original
ordinary shore has cut at least five. A degree-two vertex requires
$`k_v\ge3`$ and is already included among the supported vertices.
Counting these costs only once gives the global inequality

```math
2c_3+3c_2+(b-c_2)=2a+b\le7.
```

Combining this with $`a+b\ge6`$ yields

```math
a\le1,\qquad b\ge5,
\qquad a=0\Longrightarrow b\ge6.
```

The stronger nonsingleton reconstruction threshold also excludes degree
two. An original quintic vertex is incident with at most one old
$`r`$-spoke and at most one of the two disjoint marked edges.
Thus a degree-two vertex of $`Q`$ cannot have a singleton original
preimage. Its original ordinary shore consequently has cut at least
six, giving $`k_v\ge4`$. The strengthened charge count is

```math
2a+b+c_2\le7.
```

If $`a=0`$, then $`c_2=0`$. If $`a=1`$, the preceding two
inequalities force $`b=5`$, and the strengthened count again gives
$`c_2=0`$. Hence $`Q`$ has minimum degree at least three and
at most one zero-boundary cubic vertex. Uniformly,

```math
(a,b)\in\{(1,5),(0,6),(0,7)\},
\qquad 4\le n_3(J)\le5,
\qquad d_0\le a+b-6\le1.
```

This uses the actual deleted-incidence budget, rather than the weaker
abstract boundary-capacity or singleton-deficiency conditions.

The cubic vertices also retain their placement. If $`(a,b)=(1,5)`$,
no identification occurs: the three tree cubics induce a path, and the
old zero-boundary cubic has no added port, so it is isolated in the
induced cubic subgraph. If $`(a,b)=(0,6)`$, again no identification
occurs and all four cubics induce exactly the original tree $`C`$,
a four-vertex path or claw. If $`(a,b)=(0,7)`$, either all five
tree vertices remain singleton, or the sole identification joins one
tree vertex to one old vertex. Identifying two tree vertices would
leave at most three singleton tree vertices and hence at most three
cubics, which is impossible. In the latter situation the four cubics
induce $`C`$ with that one tree vertex deleted. This is retained
placement data, not a classification of all zero-boundary critical graphs.

### Retained structure and remaining scope

The reduction adds at most five tree vertices, performs at most one
identification, and produces a zero-boundary fully critical nonflow
graph with four or five cubic vertices. Outside the images
of the original boundary and the added tree, vertices remain the old
quintics. At most one old vertex can be absorbed into a tree-containing
part. The added skeleton, its port labels and the composite quotient
map are retained as part of the data.

In particular, the old cut-packing constraints are not discarded:
for a shore of $`J`$, its preimage in $`K`$ has some old-vertex
set $`U\subseteq V(Q)`$ and some tree-vertex set $`F`$.
The cut consists of $`\delta_Q(U)`$ together with the added
tree and port edges crossing that preimage. The latter contribution
is nonnegative. Therefore, for disjoint shores whose old-vertex
preimages are nonempty and proper, the original weighted cut-packing
budget remains valid using the original $`T`$-preimages of the $`U`$'s.
Shores supported only on the bounded tree require their own explicit
degree formulas above.

The size comparison is also bounded:

```math
|V(Q)|+1\le|V(J)|\le|V(Q)|+5,
\qquad |V(T)|-4\le|V(J)|\le|V(T)|+4.
```

This is a global conversion to a critical graph with a controlled
added skeleton. The inequality $`a+b\ge6`$ is necessary; it is
not a bound on the number of ordinary vertices. Suppressing or
contracting further tree parts without tracking their zero sectors
is not justified. No finite-core or nonvanishing conclusion is claimed.


## Verification and scope

On November 30, 2026, coordinating and independent five-flow agents
passed actual-file review of the complete scratch proof, including
the degree-eight splitting, support restoration without an initial
flow lift, single-zero extension, order alternative and affine-cover
arithmetic. The primary upper-bound construction was checked directly
for the comparative statement only. Both reviewers also passed the final
integrated proof and README, with the eligible-edge scope made explicit.
No graph census or numerical test was used, and
no finite-core or nonvanishing conclusion is claimed.

The coordinating and independent five-flow reviewers passed the actual
scratch proof of Sections 5–6 on November 30, 2026, including the
degree-ten splitting, one-sign versus two-sign quantifiers and the
simultaneous bounded-boundary reduction. Both then passed the final
integrated Sections 5–6 and README before the balanced-pair strengthening.
Both reviewers then checked the actual Lau–Yung source and passed the
final amended Sections 5–6 and README, including balanced transfers and
the directed-cut consequences. Scoped Markdown and whitespace checks
passed for the amended files. No numerical computation enters this extension.

The coordinating and independent five-flow reviewers passed the actual
scratch proof of the strengthened Section 6 on November 30, 2026.
The coordinating reviewer also checked the primary-source applicability
note. Both reviewers then passed the final integrated Section 6 and
README, including the full-partition quantifier, the four-identification
and 48-degree bounds, and the retained balanced transfers. Scoped
Markdown and whitespace checks passed. No numerical computation enters
this strengthening.

The coordinating and independent five-flow reviewers passed the actual
scratch proof of Section 7 on November 30, 2026, including the weighted
cut-packing bound, the zero-boundary critical-graph argument and the
one-edge closure excluding two supported boundary vertices. Both then
passed the final integrated Section 7, comparison note and README.
Scoped Markdown and whitespace checks passed. No numerical test was used.

The coordinating and independent five-flow reviewers passed the actual
scratch proof of Section 8 on November 30, 2026, including the uniform
cubic tree, exact quotient-part degrees, deleted-incidence charging,
degree-two exclusion and retained cubic placement. Both reviewers then
passed the final integrated Section 8 and README. Scoped Markdown and
whitespace checks passed. No numerical computation enters the proof.
