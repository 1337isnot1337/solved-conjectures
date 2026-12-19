# Rebuild full boundary criticality inside the normalized response class

A new minimum in the closed normalized class supplies private edge-zero
witnesses and a fully partition-critical boundary quotient with at most
seven boundary vertices and total boundary degree at most 48. Its disjoint
cut-deficit bound is eight. Signed incidence charging then gives a
four- or five-cubic critical closure with measure at most
$`\mu(T)+9`$. The four-support extreme is excluded using the saved
arbitrary-degree cubic-placement reductions, so the support has size at
least five and at most one old vertex contributes a cubic to the closure.
Allowing ordinary quartics in the protected-wire input further forces the
initial closure to have five cubics, with $`(a,b)=(0,7)`$ or $`(1,6)`$.
A [subsequent strict descent](CENTRAL-SIX-SUPPORT-DESCENT.md) excludes the
six-support alternative, leaving $`(a,b)=(0,7)`$.
A [seven-port choice](SEVEN-SUPPORT-PATH-CHOICE.md), conditional on the
initial path closure itself being critical, avoids nonstar four-cuts
before degree normalization while retaining its possible quartic.
The [completed initial-path normalization](INITIAL-SEVEN-PATH-ELIMINATION.md)
then excludes an initially critical seven-support path. The
[proper-quotient continuation](PROPER-SEVEN-PATH-ELIMINATION.md) excludes
the four-cubic alternatives as well, contradicting the assumed strict
normalized entry. The construction of that entry from an arbitrary
original three-corner core is not unconditional.
These conclusions are rebuilt from the normalized graph;
they do not inherit the original reconstruction's deficit-seven bound,
degree data or cubic placement. No ordinary-order bound follows.

## 1. Minimum and exact auxiliary data

Keep the [original minima](THREE-CORNER-CORE.md#1-keep-the-three-minimum-classes-separate)
$`H,R,P,T`$ fixed. Choose $`K`$ of least measure
$`\mu=|V|+|E|`$ in the [closed normalized class](TERMINAL-FREE-SHORE-CLEANUP.md#1-the-invariant-at-completed-stages)
$`\mathcal N`$. Under the
[specified two-pair reconstruction hypothesis](TWO-PAIR-RESPONSE-DESCENT.md#1-exact-placement-and-the-eight-attachments),
the actual two-wire normalization supplies an entry, so
$`\mu(K)\le\mu(T)-1`$. The designated vertices
$`c,u,v,x,y`$ are distinct; $`c`$ is cubic and all others are quintic.
The disjoint ordinary marks are $`g=uv,h=xy`$, and the normalized support
relative to $`b_c`$ is exactly $`\{(++),(+-),(-+)\}`$.
The only three-cut is the cubic star. Keep the labelled auxiliaries

```math
G_1=K+cu+cv,\qquad \lambda(G_1)\ge5,
\qquad
G_2=K-g-h+cu,\qquad \lambda(G_2)\ge4.
```

They differ by exactly $`g,h,cv`$. Their stars coincide at every vertex
outside $`Z_0=\{c,u,v,x,y\}`$. The reference orientations remain part of
the marked data, independently of the endpoint names.

Minimality and the [joint cleanup](TERMINAL-FREE-SHORE-CLEANUP.md#6-a-terminating-joint-reduction)
imply that every terminal-free five-shore is a singleton, no terminal-free
six-shore exists, and the canonical four-cut chain has at most
$`2N_0+2`$ interfaces, where

```math
N_0=9^8\cdot5^4\cdot2^{48}\cdot7^{2048}.
```

In particular every nonsingleton terminal-free shore has cut at least
seven. These are properties of this new minimum, not assertions about
arbitrary descendants.

## 2. A strict two-vertex split forces the forbidden response

Let $`a,b`$ be distinct vertices outside $`Z_0`$, and let $`m`$ be
their edge multiplicity. Since $`\{a,b\}`$ is terminal-free,

```math
10-2m=\delta_K(\{a,b\})\ge5,
```

so $`m\le2`$. Identify $`a,b`$ to $`s`$ and delete precisely their
$`m`$ internal edges as loops. The common tip star in the two auxiliaries
has even degree $`D=10-2m\in\{10,8,6\}`$. Quotient cuts pull back
to the original cuts, so the high and low connectivities remain five and
four. Their three labelled difference edges avoid $`s`$.

Apply complete [nested splitting](TWO-WIRE-RESPONSE-NORMALIZATION.md#7-complete-nested-54-splitting-with-a-bounded-edge-difference)
at $`s`$. All designated vertices survive. There are at least six
survivors: $`K`$ has even order, and the two extra vertices together with
the five designated vertices force $`|V(K)|\ge8`$. Every survivor has
total high-auxiliary degree five or six. A loop there would lower its cut
degree below five, contrary to the preserved local connectivity between
survivors. Thus no new loop occurs. Tip splitting cannot create a loop
at the tip itself. The output $`L`$ is loopless, with $`c`$ cubic,
all other vertices quintic, and the labelled marks and temporary edges
retained. It has both strong auxiliary bounds and exactly two fewer
vertices:

```math
\mu(L)=\mu(K)-7. \qquad\text{(N1)}
```

Equivalently, identification and loop deletion cost $`1+m`$, and
removing the even tip costs $`1+D/2=6-m`$.

The auxiliary bounds imply $`\lambda(L)\ge3`$ and
$`\lambda(L+cu)\ge4`$. Every three-cut of $`L`$ separates $`c,u`$
and avoids both marks. Indeed, with $`\alpha`$ indicating separation of
$`c,u`$ and $`j_g,j_h`$ indicating crossing marks,

```math
\delta_L=\delta_{L-g-h+cu}+j_g+j_h-\alpha.
```

Equality to three forces $`\alpha=1`$ and $`j_g=j_h=0`$. Hence
$`L`$ is admissible for the [original minimum](MARKED-CORE.md#the-counterexample-class-and-source-scope)
with marks $`\{c,u\}`$. That class permits ordinary marked vertices
and bridgeless two-cuts, though here $`L`$ is three-edge-connected.
Since its measure is below $`\mu(H)`$, it has a nowhere-zero 3-flow.

Suppose $`L`$ has no normalized $`--`$ response. Its nonempty response
is then a subset of the three allowed corners. The saved
[anchored restoration](TWO-WIRE-RESPONSE-NORMALIZATION.md#4-no-proper-subset-of-the-three-corners-survives),
[phase localization](TWO-WIRE-RESPONSE-NORMALIZATION.md#6-exact-response-preserving-three-cut-localization)
and [strong auxiliary pullback](TWO-WIRE-RESPONSE-NORMALIZATION.md#10-response-localization-retains-the-stronger-auxiliaries)
return a graph in $`\mathcal N`$ of measure at most $`\mu(L)`$.
All tests occur after the split block is complete;
$`\mu(L)\le\mu(T)-8`$ provides the required original-minimum margins.
This contradicts the new choice of $`K`$. Therefore $`L`$ has a
$`--`$ flow.

This argument does not assume that an arbitrary flow on $`L`$ initially
lifts to a nowhere-zero flow on $`K`$. The restored edges test precisely
that issue.

## 3. New pair transfers and private edge witnesses

Normalize the forbidden flow on $`L`$ to $`b_c=1`$ and lift it through
the paired paths to the identified graph. All original edges except the
$`m`$ deleted edges are nonzero, and the marked coordinates and cubic
star retain their prescribed forbidden values. Splitting the joint
conservation equation back into $`a,b`$ gives opposite divergences.

If $`m=0`$, these divergences cannot both vanish, since that would give
a nowhere-zero forbidden flow on $`K`$. Thus for some
$`\epsilon\in\mathbf F_3^\times`$ there is a nowhere-zero assignment
on $`K`$ with divergences $`\epsilon,-\epsilon`$ at $`a,b`$ and
zero elsewhere, retaining $`b_c=1`$ and $`g=h=-1`$. No assertion of
both signs or balanced outdegrees is made in this case.

If $`m=1`$, there is a unique value on the missing edge restoring zero
divergence at both endpoints. It must be zero; otherwise the forbidden
response extends to $`K`$. This is a private one-zero witness at the
chosen edge. Its four nonzero incidences at each endpoint are two plus
and two minus. Assigning either nonzero value to the edge gives both
signs of the pair transfer, with balanced outdegrees two and three after
orienting by the signs.

If $`m=2`$, two nonzero values in $`\mathbf F_3`$ can realize any
prescribed sum. They fill the missing parallel edges and give the forbidden
response, a contradiction. Thus every edge with both endpoints outside
$`Z_0`$ is simple and has the private witness just established.

## 4. Seven deleted incidences give a bridgeless boundary problem

Delete $`c`$ and the two marked edges, and put

```math
\Gamma=K-c-g-h,\qquad M=\{u,v,x,y\}.
```

Prescribe the seven individual removed incidence values by $`b_c=1`$
and $`g=h=-1`$ in their reference orientations. Let $`\beta`$ be the
negative of those prescribed outward divergences on $`\Gamma`$. It has
total sum zero. The boundary problem $`(\Gamma,\beta)`$ is infeasible,
since a feasible flow would restore the forbidden response on $`K`$.
Let $`B`$ be the endpoints of the removed incidences. Then
$`M\subseteq B`$, $`|B|\le7`$, and, counting multiplicities,

```math
\sum_{w\in B}k_w=7,\qquad
\deg_\Gamma(w)=5-k_w,\qquad
\sum_{w\in B}\deg_\Gamma(w)=5|B|-7\le28.\quad\text{(N2)}
```

The graph $`\Gamma`$ is bridgeless. Indeed $`G_2`$ is $`\Gamma`$
plus $`c`$ and its four labelled incidences, namely the three old spokes
and the temporary edge $`cu`$. For any proper nonempty shore of
$`\Gamma`$, choose it or its complement to meet at most two of these
incidences. Its cut in $`\Gamma`$ has size at least two because
$`\lambda(G_2)\ge4`$. This also proves connectedness.

For any two vertices of $`\Gamma`$ outside $`M`$, Section 3 supplies
a feasible boundary $`\beta+\epsilon(1_a-1_b)`$ for some nonzero
$`\epsilon`$. Adjacent pairs admit both signs and the private zero
witness. Either vertex may be an old neighbor of $`c`$: the cubic-star
values were fixed throughout, so these transfers belong to the same
boundary problem. Also $`\mu(\Gamma)=\mu(K)-6`$.

## 5. Full partition criticalization costs at most four identifications

Identify arbitrary vertex pairs while retaining infeasibility, discard
loops, and stop when every distinct pair identification is feasible.
The final graph $`Q_*`$, with summed boundary $`\beta_*`$, is fully
partition-critical: a nontrivial partition has an initial pair, and a
feasible boundary flow remains feasible under further identifications
after loops are deleted.

Every infeasible composite bag contains at most one original vertex of
$`\Gamma`$ outside $`M`$. Otherwise the transfer for two such vertices
becomes a feasible flow upon identifying their bag. A bag with $`m_i`$
vertices of $`M`$ and $`t_i\in\{0,1\}`$ outside it removes at most
$`m_i+t_i-1\le m_i`$ vertices. Summing gives at most four
identifications. The bags need not be connected.

Quotient cuts pull back to cuts of $`\Gamma`$, so $`Q_*`$ is
bridgeless. It is simple: with two parallel edges between $`a,b`$, a
flow after identifying $`a,b`$ lifts with all other edges nonzero;
two nonzero values of any required sum then repair the endpoint divergence,
contradicting infeasibility. Any discarded loops may be assigned arbitrary
nonzero values. Similarly, lifting a feasible edge-contraction flow gives
a private one-zero witness at every edge of $`Q_*`$: the unique value
restoring $`\beta_*`$ on that edge must be zero.

The original private witnesses give more. An original edge avoiding
$`M`$ cannot become a loop in an infeasible quotient, since its zero
could then be replaced freely by a nonzero value. Two such edges cannot
become parallel, since their total could be filled by two nonzero values.
Thus all original edges avoiding $`M`$ survive as distinct simple edges.
There are at most 16 other edges of $`\Gamma`$: the four vertices of
$`M`$ have total degree 20 in $`K`$, the two deleted marks use four
incidences, and deleted spokes can only lower the remainder.

Let $`B_*`$ be the images of $`B`$. Every nonsingleton bag contains a
vertex of $`M`$, so it creates no boundary-free fused vertex. There are
at most seven designated boundary vertices. At most four vertices outside
$`B`$ are absorbed, each originally quintic. Internal-edge deletion can
only reduce degree, giving

```math
\sum_{w\in B_*}\deg_{Q_*}(w)\le28+4\cdot5=48.\quad\text{(N3)}
```

All vertices outside $`B_*`$ remain original quintics. In particular,

```math
|V(K)|\le|V(Q_*)|+5,\qquad
\mu(Q_*)\le\mu(K)-6.\quad\text{(N4)}
```

The original some-sign pair transfers push forward for any two vertices
outside $`B_*`$. For adjacent such vertices both signs and balanced
endpoints remain, since their incidences were untouched. Full criticality
also gives a some-sign transfer for every other pair in $`Q_*`$, without
an additional balance assertion.

## 6. The altered disjoint-cut deficit is eight

Let $`U_i`$ be disjoint proper shores of $`Q_*`$, and let $`S_i`$ be
their original preimages in $`K-c`$. If $`k_i`$ counts deleted edges
crossing that preimage, then

```math
\delta_{Q_*}(U_i)=\delta_K(S_i)-k_i,\qquad
\sum_i k_i\le7.\quad\text{(N5)}
```

Internal deleted marks do not count. Each removed spoke is charged at most
once and each marked edge at most twice over disjoint shores.
The complement of each $`S_i`$ contains $`c`$ and another vertex, so
its cut is not the cubic star. Thus $`\delta_K(S_i)\ge4`$. Equality
requires $`u\in S_i`$, since every four-cut separates $`c,u`$.
At most one disjoint shore has this exception; all others have cut at
least five. Therefore

```math
\sum_i\max\{0,5-\delta_{Q_*}(U_i)\}\le8.\quad\text{(N6)}
```

The older deficit-seven conclusion cannot be substituted here.

If $`U`$ avoids $`B_*`$, its preimage avoids $`B`$ and all designated
vertices. It contains only original singleton vertices, and no deleted
edge meets it. Hence $`\delta_{Q_*}(U)=\delta_K(S)`$. A singleton
has degree five; for $`|U|>1`$, least-measure cleanup gives

```math
\delta_{Q_*}(U)\ge7.\quad\text{(N7)}
```

Accordingly every cut of size at most six with both shores nonsingleton
separates the bounded boundary set. Its edges need not meet that set.
No bound on long nested boundary-separating cuts in $`Q_*`$ is asserted.

## 7. Incidence signs exclude zero and two supported boundary entries

We first recall the precise elementary consequence of the original minimum:
a bridgeless, fully partition-critical zero-boundary nonflow graph $`J`$
of measure below $`\mu(H)`$ has at least four cubic vertices.
Private one-zero witnesses exclude degree two, and bridgelessness excludes
degree one. Across a nontrivial two- or three-cut with both shores of order
at least two, the two proper contracted flows glue: the balanced nonzero
cut tuple is unique up to global negation. Thus every three-cut is a cubic
star. With at most three cubics, mark all of them, adding another vertex
when there is exactly one and using no marks when there are none. This
would be an admissible smaller graph for $`H`$. Parallel-edge repair
also applies; no quintic-degree hypothesis is needed.

For a vertex $`w`$ of $`Q_*`$, let $`S_w`$ be its preimage and let
$`k_w`$ count deleted incidences crossing it. Simultaneously,

```math
\deg_{Q_*}(w)=\delta_K(S_w)-k_w,\qquad
\sum_w k_w\le7,\qquad
\beta_*(w)=-\sum\text{prescribed crossing values}.\quad\text{(N8)}
```

Internal deleted marks contribute to neither quantity. Every individual
prescribed crossing value is nonzero, and $`\delta_K(S_w)\ge4`$.

If $`\beta_*=0`$, a cubic vertex requires $`k_w\ge1`$, but
$`k_w=1`$ would make its boundary nonzero. Every cubic therefore consumes
at least two of the seven incidences. There are at most three cubics,
contradicting the preceding consequence at $`\mu(Q_*)\le\mu(K)-6`$.
Support size one is impossible because the total boundary is zero.

If the support is exactly $`\{x_0,y_0\}`$, add an edge between them
with a prescribed value cancelling the boundary. The resulting
zero-boundary graph $`J`$ is nonflow: any flow would restrict to a
$`\beta_*`$ or $`-\beta_*`$ flow on $`Q_*`$. It is fully
partition-critical. For a nontrivial partition keeping the endpoints
distinct, use the feasible quotient of $`Q_*`$ and add the cancelling
edge. If the endpoints are identified, the summed boundary is zero and
the added edge is a discarded loop. Adding an edge preserves bridgelessness,
and $`\mu(J)\le\mu(K)-5<\mu(H)`$.

Every cubic outside the two endpoints was a zero-boundary cubic and costs
at least two incidences. A cubic at an endpoint arose from degree two in
$`Q_*`$, and its preimage cut at least four also gives $`k_w\ge2`$.
Again there are at most three cubics, a contradiction. Thus

```math
3\le b=|\mathop{\mathrm{supp}}\beta_*|\le7.\quad\text{(N9)}
```

This reproves the exclusions without a deficit-seven assumption.

## 8. A cubic closure with one explicitly charged exception

Let $`a`$ count zero-boundary cubics of $`Q_*`$ and all its degree-two
vertices. The latter have nonzero boundary: a private zero on one incident
edge would otherwise force the other edge to vanish. Let $`e`$ count
degree-two vertices whose original preimage has cut four. Such a vertex
has $`k_w=2`$. Every four-shore omitting $`c`$ contains $`u`$, so
disjoint quotient preimages give

```math
e\in\{0,1\},\qquad e\le a.\quad\text{(N10)}
```

Every zero-boundary cubic has $`k_w\ge2`$. A degree-two vertex has
$`k_w\ge3`$ unless counted by $`e`$. Every other supported vertex
uses at least one incidence. These disjoint charges imply

```math
2a+b\le7+e.\quad\text{(N11)}
```

Attach the [cubic tree realizing the prescribed boundary](GLOBAL-SINGLE-ZERO.md#one-tree-realizes-the-prescribed-boundary),
then criticalize while keeping zero-boundary infeasibility. The tree has
$`b-2`$ vertices, gives each supported old vertex one port, and fixes its
whole tuple up to global sign. Its measure cost is $`3b-5\le16`$.
The closure is bridgeless: old edges already lie on cycles; each tree or
attachment edge also lies on a cycle through the connected old graph and
ports on both sides. Its measure is at most

```math
\mu(Q_*)+3b-5\le\mu(K)+10\le\mu(T)+9<\mu(H).\quad\text{(N12)}
```

The last margin uses $`\mu(T)\le\mu(H)-40`$.

No infeasible criticalizing bag contains two old vertices. Identifying
those two first permits a boundary flow on $`Q_*`$, which extends over
the fixed tree tuple; further identifications preserve feasibility.
No nontrivial bag creates a cubic. A tree-only bag with $`s\ge2`$
vertices has degree at least $`s+2\ge4`$. A bag with one old vertex
$`w`$ and $`s\ge1`$ tree vertices has at most $`s-1`$ internal tree
edges and at most one old attachment. If $`\epsilon_w\in\{0,1\}`$
is the old port count, its degree is at least

```math
\deg_{Q_*}(w)-\epsilon_w+s+2\ge s+3\ge4.\quad\text{(N13)}
```

Here $`Q_*`$ is bridgeless and has minimum degree at least two.
Before criticalization the old cubics are exactly the $`a`$ counted
vertices; the other $`b-2`$ cubics belong to the tree. The final critical
graph has at most $`a+b-2`$ cubics, and Section 7 requires at least four.
Combining these bounds yields

```math
a+b\ge6,\qquad 2a+b\le7+e,\qquad 0\le e\le\min\{1,a\},
```

```math
6\le a+b\le7,\qquad a\le2,\qquad b\ge4.\quad\text{(N14)}
```

Thus the new closure has four or five cubics. These conclusions use the
signed seven-incidence data together with the single possible four-shore
exception. They do not transfer the older closure's degree, placement,
nonadjacency or $`\mu(T)+7`$ bounds. The next section separately proves
support at least five. The supported degree-two exception remains in the
hypotheses, and the current measure bound is $`\mu(T)+9`$.

## 9. The four-support extreme forces an excluded cubic placement

Suppose $`b=4`$. The inequalities in (N14) force $`a=2,e=1`$.
The lower incidence charge $`2a+b-e=7`$ exhausts all seven incidences,
so every charge is at its lower bound. There is a unique supported
degree-two vertex $`w`$ whose preimage has cut four and $`k_w=2`$.
That preimage contains $`u`$. Every other vertex preimage has old cut
at least five, because the preimages are disjoint and every four-shore
omitting $`c`$ contains $`u`$.

The other vertex counted by $`a`$ is either a zero-boundary cubic using
two incidences or a supported degree-two vertex using three. Each remaining
supported vertex uses one incidence, and each remaining unsupported vertex
uses none.

The balanced four-port cubic tree is an edge between two cubic vertices:
the four nonzero boundary entries have two of each sign. Each supported
old vertex receives one attachment. In particular $`w`$ becomes a cubic
attached to one end of that tree. The four cubic vertices of the closure
therefore contain a connected $`P_3`$.

Every other old vertex in the closure has degree at least five. For a
supported vertex not counted by $`a`$, the one removed incidence is
replaced by its attachment, so its closure degree equals the old preimage
cut. The same equality holds for an unsupported vertex not counted by
$`a`$, with neither deletion nor attachment. These preimages all have
cut at least five. The two old cubics were already counted separately.

There are exactly four cubics before any further criticalization.
A nontrivial infeasible bag cannot contain two old vertices, and every
other nontrivial bag absorbs a tree cubic. By (N13) no such bag creates
a new cubic. Any proper infeasible quotient would therefore eventually
produce a fully critical zero-boundary graph with at most three cubics,
contrary to Section 7. Thus the uncontracted closure $`J`$ itself is
fully partition-critical. It is bridgeless, simple by parallel-edge repair,
and has only cubic-star three-cuts. Its exact measure is

```math
\mu(J)=\mu(Q_*)+7\le\mu(K)+1\le\mu(T).\quad\text{(N15)}
```

There are at least four old vertices since $`b=4`$, so $`|V(J)|\ge6`$.

The [general critical separator proof](CUBIC-FRAME-SEPARATORS.md#3-criticality-passes-to-the-pieces)
uses full zero-boundary criticality, bridgelessness and the original
measure margin; its later reconstruction-specific fusion argument is not
needed. Each nontrivial piece of a genuine two-vertex separator requires
at least two cubic vertices away from its poles. With exactly four cubics,
the poles are noncubic and the two pieces each contain exactly two cubics.
The connected cubic $`P_3`$ cannot straddle pieces joined only through
noncubic poles, and it cannot fit into either piece. Hence $`J`$ is
three-vertex-connected.

The [arbitrary-degree low-cut theorem](LOW-CUT-STRUCTURE.md) now applies
with the stronger margin $`\mu(J)\le\mu(T)\le\mu(H)-40`$.
Every four-cut has a quartic-singleton or adjacent-cubic-pair shore, and
every cubic-free five-shore is a quintic singleton. The quartic alternative
is absent because every noncubic vertex has degree at least five.

The four cubics cannot contain a triangle: its three-cut would have both
shores of order at least three. A cycle without a triangle must be a
four-cycle, whose full vertex set has boundary four. Its complement has
at least two noncubic vertices, so neither shore is a quartic singleton
or an adjacent cubic pair. This also contradicts the cut theorem.
The induced cubic graph is therefore a forest containing $`P_3`$:
it is either a connected four-vertex tree or $`P_3`$ plus an isolated cubic.

For a connected tree $`C`$, its boundary is six. Its noncubic complement
$`B`$ has order at least four. It already has order at least two; orders
two and three contradict simplicity and the degree lower bound, since

```math
5|B|\le\sum_{z\in B}\deg_J(z)
=2|E(J[B])|+6\le|B|(|B|-1)+6.
```

These are the exact arbitrary-degree hypotheses used in
[Sections 2–5 of the connected-four-cubic proof](CONNECTED-FOUR-CUBIC-ELIMINATION.md#2-every-two-star-replacement-is-admissible),
as previously checked in the [six-shore application](ORIGINAL-SIX-SHORE-EXTENSION.md#3-the-connected-four-cubic-contradiction).
The budget (N15) is stronger than its required $`\mu(T)+7`$ bound.
The path returns a smaller original $`P`$ core. For the claw, the same
normalization forces the ordinary degrees to be even, and the fixed-preflow
tame theorem forces them to be four, contrary to the lower bound five.
Thus neither connected tree is possible. This last contradiction does not
use the earlier seven-label bound on the number of quartics.

For $`P_3`$ plus an isolated cubic, the [general placement lemma](PROTECTED-WIRE-NORMALIZATION.md#10-the-same-argument-excludes-eligible-path-plus-isolated-closures)
applies: three-vertex-connectivity, only cubic-star three-cuts, the stated
four- and five-cut properties, ordinary degrees at least five and the
required measure bound have all been established here. Its protected-wire
normalization returns a smaller original $`R`$ core, again impossible.

Consequently $`b=4`$ is excluded. Combining this with (N14) gives

```math
5\le b\le7,\qquad a\le1.\quad\text{(N16)}
```

This is a new deduction from the rebuilt signed incidence data, not an
inheritance of the original support bound. It does not exclude the
supported degree-two exception, improve the general closure measure
$`\mu(T)+9`$, transfer the old cubic placements or bound ordinary order.

## 10. The initial rebuilt closure must have five cubics

### The path-plus-isolated reduction allows ordinary quartics

We first extend the [general path-plus-isolated input](PROTECTED-WIRE-NORMALIZATION.md#10-the-same-argument-excludes-eligible-path-plus-isolated-closures)
to ordinary degrees at least four. Let $`J`$ be simple,
three-vertex-connected and nonflow over $`\mathbf F_3`$, with exactly
four cubics inducing $`P_3`$ plus an isolated cubic $`r`$. Assume only
cubic-star three-cuts, a quartic-singleton or adjacent-cubic-pair shore
for every four-cut, a quintic singleton for every cubic-free five-shore,
ordinary degrees at least four, and $`\mu(J)\le\mu(T)+7`$.

Write $`C`$ for the path. Its five attachments avoid $`r`$ and have at
least three distinct endpoints, by three-vertex-connectivity. Select the
fixed minority port $`i`$ and another port $`j`$ with a different endpoint.
Contract $`C`$ to a quintic $`z`$. In the result $`J_0`$, the only
three-cut is the star at $`r`$, and every four-cut is an ordinary quartic
star: all adjacent cubic pairs of $`J`$ were inside $`C`$. A four-shore
omitting $`z`$ must itself be that quartic singleton, because its
complementary singleton would have to be $`z`$, of degree five.

Split the two selected spokes to a nonloop ordinary edge $`g`$, leaving
$`z`$ cubic. For a shore $`U`$ omitting $`z`$,

```math
\delta_{K_0}(U)=\delta_{J_0}(U)
-2\,1_{\{\text{both selected endpoints lie in }U\}}.
```

No cut of size at most two is created. The old cubic star contains neither
selected endpoint, and an old quartic singleton cannot contain both distinct
endpoints. A new three-cut comes from an old five-shore containing both
endpoints. If it omitted $`r`$, its preimage would be a nonsingleton
cubic-free five-shore in $`J`$. Thus every three-cut separates $`r,z`$
and avoids $`g`$: a reduced cut has both endpoints of the new edge inside,
and the unchanged old three-cut is the star at $`r`$.

All ordinary degrees remain at least four. Marking $`r,z`$ gives
flowability by the original minimum. The missing minority-at-$`i`$
boundary type gives the same universal cubic-phase/edge relation as in
the saved construction, independently of ordinary degrees. Its measure is

```math
\mu(K_0)=\mu(J)-5\le\mu(T)+2\le\mu(H)-38.
```

The [protected-wire invariant](PROTECTED-WIRE-NORMALIZATION.md#2-localize-while-retaining-the-distinguished-edge)
explicitly starts with ordinary degrees at least four. Its two auxiliaries
are $`K_0+2rz`$ and $`K_0-g`$, of connectivity four and three.
The [even-vertex lemma](PROTECTED-WIRE-NORMALIZATION.md#6-the-even-vertex-lemma)
already removes quartics away from $`g`$, including its terminal round
obstruction. Quartic endpoints remain for the final two-quintic upgrades.
High-degree expansions strictly lower measure; only the at most two final
endpoint upgrades cost up to eight. An expansion and response cap cost at
most eleven, within the 38-unit margin. No response-cap test is needed
after the final upgrades. The actual original-minimum return satisfies

```math
\mu(R')\le\mu(K_0)+8\le\mu(J)+3
\le\mu(T)+10\le\mu(R)-17.
```

This proves the path-plus-isolated exclusion with ordinary quartics allowed.
It uses the existing normalization proof with its stated degree invariant.

### A uniform quartic count excludes four initial cubics

Suppose now that the rebuilt parameters satisfy $`a+b=6`$. The initial
tree closure $`J`$ has exactly four cubics. As in Section 9, every
nontrivial infeasible bag absorbs a tree cubic and creates none, while
two-old-vertex bags are forbidden. Thus $`J`$ itself is fully
partition-critical, connected, bridgeless and simple, with only
cubic-star three-cuts.

The added tree has $`b-2\ge3`$ vertices, so its cubics contain $`P_3`$.
The generic separator argument gives three-vertex-connectivity. The
arbitrary-degree low-cut theorem applies in the margin below; its three-
and four-cut conclusions exclude triangles and four-cycles among the
cubics. Consequently their induced graph is a connected four-vertex tree
or $`P_3`$ plus an isolated vertex.

Every other vertex has degree at least four: the old cubics of the closure
were exactly the vertices counted by $`a`$. For an old vertex $`w`$,
put $`\epsilon_w=1`$ when supported and zero otherwise. Then

```math
t_w=k_w-\epsilon_w\ge0,\qquad
\deg_J(w)=\delta_K(S_w)-t_w,\qquad
\sum_w t_w\le7-b.
```

Each old cubic consumes $`t_w\ge1`$, since its preimage cut is at least
four. Each ordinary quartic with preimage cut at least five also consumes
at least one unit. At most one other ordinary quartic has a cut-four
preimage, since every such preimage contains $`u`$. The number $`q`$ of
ordinary quartics therefore satisfies

```math
q\le1+(7-b)-a=8-(a+b)=2.\quad\text{(N17)}
```

There are at least $`b-a\ge4`$ ordinary vertices. Moreover,

```math
\mu(J)=\mu(Q_*)+3b-5\le\mu(K)+3b-11
\le\mu(T)+3b-12\le\mu(T)+6,\quad\text{(N18)}
```

because $`a+b=6`$ and $`b\ge5`$ imply $`b\le6`$.

For a connected cubic tree, the saved connected-four proof applies with
ordinary degrees at least four, at least four ordinary vertices, the
low-cut conditions and this measure. The path returns a smaller original
$`P`$ core. The claw forces every ordinary vertex to be quartic,
contradicting (N17). This substitutes the new quartic count for the old
reconstruction-specific count. For $`P_3`$ plus an isolated cubic, the
quartic-tolerant argument above supplies the original $`R`$ contradiction.
Thus $`a+b=6`$ is impossible, and

```math
a+b=7,\qquad (a,b)\in\{(0,7),(1,6)\}.\quad\text{(N19)}
```

The initial closure has five cubics. A subsequent criticalization may
still lose one and leave four; no bound on ordinary order follows.
The measure bound remains $`\mu(T)+9`$. In the $`(1,6)`$ possibility,
(N11) forces $`e=1`$, so the old cubic candidate is precisely the
exceptional supported degree-two vertex. This identifies the retained
exception without asserting a further reduction.

The [initial critical-path descent](CRITICAL-FIVE-PATH-DESCENT.md) and
[central-fusion descent](CENTRAL-SIX-SUPPORT-DESCENT.md) now exclude both
criticalization alternatives in the six-support branch. Thus the current
conclusion strengthens (N19) to $`(a,b)=(0,7)`$. The initial closure still
has five cubics, and the measure bound remains $`\mu(T)+9`$; possible
later loss of a cubic and ordinary order remain unresolved. This
continuation does not strengthen the rebuilt cut-deficit bound to seven.
For an initially critical seven-support path, the
[quartic-aware continuation](SEVEN-SUPPORT-PATH-CHOICE.md) excludes
nonsingleton cubic-free six-shores and selects a three-corner replacement
with no nonstar four-cut before normalization. That result alone does not
preserve the property through normalization or give a strict decrease.
The [subsequent single-graph argument](INITIAL-SEVEN-PATH-ELIMINATION.md)
preserves the required small-cut exclusions, removes the selected quartic,
and uses the paid measure bound to return to the original larger minimum.
It excludes the initially critical path. The
[proper-quotient argument](PROPER-SEVEN-PATH-ELIMINATION.md) now excludes
the remaining alternatives and therefore any strict normalized entry
under these fixed minima. This does not prove that an arbitrary original
three-corner core supplies such an entry; the initially critical original
five-cubic closure and the earlier conditional gates remain outside this
conclusion. No ordinary-order bound follows.

## Written-proof review

The coordinating reviewer and independent five-flow reviewer read and
passed the complete actual Sections 1–6 draft, then separately read and
passed the signed-incidence and closure supplement in Sections 7–8.
Both also read the separate four-support exclusion and its exact saved
separator, low-cut and arbitrary-degree elimination dependencies.
They then independently read the quartic-tolerant protected-wire input
and uniform initial-four-cubic exclusion, including the actual saved
degree invariant, cap budgets and quartic count.
They checked the completed nested splitting, response restoration,
same-boundary transfers, arbitrary partition bags, exact capacity and
deficit bounds, and the changed closure hypotheses. Both reviewers then
read and passed the complete integrated proof, the added Sections 9–10,
the updated summary and dependency navigation in the actual saved files.
This is a written partial reduction, with
no numerical experiment, formal proof or global order theorem claimed.
