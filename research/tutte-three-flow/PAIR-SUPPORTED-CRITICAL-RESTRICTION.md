# Pair-supported induced restriction and full boundary criticality

**Reviewed partial research, December 1, 2026.** The common private-pool support is spanning and bridgeless, has only singleton two-edge cuts, and has no adjacent nonpole degree-two vertices. Removing those vertices simultaneously leaves an actual connected induced graph with an absent pushed boundary, the same two pole errors and retained private witnesses.

Adding one literal response for every vertex pair strengthens this reduction: full vertex-identification criticality survives every induced restriction. The adjacent-pair response must be the private witness filled with its old reference current; only one actual sign is required for a nonadjacent pair. Every omitted physical edge keeps its fixed old current, including unused edges between deleted vertices.

The original seven-owner degree pattern and the weak-set minimum do not pass to the smaller graph. A two-vertex single-edge terminal source is legitimate, and the remaining higher-degree support has no proved uniform order bound.

Use the complete [anchored private and pair-response proof](ANCHORED-PRIVATE-PAIR-RESPONSES.md), its actual conditional Gamma source and the original [orientation/owner conventions](UNIT-DEFECT-BOUNDARY-BISECTION.md#1-exact-orientation-demands-and-a-weak-witness). Sections 1–8 retain the edge-only CS/CR support. Sections 9–14 use the enlarged PE support and prove the stronger criticality conclusion for that new choice. The PE family keeps AP's private witnesses fixed; it does not assume the pairwise atomicity of CP's independently optimized pair family.

The [reanchored three-cut continuation](THREE-CUT-CRITICAL-RESTRICTION.md#10-the-reusable-source-and-the-fixed-exterior-constraint) changes the actual reference while shrinking its common support. It then removes every degree-two vertex and nontrivial three-edge support cut, retaining full pushed-boundary criticality and literal exterior currents. The terminal support and physical graph are essentially four-edge-connected, or the two-vertex exception; the reference may change, and no order bound or preservation of the old weak minimum is claimed.

## 1. The edge-private source and one-mark repair

Use the exact AP source:
actual simple seven-owner $`\Gamma`$, absent $`\beta`$, and its fixed weak A,D,p,q.
All physical edges are oriented as D. The AP private witnesses satisfy

```math
\begin{gathered}\psi_f=\mathbf1+x_f-e_f,\quad x_f=\mathbf1_{F_f},\quad x_f(f)=0,\\Bx_f=a_f-a_*,\qquad a_*=e_q-e_p.\end{gathered}\tag{CS1}
```

Keep every original physical edge and its owner data. Let U be the
spanning subgraph whose edges are the UNION of the physical $`F_f`$ for
all original physical private indices f. Pair-response pools from CP
are NOT included in this definition. The conclusions concern U, not
an admissible replacement of $`\Gamma`$ and not a graph-order bound.

We use one fact that does not require any optimization: for distinct
private indices f,g, a binary null subset of $`\psi_f-\psi_g`$ containing
exactly one of f,g would copy to the missing nowhere-zero $`\beta`$-flow.
In particular if their entire difference vanishes on a physical cut
and f,g are strictly on opposite shores, restricting the difference
to either shore gives such a forbidden subset. This retains the actual
coefficients of the difference, including its signs.                  CS2

## 2. Spanning connectivity and bridges

The graph U is connected. Project the CS1 incidence equations onto
its component quotient. Every $`Bx_f`$ projects to zero, so all projected
physical columns $`a_f`$ equal the projected $`a_*`$. If U has an edge f, its
projected column is zero; therefore all projected physical columns
are zero. Since $`\Gamma`$ is connected, there is just one U component.
If U has no edge, CS1 would say that every original oriented incidence
column equals $`a_*`$ in $`\mathbb F_3^V`$. Simplicity would then allow at most one
physical edge, contrary to the actual source. Thus this case does not
occur.                                                            CS3

For a vertex shore T write t=$`a_*(T)`$, and for each physical crossing
edge a write $`\sigma_a=a_a(T)`$ in {1,-1}. Summing CS1 on T gives

```math
\sum_{a\in\delta_U(T)}\sigma_a x_f(a)=a_f(T)-t.\tag{CS4}
```

Unused original crossing edges still matter through the right side
when one of them is the private index f. They have not been deleted.

Suppose U has a bridge e. Take one component T of U-e, and put
$`\sigma=\sigma_e`$. For private index f=e, $`x_e(e)`$=0, so CS4 gives t=$`\sigma`$.
For any physical edge f internal to either shore, CS4 would require
$`\sigma x_f(e)=-\sigma`$, impossible for $`x_f(e)`$ in {0,1}. But the two
bridge shores are U-connected; since the source has at least three
vertices, one contains an internal U edge, hence an internal physical
edge. This contradiction proves that U has no bridge.                 CS5

## 3. Two used cut edges determine every internal response

Suppose $`\delta_U(T)=\{e_1,e_2\}`$. Put $`\sigma_i=a_{e_i}(T)`$. The private
indices $`e_1`$,$`e_2`$ force

```math
\sigma_1-t\in\{0,\sigma_2\},\qquad\sigma_2-t\in\{0,\sigma_1\}.\tag{CS6}
```

For an INTERNAL private index f, its trace $`(x_f(e_1),x_f(e_2))`$ solves

```math
\sigma_1x_f(e_1)+\sigma_2x_f(e_2)=-t.
```

The CS6 restrictions make this binary solution UNIQUE. Explicitly:

* If $`\sigma_1=\sigma_2=\sigma`$, then t=0 or $`\sigma`$. The internal trace is
  respectively (0,0) or (1,1).
* If $`\sigma_1=\sigma`$ and $`\sigma_2=-\sigma`$, then t=$`\sigma`$ or -$`\sigma`$. The
  internal trace is respectively (0,1) or (1,0).

These exhaust $`\mathbb F_3`$; in particular an opposed two-edge cut cannot have
both old poles on the same shore. No orientation or integer boundary
of an unused physical edge is silently changed.                       CS7

If both shores have at least two vertices, each is U-connected:
otherwise two of its U components would each have boundary at least
two by CS5, contradicting the total cut size two. Hence choose one
internal physical private index f in T and another g in its complement.
By CS7 their x traces agree on the two U cut edges. On every OTHER
physical crossing edge both x traces are zero by definition of U;
f and g are internal, so $`\psi_f`$ and $`\psi_g`$ agree there as well. Their
difference is therefore zero on the ENTIRE physical $`\Gamma`$ cut.
Its restriction to T is a nonzero binary null subset containing f
but not g, forbidden by CS2. Consequently

```math
\text{Every two-edge cut of }U\text{ isolates a single vertex.}\tag{CS8}
```

This is a uniform all-shores conclusion from the common private
family. It is stronger than independent connectivity of the pools.
It does not assert that U inherits the original $`\Gamma`$ cut values.

## 4. No chains of nonpole degree-two support vertices

Let

```math
L=\{v\notin\{p,q\}:\deg_U(v)=2\},\qquad H=V(\Gamma)\setminus L.
```

Here an element of L may be a charged owner; the word degree always
refers to U unless $`\Gamma`$ is explicitly indicated. Since $`t=a_*(\{v\})=0`$,
CS7 shows that the two U edges at v are co-oriented in D. For every
private index f NOT incident to v, the unique internal trace in CS7
is (0,0). Thus each of these two rows of the binary matrix X has
support only among physical private indices incident to v.           CS9

Suppose vw is a U edge with v,w in L. Its matrix row is then supported
in $`\delta_\Gamma(v)\cap\delta_\Gamma(w)`$, which equals {vw} by
simplicity. The diagonal entry $`x_{vw}(vw)`$ is zero, so the row is
identically zero. This contradicts vw belonging to U. Therefore

```math
L\text{ is independent in }U.\tag{CS10}
```

All unused incidences at v remain explicit: an ordinary L vertex
has three edges in $`E(\Gamma)\setminus E(U)`$, and an owner in L has two.
Those edges may join two L vertices; CS10 concerns U only. Such
physical edges and their private witness columns cannot be discarded.

Every nonpole H vertex has U degree at least three; p,q have degree
at least two and are kept regardless. If $`h=|H|`$, $`\ell=|L|`$, and $`o_H`$ is
the number of the seven degree-four owners lying in H, then

```math
2\ell=e_U(L,H)\le\sum_{v\in H}\deg_\Gamma(v)=5h-o_H,\qquad n\le\frac{7h-o_H}{2}.\tag{CS11}
```

This is only a linear comparison with the still-unbounded retained
support, not an upper bound on n or h.

One may RECORD each length-two U path through L as a labelled edge
between its distinct H endpoints. Parallel recorded edges are allowed,
and p,q remain explicit. CS8 implies that a two-edge cut of this
recorded multigraph can only isolate p or q when that pole has U
degree two. Its other vertices have degree between three and five.
This records a physical support torso; it is NOT a graph replacement
for the original boundary problem. In particular every original edge
outside U and every original incidence at a suppressed L vertex must
still be carried as attachment data.                               CS12

The obstruction left by CS8--CS12 is a possibly arbitrarily large
high-degree support together with its unused physical edges. The
common family has ruled out bridges, nontrivial two-edge cuts and
unbounded degree-two chains in U. It has not supplied a dense single
null-free pool or a simultaneous whole-terminal selection.

## 5. The edge-only induced source

Use the preceding AP and CS arguments. Write G for the actual current simple graph, D for its
fixed unit-current reference, $`\beta`$ for its absent boundary, and keep
$`p\ne q`$ with $`B\mathbf1=\beta+a_*`$, $`a_*=e_q-e_p`$. Initially these are $`\Gamma`$ and its
seven-owner data. After a restriction, $`\beta`$ and vertex degrees are NOT
assumed to retain that original pattern.

The input invariant is: every physical edge f has a $`\beta`$-private
witness $`\psi_f=\mathbf1+x_f-e_f`$; $`Bx_f=a_f-a_*`$; all reference differences in
AP's formal-edge model and all private pair differences are binary-
indecomposable. No full boundary criticality of a restricted graph is
required. Let $`U=\bigcup_f F_f`$. When $`|V(G)|\ge3`$, CS1--10 apply to these
inputs: U is spanning connected and bridgeless, its two-edge cuts are
singleton cuts, and $`L=\{v\notin\{p,q\}:\deg_U(v)=2\}`$ is independent in U.
Put $`H=V(G)\setminus L`$.                                             CR1

## 6. The high part is physically connected

Take v in L, with its distinct U neighbours s,t in H and U edges
 a=vs, b=vt. For any other w in L neither private index a nor b is
incident to w: the other endpoints lie in H. CS9 makes both witnesses
equal D on all U edges at w, while unused edges already have that
same equality. At v, both witnesses agree with D on every edge except
a,b; these are both nonzero coordinates of $`\psi_a-\psi_b`$, one because
it is a's private zero, the other because it is b's private zero.
Consequently the support of this difference is contained in the
PHYSICAL $`U[H\cup\{v\}]`$, and has degree two at v.                  CR2

An atomic nonzero circulation has connected bridgeless support: a
component is a binary null subset, and summing divergence across a
bridge contradicts its nonzero value. A degree-two vertex of such a
support is not a cut vertex, since otherwise one of its two incident
edges would be a bridge. Deleting v therefore leaves a physical s--t
path entirely in U[H]. Every two-edge U path through L can be replaced
for connectivity by this actual high-part path. Since U is connected
and L is independent, it follows that

```math
U[H]\text{ is connected.}\tag{CR3}
```

The replacement in this sentence proves connectivity only. It does
not replace any edge in a simultaneous packet or discard an incidence.
In particular $`|H|\ge2`$ because p,q remain, and G[H] has a physical edge.

## 7. An absent pushed boundary with the same actual witnesses

For every private index f in E(G[H]), no vertex of L is incident to f.
CS9 therefore gives $`x_f`$=0 on all U edges touching L; all other edges
outside G[H] are unused and also have $`x_f`$=0. Thus $`\psi_f`$ equals D on
EVERY original edge outside G[H], including unused L--L edges.       CR4

Let $`b_{\rm out}`$ be the divergence on H of the fixed D currents on physical
edges outside G[H]. Define

```math
\beta_H=\beta|_H-b_{\rm out}.\tag{CR5}
```

This boundary is balanced. Indeed p,q are not in L, so the divergence
of all fixed outside currents at L equals $`\beta|_L`$. The total divergence
of those currents is zero, hence $`\sum_H b_{\rm out}=-\sum_L\beta`$.
A nowhere-zero $`\beta_H`$ assignment on G[H], combined with D on EVERY
outside edge, would give a nowhere-zero $`\beta`$ assignment on G. Hence
$`\beta_H`$ is absent. Each restricted $`\psi_f`$ is a $`\beta_H`$-private witness
with its only zero f. The reference restricted orientation satisfies

```math
B_H\mathbf1=\beta_H+a_*|_H.\tag{CR6}
```

with exactly the same two poles and formal reference edge.

Because CR4 makes all outside coordinates equal, the original atomic
reference difference for f is wholly supported in G[H] plus the formal
edge, and every mutual private difference for f,g in E(G[H]) is wholly
supported in G[H]. Binary indecomposability is therefore retained
literally, not restored by a new optimization. The input invariant
of CR1 holds on the induced physical graph G[H].                   CR7

## 8. Reiteration, terminal case and precise scope

Repeat CR1--7 whenever the current graph has at least three vertices
and its set L is nonempty. Each step removes vertices, so termination
is finite. Graphs remain simple and physical induced subgraphs; the
poles remain distinct. Every retained private witness fixes D on all
edges outside the final induced graph. At each stage use the union of
pools indexed by edges STILL IN that graph, not the old larger union.
The pushed boundary can acquire arbitrarily many nonzero entries.
The edge-only argument does not assert inheritance of either the
seven-owner pattern or full vertex-identification criticality.                                                    CR8

If a stage has exactly two vertices, they are p,q. Connectedness and
simplicity give exactly one physical edge. Its private witness is zero,
so its pushed boundary is zero. This is a legitimate terminal comparison
source, not a contradiction. It must not be fed into CS's bridge argument,
which explicitly assumes at least three vertices. If a stage has at
least three vertices and L is empty, its collective U has degree at
least three at every nonpole and at least two at p,q, with CS's same
essential three-edge-connectivity. No bound on its order follows.  CR9

One useful first-stage degree ledger is slightly sharper than CS11.
If $`h=|H|\ge3`$, reapplying CS to the retained family gives a spanning
bridgeless support inside U[H]; hence $`e_U(H)\ge h`$. With $`\ell=|L|`$ and
original owner count $`o_H`$ this yields

```math
2\ell+2h\le\sum_{v\in H}\deg_\Gamma(v)=5h-o_H,\qquad n\le\frac{5h-o_H}{2}.\tag{CR10}
```

When h=2 use $`e_U(H)=1`$ instead, giving $`n\le(5h+2-o_H)/2`$.
This is still a relative size inequality, not a bound on h.

The exact new reduction is an induced, fixed-exterior private response
source with retained atomic certificates. Its unresolved price is the
new pushed boundary and the original outside attachments. There is no
claim that an arbitrary flow or seven-owner response of a formal torso
can be lifted, or that this recursive process forces a small final graph.

## 9. The pair-enlarged source and its literal sign choices

The reusable input is a connected simple graph G, distinct poles p,q,
an absent boundary $`\beta`$ over $`\mathbb F_3`$, and unit currents in a fixed orientation
with $`B\mathbf1=\beta+a_*`$, $`a_*=e_q-e_p`$. Every physical edge f has a private witness
$`\psi_f=\mathbf1+x_f-e_f`$ with $`x_f`$ binary and $`x_f(f)`$=0. For every nonadjacent pair
{u,v} there is a nowhere-zero response $`\eta_{uv}`$ of boundary $`\beta+\kappa_{uv}`$,
where $`\kappa_{uv}`$ is ONE of $`e_u-e_v`$ and $`e_v-e_u`$. Write $`\eta_{uv}=\mathbf1+y_{uv}`$,
where $`y_{uv}`$ is binary. Initially this data follows from the actual full
vertex-identification criticality. The AP private family can be retained
unchanged, including all its binary-indecomposable differences.       PE1

## 10. Literal pair choices and the enlarged physical support

For every ADJACENT pair {u,v} with physical edge f, choose the tied
response

```math
\eta_{uv}=\psi_f+e_f=\mathbf1+x_f,\qquad\kappa_{uv}=a_f.
```

Thus its current on its own physical edge f is exactly 1, and its flip
pool is $`x_f`$ with ZERO f-coordinate. This particular choice is essential
below. There is no independent optimization of adjacent-pair responses.
For a nonadjacent pair, identify the two vertices in the actual critical
graph and lift its nowhere-zero quotient flow. All physical edges remain,
including independently labelled parallel edges in the quotient. The
residual after separation is $`t(e_u-e_v)`$. It cannot have t=0, since $`\beta`$
is absent; choose $`\kappa_{uv}`$ to equal that nonzero residual. Therefore

```math
Bx_f=a_f-a_*,\qquad By_{uv}=\kappa_{uv}-a_*.\tag{PE2}
```

for all physical private indices and all pair labels. In the adjacent
case $`y_{uv}=x_f`$. The construction needs no criticality of AP's formal-edge
comparison graph and no guarantee of the other nonadjacent sign.

Let U be the union of the supports of all $`x_f`$ AND all $`y_{uv}`$. It is a
spanning physical subgraph. Every edge outside U retains current 1 in
every pair response and in every private witness except its own zero.
No such edge is discarded from G or from any boundary equation.       PE3

## 11. The common-support cut proof still applies

Assume $`|V(G)|\ge3`$. Project the private equations in PE2 to the component
quotient of U. All projected $`a_f`$ equal the projected $`a_*`$. If U contains
any edge f, that projected $`a_f`$ is zero, so all original edges have
zero projected incidence. Connectedness of G gives connected U. If U
is empty, every $`a_f`$ equals $`a_*`$; simplicity and connectedness would give
only the single edge between p and q, contrary to the vertex count.
Thus U is connected and spanning.

For a shore T write t=$`a_*(T)`$, and $`\sigma_a=a_a(T)`$ on each physical
crossing edge. The complete private cut equation is

```math
\sum_{a\in\delta_U(T)}\sigma_a x_f(a)=a_f(T)-t.\tag{PE4}
```

If $`\delta_U(T)=\{e\}`$, the private index e and its zero diagonal give
 t=$`\sigma_e`$. An internal physical private index f would then require
 $`x_f(e)`$=-1, impossible for a binary coordinate. Such an internal edge
exists because the two U-bridge shores are connected and there are at
least three vertices. Hence U is bridgeless.

If $`\delta_U(T)=\{e_1,e_2\}`$, the private indices $`e_1`$,$`e_2`$ constrain t as in
CS6--7. For an internal private index its two-edge trace is UNIQUE:
with equal signs $`\sigma`$,$`\sigma`$ it is 00 when t=0 and 11 when t=$`\sigma`$;
with opposite signs $`\sigma`$,-$`\sigma`$ it is 01 when t=$`\sigma`$ and 10 when
 t=-$`\sigma`$. There are no other allowed t values. If both shores have
at least two vertices, choose an internal private index on each shore.
Their witnesses agree on this unique trace and on EVERY unused physical
crossing edge. Copying one witness on one shore repairs the other's
private zero without introducing another zero, contradicting the absent
$`\beta`$. The two shores are connected because U is bridgeless. Thus every
two-edge cut of U isolates a vertex. These arguments use the private
rows only, so the added pair pools cause no missing cut case.          PE5

## 12. Degree-two rows force simultaneous exterior agreement

Let $`L=\{v\notin\{p,q\}:\deg_U(v)=2\}`$, and $`H=V(G)\setminus L`$. At v in L,
t=0 in PE4. The opposite-sign two-edge case in PE5 is impossible, so
both U incidences at v have the SAME D sign. For a private index f not
incident to v, the right side of its row equation is zero; the two
binary coordinates must both be zero. For a pair label {s,t} not
containing v, the pair equation in PE2 likewise has zero right side
and both coordinates vanish. This proves

```math
\begin{aligned}x_f|_{\delta_U(v)}&=0&&\text{if }f\text{ is not incident to }v,\\y_{st}|_{\delta_U(v)}&=0&&\text{if }v\notin\{s,t\}.\end{aligned}\tag{PE6}
```

Suppose a physical U edge e=vw joins two vertices of L. Its private
row can be nonzero only for indices incident to BOTH v and w. By
simplicity the only such index is e itself, whose diagonal is zero.
Its pair row can be nonzero only for the pair label {v,w}; but this is
an adjacent pair, with the tied pool $`y_{vw}=x_e`$ and again zero at e.
Thus every pool vanishes on e, contradicting e in U. Consequently

```math
L\text{ is independent in }U.\tag{PE7}
```

Unused physical L--L edges are allowed and remain present. For any
retained private index f in E(G[H]), PE6 makes $`x_f`$ vanish on ALL used
edges touching L; unused edges already have zero flip coordinates.
For any pair label with both endpoints in H, the same conclusion
holds for $`y_{uv}`$. Hence EVERY retained witness and pair response equals
the literal D current 1 on EVERY edge outside G[H], including unused
L--L edges and all H--L incidences.                                PE8

## 13. Actual connectivity and full criticality of the restriction

For v in L write its two U edges as a=vs,b=vt, with s,t in H by PE7.
The circulation $`\psi_a-\psi_b`$ is nonzero on both a,b. It vanishes on all
unused edges and at every other L vertex by PE6. Thus its support lies
in the actual $`U[H\cup\{v\}]`$, with degree two at v. Every nonzero
circulation has bridgeless support. A support cycle through a therefore
uses b and gives an s--t path inside U[H]. This argument does not require
all support components to coincide. Replacing the old two-edge segments
through L by these actual high-part paths proves U[H] connected. No
simultaneous flow replacement or edge suppression is being made.       PE9

Let $`b_{\rm out}`$ be the divergence on H of the fixed D currents on all omitted
physical edges, and put $`\beta_H=\beta|_H-b_{\rm out}`$. As in CR5--6, $`\beta_H`$ is
balanced: D has the old boundary $`\beta`$ at all deleted vertices because
p,q remain in H. A nowhere-zero $`\beta_H`$ assignment on G[H] would extend
by D on every omitted edge to the forbidden $`\beta`$ assignment. The
restricted private witnesses are actual $`\beta_H`$-private witnesses and

```math
B_H\mathbf1=\beta_H+a_*|_H.\tag{PE10}
```

For a nonadjacent retained pair {u,v}, PE8 restricts its actual response
to a nowhere-zero current assignment on G[H] with boundary
 $`\beta_H+\kappa_{uv}`$. Identifying u and v annihilates $`\kappa_{uv}`$, producing
a nowhere-zero flow on that literal quotient with pushed boundary.
For an adjacent retained pair f, restriction of $`\psi_f`$ and deletion of
its only zero f gives the quotient flow; simplicity makes f the only
internal edge of this two-vertex bag. Thus EVERY two-vertex
identification quotient of G[H] is flowable.

Every proper vertex-identification partition can be obtained by first
merging some pair and then merging further vertices. Pushing a flow
through those subsequent identifications retains all nonloop physical
edges and their nonzero currents; deleted internal edges contribute
zero to each bag's total boundary. Hence

```math
G[H]\text{ is fully vertex-identification-critical for }\beta_H.\tag{PE11}
```

This is actual criticality of the pushed boundary on an induced graph.
It is not criticality for the original seven-owner boundary restricted
without the $`b_{\rm out}`$ correction. The old owner support and weak-set
optimization order have not been transferred.

## 14. Iteration, preserved certificates and remaining core

Retain every remaining private index and every pair label with both
endpoints in H. Equations PE2 and all tied adjacent-pair choices remain
literal after restriction, since G[H] is induced. The AP atomic reference
and private-pair differences are also retained: PE8 makes all omitted
coordinates identical, so their whole old supports are inside H (plus
the fixed formal reference edge). No new family optimization is needed.
Recompute U using precisely these remaining private AND pair responses,
and repeat when its set L is nonempty. This decreases the number of
vertices and preserves the complete reusable input, including full
criticality, the fixed reference, p,q and every fixed-exterior current.
Original simplicity, maximum degree and girth pass to induced graphs;
the original owner degree pattern and weak minimum do not.            PE12

If only two vertices remain, they are p,q and there is one physical
edge. Its private witness is zero, so the pushed boundary is zero.
Its identification quotient is the one-vertex empty graph and is
flowable. This is a legitimate critical terminal source, not a
contradiction or a case for the at-least-three-vertex bridge proof.
Otherwise the terminal common support has degree at least three at
every nonpole and at least two at the poles, and all its two-edge cuts
are singleton cuts. The first-stage CR10 ledger applies unchanged to
this enlarged U: for $`h=|H|\ge3`$, $`n\le(5h-o_H)/2`$; for h=2 use
 $`n\le(5h+2-o_H)/2`$. It remains a relative bound, not a uniform bound on h.

The new conclusion is a recursive induced full-critical response
source. It retains all actual nonadjacent-pair signs and quotient
edges, rather than treating a formal torso as equivalent. No useful
pool-density, terminal-selection or original-order bound is claimed.  PE13

## Written-proof review and remaining scope

The author derived and read all CS1–12, CR1–10 and PE1–13 arguments in full. The coordinating reviewer and the five-flow reviewer each completed full actual CS and CR reads against the AP/private-response and physical source equations. Both reviewers also completed full actual PE1–13 reads, including the tied adjacent-pair choice, all omitted-edge agreements and full identification-criticality inheritance. The author, coordinating reviewer and five-flow reviewer each completed the full saved proof read; both independent reviewers also read the complete navigation diff and passed the exact integrated package. The held source hashes are CS `de36986de8bfb6362eee1b084722eff161c4d283f09f696304cad9119e6c8cde`, CR `aaf1c2100da66c0fefab8c0e2229c0b49e6a73791f202c21091fd94751eeba97`, and PE `44577a5023836ee2b762a8aa753a88677d87cee7b1fe10895dbb426ebcd30f89`.

All physical attachments and pushed boundaries are retained. The first-stage owner ledger is stated only for the original degree-five/degree-four source; it is not reasserted at later stages with a spread boundary. No numerical proof, graph replacement preserving the old weak minimum, dense-pool existence or original graph-order bound is claimed.
