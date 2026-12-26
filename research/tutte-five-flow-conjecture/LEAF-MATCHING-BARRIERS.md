# Matching barriers retain the omitted saturated boundary

**Partial research (2026-11-30).** In the flexible-leaf projection, a
physical connector belongs to a perfect matching exactly when it lies on
an undirected connector cycle. A forbidden connector has a tight Tutte
barrier. Its degree sum forces a projected cut of size at most two, and
an exact lift records every additional saturated edge in the original
graph. **The omitted boundary is not bounded, and neither a legal packet
nor a finite core follows.** Pole-free connector paths remain a separate
alternative.

Use the [joint allocation minimum](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum)
and the [flexible-leaf certificate](FLEXIBLE-LEAF-PACKET-CERTIFICATE.md).
The original graph $`G`$ is the saved simple cubic minimum counterexample;
$`p,q`$ are its correction poles. Its flexible graph $`F`$ is a forest,
with ordinary degrees one or two. All other physical edges are saturated.
Let $`\mathcal P`$ consist of the components of $`F`$ containing neither
pole. Each is a path with at least two vertices. Let $`Z`$ be their leaves.
All vertices of $`Z`$ are ordinary.

## 1. The projection retains distinct edge objects

Define a loopless multigraph $`K`$ on $`Z`$. For every
$`P\in\mathcal P`$, introduce an **artificial edge** $`m_P`$
joining its two leaves. These edges form a perfect matching $`M_0`$.
Also retain every **physical saturated edge** whose endpoints both lie
in $`Z`$; call their set $`E_{\rm leaf}`$. Artificial and physical
edges remain distinct objects even when they have the same endpoints.

Each leaf has exactly two saturated incidences in $`G`$, of which zero,
one or two survive in $`E_{\rm leaf}`$. Consequently
```math
 M_0\text{ is a perfect matching of }K,
 \qquad \Delta(K)\le3. \tag{LM1}
```
An artificial edge records the whole old flexible path. It is not a
freely traversable directed edge. No $`D_+`$ path through it is asserted.

## 2. Allowed matching edges are precisely connector cycles

For a physical edge $`e\in E_{\rm leaf}`$, the following are equivalent:

1. Some perfect matching of $`K`$ contains $`e`$.
2. Some $`M_0`$-alternating cycle of $`K`$ contains $`e`$.
3. There is a matching $`N_0\subseteq E_{\rm leaf}`$ such that
   $`F\cup N_0`$ has a pole-free cycle component containing $`e`$.

These equivalences will be denoted by LM2. For the first implication,
$`e`$ is not an $`M_0`$ edge object, so its component in the symmetric
difference of the two perfect matchings is an alternating cycle. Toggling
an alternating cycle proves the reverse implication.

For the second-to-third implication, retain the physical edges of the
alternating cycle as $`N_0`$, and replace every artificial edge by its
whole original path. Distinct flexible paths are vertex-disjoint, and
each used leaf has one $`N_0`$ edge, so the lift is a cycle component.
A two-edge cycle formed by parallel objects in $`K`$ is retained: it
lifts to the whole flexible path and its physical saturated closing
edge, a genuine cycle in $`G`$. In the original simple graph, a
two-vertex flexible path cannot have that extra physical parallel edge,
but a longer path can.

Conversely, a cycle component of $`F\cup N_0`$ contains every flexible
path that it meets: every vertex has degree two there, so both leaves
of each such path have a connector. Replace the whole paths by their
artificial edges to obtain an alternating cycle. This proves LM2.

These are undirected equivalences. They do not choose a flexible-loss
set $`L`$, supply the other traversals, or make $`N_0`$ part of a
legal $`D_+`$ packet. A formal directed two-cycle using one physical
edge twice is not the two-edge-object cycle just discussed.

## 3. The open-path alternative remains

Suppose a legal packet crosses the negative interface $`J_A`$ and
satisfies the graphic-closure certificate. Its crossing of an old
negative shore includes an $`N`$ edge in $`J_A`$. Every ordinary
endpoint of $`N`$ is an old flexible leaf. If the component of
$`B=F\cup N`$ containing that edge has no pole, LC4 makes it either
a path with no $`L`$ edge or a cycle with at most one $`L`$ edge.
In the latter case the interface edge is allowed in $`K`$ by LM2.
Therefore
```math
 \begin{gathered}
 \text{no edge of }J_A\cap E_{\rm leaf}\text{ is allowed in }K
 \\\Longrightarrow\quad
 \text{every interface }N\text{ edge lies in a pole-free }B\text{ path}
 \text{ with no }L\text{ edge, or in a pole component.}
 \end{gathered}
 \tag{LM3}
```
Only the pole components number at most two. The number of pole-free
path components is not bounded. The actual directed packet need not
itself visit a pole: an unchanged flexible connection can place its
$`B`$ component there. No component-order bound follows.

When an allowed edge is in $`J_A`$, its lifted connector cycle contains
odd flexible paths of both leaf colours by LC7. That parity condition
alone neither makes an edge allowed nor completes a directed packet.

## 4. A tight Tutte barrier for each forbidden edge

The classical input is the Tutte--Berge formula. The actual primary
source read is Lex Schrijver's author-hosted
[*Tutte-Berge implies Gallai implies Mader*](https://homepages.cwi.nl/~lex/files/mader_gallai_tutteb.pdf),
Theorem 1 and its proof, page 1. In equivalent notation it states
```math
 |V(H)|-2\nu(H)=\max_{X\subseteq V(H)}\bigl(o(H-X)-|X|\bigr),
```
where $`\nu`$ is maximum matching cardinality and $`o`$ counts odd
components. Parallel edges may be suppressed for this theorem: matching
cardinality and component parity do not change. This is a classical
dependency, not a new matching theorem.

Let a physical edge $`e=uv`$ of $`K`$ be forbidden from every perfect
matching. Its endpoints belong to different $`M_0`$ pairs; otherwise
it could replace their artificial matching edge. Set $`H=K-\{u,v\}`$.
The restriction of $`M_0`$ exposes just their two distinct former mates,
so
```math
 \nu(H)\ge\frac{|V(H)|-2}{2}.
```
A perfect matching of $`H`$ together with $`e`$ would make $`e`$
allowed, so equality holds. Tutte--Berge supplies $`X\subseteq V(H)`$
with $`o(H-X)=|X|+2`$. For $`T=X\cup\{u,v\}`$ this gives
```math
                  u,v\in T,\qquad o(K-T)=|T|. \tag{LM4}
```
Conversely, every odd component of $`K-T`$ needs a distinct matching
edge to $`T`$. If there are $`|T|`$ such components, a perfect
matching cannot spend two vertices of $`T`$ on $`uv`$. Hence
```math
 e=uv\text{ is forbidden}
 \quad\Longleftrightarrow\quad
 \text{some tight Tutte barrier }T\text{ contains }u,v. \tag{LM5}
```

Applying equality in this counting argument to $`M_0`$ gives an exact
owner pattern. Each vertex of $`T`$ is paired to a different odd
component of $`K-T`$, and each odd component has exactly one such
artificial boundary edge. There is no $`M_0`$ edge internal to $`T`$
or from $`T`$ to an even component. Every other $`M_0`$ edge stays
within one component of $`K-T`$. In particular, $`T`$ contains at
most one leaf of each original flexible path.

The barrier may depend on $`e`$. Nothing here bounds its order or
puts it near a correction pole.

## 5. All omitted incidences remain boundary data

Let $`E_{\rm omitted}`$ contain every original saturated edge not
in $`E_{\rm leaf}`$, with its actual endpoints. This retains edges
at flexible internal vertices, connections to components containing
poles, and leaf edges whose other endpoint is outside $`Z`$.

For any collection $`\mathcal A\subseteq\mathcal P`$, put
$`U=\bigcup_{P\in\mathcal A}V(P)`$ and $`Z_{\mathcal A}=U\cap Z`$.
Since $`U`$ is a union of whole flexible components,
```math
 \delta_G(U)
  =\delta_{(Z,E_{\rm leaf})}(Z_{\mathcal A})
       \mathbin{\dot\cup}\delta_{(V(G),E_{\rm omitted})}(U).
 \tag{LM6}
```
The second term is actual boundary, not slack that may be dropped.
The original cyclic-cut hypothesis does not give the same cut bounds
in $`K`$. A barrier can also cut artificial matching pairs, so its
component shores require the more precise lift below.

## 6. The exact deficit sum at a tight barrier

For $`z\in Z`$, set $`d(z)=3-\deg_K(z)`$ and
$`d(T)=\sum_{z\in T}d(z)`$. This counts exactly the saturated
incidences at those leaves omitted from $`K`$.
Let $`\mathcal O`$ be the odd components of $`K-T`$, let $`O`$
be their union, and let $`E`$ be the union of its even components.
Write $`e_{\rm ph}(T)`$ for the number of physical edges internal
to $`T`$ and use analogous notation between disjoint sets.
The $`M_0`$ equality pattern gives
```math
 e_{\rm ph}(T,O)
   =2|T|-d(T)-2e_{\rm ph}(T)-e_{\rm ph}(T,E).
```
Each odd component contributes one artificial boundary edge. Since
$`|\mathcal O|=|T|`$, the exact degree sum is
```math
 \sum_{Q\in\mathcal O}\bigl(3-|\delta_K(Q)|\bigr)
       =d(T)+2e_{\rm ph}(T)+e_{\rm ph}(T,E). \tag{LB1}
```
All edges are counted with multiplicity. If a forbidden physical edge
$`uv`$ lies inside $`T`$, the right-hand side is at least two.
Some odd component therefore satisfies
```math
                         |\delta_K(Q)|\le2. \tag{LB2}
```
This is a small cut in the projection, not yet in the original graph.

## 7. A literal original-graph lift of the deficient component

Fix such an odd $`Q`$. Its unique artificial boundary edge represents
one original flexible path $`P`$, whose leaf $`r`$ is in $`Q`$
and whose other leaf $`t`$ is in $`T`$. Every other artificial edge
incident with $`Q`$ has both ends in $`Q`$.

Choose any physical edge $`f`$ of $`P`$. Let $`U_f`$ contain all
vertices of every flexible path whose two leaves lie in $`Q`$, together
with the component of $`P-f`$ containing $`r`$. This is a literal
original-vertex set, containing $`r`$ and omitting $`t`$. Its leaf set
is exactly $`Q`$, and its flexible boundary is the single edge $`f`$.
Retained physical edges cross precisely when their $`K`$ endpoints
lie on opposite sides of $`Q`$. Thus
```math
 |\delta_G(U_f)|=|\delta_K(Q)|
                   +|\delta_{(V(G),E_{\rm omitted})}(U_f)|.
 \tag{LB3}
```
The artificial boundary object is replaced by $`f`$. It is not counted
as another physical connector. Internal flexible vertices, completed
paths and connections to pole components all remain in the second term
whenever their actual endpoints straddle $`U_f`$.

Original three-edge-connectivity makes the omitted-edge term at least
$`3-|\delta_K(Q)|\ge1`$. If **both shores of this particular
$`U_f`$ are cyclic**, the cyclic-six hypothesis improves this to
$`6-|\delta_K(Q)|\ge4`$. This stronger conclusion is not asserted
for a tree shore. Both are lower bounds on the omitted boundary;
no upper bound or confinement to poles has been proved.

The remaining tasks are to control that boundary and the pole-free
no-loss path alternative, and to complete any useful connector matching
to a legal $`D_+`$ packet with the required flexible-loss constraints.
No such completion, graph reduction or finite-core bound is claimed.

The [routing and selection continuation](CONNECTOR-ROUTING-AND-SELECTION.md)
gives directed completion with at most six open chains when a physical
matching covers every pole-free flexible leaf. For a specified closed
packet, implications and conflicts give an exact graphic-closure test.
The physical cover and a closure-compatible completion remain open;
chain-owned connectors are discarded before testing the closed packet.

## Written-proof review

The coordinating and independent three-flow researchers each read and
passed the complete corrected LM1–LM6 derivation and the actual
Schrijver Theorem 1/proof. Both separately read and passed LB1–LB3.
Their checks retained the open-path alternative, artificial versus
physical edge objects, exact tight-barrier owner pattern and every
omitted saturated incidence in the original-graph lift.

Both reviewers then read and passed the complete saved proof and both
navigation changes at the reviewed hashes. Scoped Markdown, local
dependency targets, control bytes, EOF and whitespace checks passed.
The final change records only these completed reviews. No graph census,
numerical test or formal verification is claimed.
