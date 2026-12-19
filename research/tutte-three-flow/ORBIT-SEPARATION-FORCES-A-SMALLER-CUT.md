# Orbit separation forces a smaller original cut

**Reviewed partial theorem, December 1, 2026.** Let
$`G`$ be a globally vertex-minimum four-edge-connected graph without a
nowhere-zero $`\mathbb F_3`$-flow. Work with finite loopless multigraphs,
retaining parallel edges. Minimality here is over all such graphs, not
only the five-regular class: the contraction used below may change a
vertex degree. This uses the
[original source and shore supports](ISOPERIMETRIC-PROFILE-OF-A-MINIMUM-COUNTEREXAMPLE.md#2-boundary-supports-and-arbitrary-shore-splicing).

Let $`U,C=V(G)\setminus U`$ each contain at least two vertices, and
put $`p=|\delta_G(U)|`$. Label the physical ports on the two sides
by their original matching. Let $`P,Q`$ be their projective ternary
flow supports, with the exterior signs negated as usual. For the
permutation group $`S_p`$, write $`\mathcal O(P)`$ for the set of
orbits meeting $`P`$, and similarly for $`Q`$.

Suppose each side has a vertex incident with at least two cut edges.
Then
```math
 \mathcal O(P)\cap\mathcal O(Q)=\varnothing
 \quad\Longrightarrow\quad
 \begin{gathered}
 \exists\,\varnothing\ne Z\subsetneq U
       \text{ or }\varnothing\ne Z\subsetneq C:
 \\ |\delta_G(Z)|\le\lfloor p/2\rfloor+1.
 \end{gathered}                                                \tag{OR1}
```
More precisely, the chosen side has an internal cut of size $`c\le1`$
with $`p\ge8-2c`$. This is a cut in the original graph, not a
separator in an auxiliary flow support. No recursion is claimed:
orbit separation and repeated endpoints need not persist at the new cut.
At six ports, Section 5 removes the repeated-endpoint hypothesis:
every nontrivial shore admits a three--three type. It also identifies
the exceptional case of a singleton balanced support and transfers a
support restriction to an actual four- or five-cut subshore. For even
cuts, Section 6 constructs one port pairing giving four-edge-connected
closures on both sides and a bounded number of pair switches making
the graph flowable.
These new sections await independent review; no iteration is claimed.

## 1. Equal-order parallel reconnections must be flowable

Every four-edge-connected graph $`H`$ on at most $`|V(G)|`$
vertices with a parallel pair has a nowhere-zero three-flow. Indeed,
contract the two endpoints, deleting the entire parallel bundle of
$`r\ge2`$ edges. Every cut of the contraction pulls back to a cut
of $`H`$, so it remains four-edge-connected and has fewer vertices
than $`G`$. Minimality supplies a flow on it.

Separate the endpoints again. Their required opposite corrections sum
to zero. Every element of $`\mathbb F_3`$ is a sum of two nonzero
elements; after arbitrarily assigning the other $`r-2`$ bundle
values, the last two can therefore supply the required correction.
All restored edges are nonzero. This also covers a one-vertex
contraction, where the empty flow suffices. In particular the actual
graph $`G`$ is simple. **OR2**

Suppose now that both induced graphs $`G[U]`$ and $`G[C]`$ are
connected and bridgeless. Every bijection between their ports produces
a four-edge-connected graph. A cut meeting both pieces nontrivially
has at least two internal crossing edges from each piece. A cut meeting
just one piece nontrivially has the same size as an original cut of
that piece or its complement: with the other piece empty or full,
the port contribution is independent of the bijection. A cut consisting
of one whole piece has all $`p\ge4`$ joining edges. These cases
exhaust the nonempty proper cuts. **OR3**

Choose two ports at a common vertex of $`U`$ and two at a common
vertex of $`C`$. A bijection matching these pairs creates parallel
edges. Its graph has the same vertex count as $`G`$, retains every
vertex degree and, by OR3, is four-edge-connected. OR2 gives a
three-flow. Restriction to the pieces proves
```math
 P\cap\pi Q\ne\varnothing
 \quad\text{for some }\pi\in S_p.                             \tag{OR4}
```
This is equivalent to the two supports meeting a common permutation
orbit. Thus disjoint orbit profiles force one induced side to fail
connected bridgelessness.

## 2. The original nested cut and the six-port case

If that side is disconnected, choose a nontrivial union of components;
if it is connected with a bridge, take one component after removing
the bridge. In either case it has a partition into nonempty $`Z,Y`$
with $`c=|E_G(Z,Y)|\le1`$. Let $`t`$ of the $`p`$ original ports
belong to $`Z`$. Four-edge connectivity of the original graph gives
```math
 c+t\ge4,\qquad c+p-t\ge4.                                  \tag{OR5}
```
Interchange $`Z,Y`$ if necessary so that $`t\le p/2`$. Then
$`|\delta_G(Z)|=c+t\le\lfloor p/2\rfloor+1`$, proving OR1,
and adding OR5 gives $`p\ge8-2c`$.

For $`p=6`$, a disconnected induced side is impossible, since two
components would each have at least four original ports. OR5 forces
```math
 c=1,\qquad t=p-t=3,\qquad
 |\delta_G(Z)|=|\delta_G(Y)|=4.                              \tag{OR6}
```
There is also an exact identification of which side contains this
bridge. Capping either original shore by one vertex produces a smaller
four-edge-connected graph, so both $`P,Q`$ are nonempty. At six
ports the balanced nonzero ternary tuples, modulo global negation,
have exactly two permutation orbits: the one uniform type and the
ten types with three coordinates of each sign. Therefore disjoint
nonempty profiles mean that one side supports only the uniform type,
and the other supports only three--three types.

The side with a uniform flow cannot contain the bridge in OR6. Summing
divergences over either bridge component would make the bridge current
the negative sum of its three equal external currents, hence zero in
$`\mathbb F_3`$. That contradicts the local nowhere-zero flow.
Consequently the bridge belongs to the three--three side. Its two
parts are original four-cut shores with three of the original six
ports each. If $`G`$ is additionally five-regular, neither part can
be a singleton, since its original cut has size four. **OR7**

## 3. A six-port contraction excludes orbit separation

The original minimum has no degree-four vertex. The saved
[four-port splitting lemma](README.md#descent-in-a-smallest-counterexample)
states that at most one of the three pairings at a degree-four vertex
fails to preserve four-edge connectivity. Delete the vertex using a
preserving pairing. The smaller graph has a three-flow by minimality,
and lifting each new edge through its paired ports gives opposite
currents at the deleted vertex. Thus every old edge is nonzero and
conservation is restored, a contradiction. Parallel edges and loops
created by pairing are permitted; loops can be assigned arbitrary
nonzero currents before lifting. **OR8**

Suppose a six-cut has disjoint nonempty orbit profiles. Denote its
uniform-only side by $`A`$ and its three--three-only side by $`B`$.
Both sides are connected, since disconnectedness would require at least
eight ports. The uniform flow excludes a bridge in $`A`$, as in OR7.

There can be no bridge in $`B`$ either. Such a bridge separates its
ports three--three by OR5. Contract each of its two connected components
to one vertex, deleting the resulting loops. The contracted graph
remains four-edge-connected. The retained two vertices have one edge
between them and three ports to $`A`$ each, hence degree four.
The untouched $`A`$ can still supply only a uniform boundary, but that
boundary would force the joining edge to zero at either new vertex.
The contracted graph therefore has no nowhere-zero three-flow.

If $`|B|>2`$, this contradicts global vertex minimality. If $`|B|=2`$,
the original graph already has those degree-four vertices, contradicting
OR8. Thus $`B`$ is also connected and bridgeless. If both sides had
repeated port endpoints, OR4 would now contradict orbit separation.
Consequently
```math
 \boxed{\begin{gathered}
 p=6\text{ and both sides have repeated port endpoints}
 \\ \Longrightarrow\quad
 P\cap\Omega_{3,3}\ne\varnothing,\qquad
 Q\cap\Omega_{3,3}\ne\varnothing.
 \end{gathered}}                                             \tag{OR9}
```
Indeed the common orbit supplied by excluding separation cannot be
the uniform orbit: that orbit has one projective point, so membership
on both sides would glue a flow on the original graph. This proves
OR9. Equivalently, a uniform-only six-port shore in the original minimum
forces all six cut endpoints to be distinct on at least one side.
No assertion that the two available three--three types agree in the
original wiring is made.

## 4. Quantitative overlap when both sides are internally bridgeless

Retain the connected bridgeless hypothesis of OR3, and let
```math
 a=\sum_{u\in U}\binom{d_{\delta(U)}(u)}2,\qquad
 b=\sum_{v\in C}\binom{d_{\delta(U)}(v)}2,\qquad
 N=\binom p2.
```
Thus $`a,b`$ count pairs of ports with a common endpoint on each
side. If $`a,b>0`$, then
```math
 \boxed{\sum_{\Omega}
       \frac{|P\cap\Omega|\,|Q\cap\Omega|}{|\Omega|}
       \ge\frac{\max(a,b)}{\binom p2}>0,}                   \tag{OR10}
```
where $`\Omega`$ ranges over permutation orbits of projective balanced
ternary tuples.

For a uniform random port bijection $`\pi`$, let $`X(\pi)`$ count
pairs that have a common endpoint on both sides after matching.
Each of the $`a`$ pairs is sent uniformly to one of the $`N`$
unordered pairs on the other side, so
$`\mathbb E X=ab/N`$. Also $`X\le\min(a,b)`$ because the
bijection is injective on unordered port pairs. Hence
$`\Pr(X>0)\ge\max(a,b)/N`$.

Every matching counted by $`X>0`$ creates a parallel pair. OR2--OR3
then give $`|P\cap\pi Q|\ge1`$. Averaging this intersection size
over $`S_p`$ gives the left side of OR10: on each orbit the image of
a fixed point is uniform. This proves the estimate without assuming
independent port events or replacing the actual supports by their sizes.

The orbit of a ternary tuple records its number of positive coordinates
up to replacing that number by $`p`$ minus itself. Shared orbit profiles
certify a flow after some port permutation, not a flow for the original
matching. Even equality of the orbit cardinalities
$`|P\cap\Omega|=|Q\cap\Omega|`$ need not imply an intersection:
two different singleton subsets of one orbit have equal cardinalities
and are disjoint. In the actual source $`P\cap Q=\varnothing`$
continues to hold. No original flow repair, preserved new-cut profile,
uniform peak bound or graph-order bound follows from these conclusions.

## 5. Every six-port shore and its unique possible exception

Let $`A`$ be either side of an original six-cut, with
$`|A|,|V(G)\setminus A|\ge2`$. For $`Z\subseteq A`$ let
$`d_A(Z)=|E_G(Z,A\setminus Z)|`$ and let $`t(Z)`$ be its set of
physical external port labels. Each induced side is connected:
two components would each have at least four ports. Capping $`A`$
by one vertex is a smaller four-edge-connected graph, so its full
projective flow support is nonempty.

An unordered partition $`T|T^c`$ of the six labels into two triples
is called exceptional for $`A`$ if it is realized by some
$`\varnothing\ne Z\subsetneq A`$ with $`d_A(Z)=2`$.
There is at most one such partition. More generally, there cannot
be two distinct balanced partitions realized by cuts of size at most
two. To prove this, take realizing subsets $`Z,Z'`$. Since two
distinct unoriented triple partitions cross in all four port cells,
all four vertex cells $`Q`$ of $`Z,Z'`$ are nonempty. Each internal
edge between cells is counted at least once in
$`d_A(Z)+d_A(Z')`$. The six external ports are counted exactly
once in the sum of their original cut sizes. Therefore
```math
 16\le\sum_Q|\delta_G(Q)|
 \le2\bigl(d_A(Z)+d_A(Z')\bigr)+6\le14,
                                                               \tag{OR11}
```
a contradiction. This uses the original four-edge connectivity,
not a bound for arbitrary bridgeless graphs or a series-class quotient.

Suppose first that $`G[A]`$ is bridgeless. For a triple $`T`$
form $`H_T`$ from $`G[A]`$ and two new adjacent vertices
$`u,v`$, attaching the ports in $`T`$ to $`u`$ and the other
three to $`v`$. Both new vertices have degree four. A cut
containing both new vertices or neither reproduces an original cut
of $`G`$ or its complement. A cut containing $`u`$ but not
$`v`$, with its old vertex part $`Z\subseteq A`$, has size
```math
       d_A(Z)+1+|t(Z)\mathbin{\triangle}T|.                      \tag{OR12}
```
For $`Z=\varnothing,A`$ this is four. Otherwise
$`d_A(Z)\ge2`$, so the cut has size less than four exactly
when $`d_A(Z)=2`$ and $`t(Z)=T`$. Interchanging the new
vertices covers the remaining cuts. Hence $`H_T`$ is
four-edge-connected exactly when $`T|T^c`$ is not exceptional.

In that case $`H_T`$ has a three-flow. Its order is at most
$`|V(G)|`$. At smaller order use the global minimum; at equal
order apply the degree-four splitting argument of OR8 to a new
vertex, then use the global minimum on the smaller split graph
and lift. Any loops created by splitting receive arbitrary nonzero
currents. Restrict this flow to $`A`$. The sum of its three
currents in $`T`$ must be nonzero, since it is the opposite
of the current on $`uv`$. Thus the restricted type is neither
uniform nor the three--three type $`T|T^c`$. Writing
$`\mathscr B(A)`$ for the balanced three--three types supported
by $`A`$, we have proved
```math
 T|T^c\text{ not exceptional}
 \quad\Longrightarrow\quad
 \mathscr B(A)\setminus\{T|T^c\}\ne\varnothing.                  \tag{OR13}
```
There are ten balanced partitions and at most one exception,
so $`\mathscr B(A)`$ is nonempty. If $`G[A]`$ has a bridge
instead, OR5 makes its port split three--three. A uniform boundary
would give zero bridge current; the already nonempty support
therefore contains a three--three type in this case as well.
Applying this to both sides gives the unconditional strengthening
```math
 \boxed{p=6,\quad |U|,|C|\ge2
 \quad\Longrightarrow\quad
 P\cap\Omega_{3,3}\ne\varnothing,\qquad
 Q\cap\Omega_{3,3}\ne\varnothing.}                            \tag{OR14}
```
The two available types need not agree in the original wiring.

There is a one-step inheritance statement when
$`\mathscr B(A)=\{T_0|T_0^c\}`$. If $`G[A]`$ is bridgeless,
OR13 with $`T=T_0`$ forces this to be its unique exceptional
partition. A realizing internal two-cut splits $`A=X\sqcup Y`$,
with three external and two internal ports on each side, so
$`|\delta_G(X)|=|\delta_G(Y)|=5`$. Both five-port supports
are nonempty by capping in the original graph. A nonzero balanced
ternary five-tuple has a unique minority coordinate, up to global
negation. If each half could put this minority on an external port,
its two internal currents would agree. Negating one whole local
flow would match the two internal edges. The resulting flow on
$`A`$ has one minority in each external triple and hence a
balanced type different from $`T_0|T_0^c`$, a contradiction.
Consequently at least one of these original five-cut shores satisfies
```math
 \varnothing\ne P_X
 \subseteq\{\text{the two types with minority on an internal port}\}.
                                                               \tag{OR15}
```
This is a support restriction on an actual smaller original shore,
not inherited vertex minimality of that shore.

If $`G[A]`$ has a bridge, write $`A=X\sqcup Y`$ for its two
parts. Each is an original four-cut shore, with three external ports
and the bridge. Every nonzero balanced four-tuple has two currents
of each sign. Fixing the bridge sign therefore makes its type
equivalent to choosing the minority position in the external triple.
Any two local types glue after a whole-row negation on one side.
Their two minority positions are recovered from the resulting
external six-tuple, and every flow on $`A`$ restricts this way.
Thus, for their complete projective supports,
```math
                 |\mathscr B(A)|=|P_X|\,|P_Y|.                 \tag{OR16}
```
The singleton hypothesis forces both four-port supports to be
singletons. No repeated application of OR15 or OR16 is asserted.

## 6. A common physical pairing and a bounded switching return

Now let an arbitrary original cut have even size $`p=2m`$,
with both shores $`U,W`$ nonempty. There is a single pairing
of its physical port labels such that closing each shore along
this pairing gives a four-edge-connected multigraph. The common
pairing is stronger information than separate balanced flows.

Use Tibor Jordán's
[Theorem 5.2, even-connectivity case](https://www.brics.dk/RS/99/37/BRICS-RS-99-37.pdf):
two graphs with the same cap star and even connectivity targets
admit a common complete splitting of that star. Here the targets
are both four. The following construction verifies the literal
common-star hypothesis even when physical port endpoints coincide.

Take the common noncap vertex set
$`V_0=U\sqcup W\sqcup\{t_1,\ldots,t_p\}`$ and star edges
$`st_i`$. In the first model keep $`G[U]`$, attach each
$`t_i`$ to its physical $`U`$ endpoint by four parallel edges,
and attach every unused vertex of $`W`$ by four parallel edges
to one fixed anchor of $`U`$. In the second model interchange
$`U,W`$. Both models have exactly the same labelled star at $`s`$.

In the first model call each vertex of $`U`$ together with its
attached port vertices a cluster; include all dummy $`W`$ vertices
in the anchor cluster. A cut splitting a cluster crosses a
four-edge bundle. A nonempty proper union of clusters has the
same size as the corresponding original cut inside $`U`$, with
the exterior on the cap side, so has size at least four.
The full noncap set has cut size $`p\ge4`$ as well. This
verifies four-edge connectivity on $`V_0`$; the other model is
identical. Jordán's theorem supplies one complete common splitting.
Contract all heavy attachments and delete the isolated cap. Cuts
in either quotient pull back, so both closures are four-edge-connected.
Loops from pairing ports at a common endpoint can be discarded for
connectivity and assigned nonzero currents when taking flows. **OR17**

Each closure has strictly fewer vertices than $`G`$, and hence
has a three-flow. If a shore consists of one vertex, assign nonzero
currents to its closure loops; its opposite port pairs conserve flow
directly. Restricting the two flows gives tuples $`x,y`$ with
$`x_i=-x_j`$ and $`y_i=-y_j`$ on each common pair
$`\{i,j\}`$, using the outward convention of $`U`$ and negating
the outward tuple of $`W`$. There are $`2^{m-1}`$ possible
projective paired states. The two sets of realized paired states
are nonempty and disjoint, because an intersection would give a
flow on the original graph.

On each pair the chosen tuples either agree or are opposite.
After one global negation of $`y`$, at most
$`\lfloor m/2\rfloor`$ pairs disagree. For each such pair
swap the two original $`W`$ attachments:
$`u_iw_i,u_jw_j`$ become $`u_iw_j,u_jw_i`$. The same two
local flows now match on all ports. Thus
```math
 \boxed{\begin{gathered}
 \text{At most }\lfloor p/4\rfloor\text{ switches, using disjoint pairs}
 \\ \text{of one common connectivity-preserving pairing,}
 \\ \text{make the graph flowable.}
 \end{gathered}}                                               \tag{OR18}
```
At least one effective switch is necessary because the original
graph has no three-flow. In particular every six-cut admits one
two-edge switch giving a three-flow. Vertex degrees are preserved.
If both induced shores are internally bridgeless and connected,
OR3 also makes the switched graph four-edge-connected. Without
that additional hypothesis, only flowability of the switched graph
is asserted. The original unswitched graph remains the counterexample.

The numerical switch bound can also be obtained from separately
chosen equally balanced rows. OR17 additionally retains a single
matching whose two physical closures both preserve connectivity
and confines the switches to pairs of that matching.

## Review status

The proof uses the original global vertex minimum, an elementary
parallel-edge extension and literal cut counting. It does not transfer
minimality from the seven-owner graph or assume that contraction remains
five-regular. The author read the complete saved proof and the entire
navigation addition, reopening the original source and support
conventions in OI and the saved four-port splitting proof. Two independent
readers checked the entire saved OR1–OR10 proof at SHA-256
c2b106b4755d2e784b45d7488074d1a78c15a229d6e0629242469be38f176b21,
including the contraction, all cut cases, the six-port conclusion and
the correlation estimate. Both reopened the invoked four-port splitting
proof; one also reopened the complete OI support interface and read the
entire navigation addition. The author checked the final review-status
delta. OR1–OR10 import no computation or new external theorem.

For OR11–OR18 the author read the entire added proof and navigation,
including the four-cell count, every two-vertex-cap cut, the two
inherited support statements, and the literal shared-star construction.
The primary Jordán paper's setup in Section 5.1, Theorem 5.2 and its
displayed proof were read; the invoked prerequisite structural lemmas
are accepted inputs. An independent reader checked the complete additions at
SHA-256 3f6dfa65f2452f00033341e6310c6d744083f5e5029ec37c1ff02f99ef16e16b,
including both inheritance cases, the shared pairing, the switched graph
and the even-cut qualifier in the navigation. No uniform cut profile, graph-order bound
or iterative finite-core theorem is claimed.
