# Signed potentials for missing matching edges

Let $G$ be a four-edge-connected loopless quintic multigraph and let $M$ be a fixed perfect matching. Give the ordinary edges of $H=G-M$ an orientation balanced after contracting $M$. This gives a ternary circulation on $G$ that is nonzero on every ordinary edge. Each endpoint has four ordinary incidences. If one endpoint of a matched pair has ordinary outdegree $k$, its mate has outdegree $4-k$. The unique matched current vanishes precisely at $k=2$. An orientation **covers** a set of matched edges if all its currents there are nonzero. All the conclusions below also apply when coverage is required on a single compatible Euler tour. [Single-tour support theorem](A-MAXIMUM-COMPATIBLE-PARTITION-CAN-FORCE-A-ZERO-ON-THE-MATCHING.md).

For every inclusion-minimal set $T\subseteq M$ that cannot be covered, **each** $e\in T$ belongs to two distinct physical bonds $B$ satisfying
```math
 e\in B\cap M\subseteq T,\qquad |B|=3|B\cap M|-2.
```
Each bond has connected shores of cycle ranks congruent to two modulo three. If a current target set contains an edge with fewer than two such bonds whose matching traces lie in the set, remove that edge and repeat. Exhausting the target set proves that it can be covered. In particular exhausting $M$ gives a nowhere-zero three-flow on $G$. The conclusion strengthens the single-matching overload condition by specifying the marked edge, the exact excess, and which matching edges can cross. [Earlier overloaded-bond criterion](A-COMMON-OVERLOADED-BOND-FOR-PERFECT-MATCHINGS.md).

## Weighted changes around a directed cycle

Give the matching edges arbitrary nonnegative weights and choose a quotient Euler orientation $O$ maximizing the weight of covered edges. Write $Z,F,C$ for the positive-weight pairs with endpoint outdegrees $(2,2),(3,1),(4,0)$ respectively. For $e\in F$ distinguish the endpoint $u_e$ of outdegree three and denote its mate by $v_e$. For $e\in Z$ choose the ordering of the endpoints arbitrarily.

For **every simultaneous choice** of numbers $\eta_e\in[-w_e,w_e]$ on $Z$ there is a real function $\phi$ on the original vertices with the following properties.

- Along every ordinary directed edge $a\to b$ one has $\phi(a)\ge\phi(b)$.
- On $C$ and on every zero-weight pair the two values agree.
- On $F$ the difference $\phi(u_e)-\phi(v_e)$ belongs to $[0,w_e]$.
- On $Z$ the difference $\phi(u_e)-\phi(v_e)$ equals $\eta_e$.

Integral weights and prescribed differences give an integral function. To see this, give each ordinary arc cost zero. Replace each matching edge by two opposite arcs. Their costs on $C$ and on zero-weight pairs are zero. On $F$ the forward and reverse costs are $0,w_e$. On $Z$ they are $-\eta_e,\eta_e$.

On a simple directed cycle, reverse the ordinary edges and leave all ordinary edges outside the cycle in place. Traversing a matching arc from $u$ to $v$ gains one ordinary outgoing edge at $u$ and loses one at $v$. Ordinary-to-ordinary visits conserve the local outdegree. Thus the quotient stays balanced. Each traversed pair in $Z$ becomes covered, and among the positive-weight covered pairs only an $F$-edge traversed from $v_e$ to $u_e$ becomes uncovered. A cycle using the two copies of a single matching edge changes nothing and has nonnegative cost. A digon using two distinct physical edges is an ordinary admissible change. Consequently a negative-cost cycle would strictly improve the covered weight. Distances from an added source with zero-cost arcs to all vertices give the required function.

Existence of all the potentials in turn excludes every strictly improving simple cycle. For any proposed cycle prescribe the signed differences so that each missing matched arc on it costs $-w_e$. Summing the potential inequalities forces nonnegative cost. More generally the potentials are equivalent to optimality against all changes in which **each ordinary outdegree changes by at most one**. For such a change, take the ordinary arcs reversed by the new orientation, in their old directions. At a matched pair where the two vertex outdegrees change, add a matching arc from the endpoint gaining an outgoing edge to the endpoint losing one. This balanced directed graph decomposes into simple cycles. Every changed matched pair occurs once, so the covered-weight changes add over those cycles. Neither the individual switches nor this equivalence asserts optimality against unrestricted changes.

## A constraint on every other orientation

For an arbitrary quotient Euler orientation $O'$, write $\delta_e$ for the change in ordinary outdegree at $u_e$. Even changes of two or more satisfy
```math
 \sum_{e\in Z}w_e|\delta_e|
 \ \le\ \sum_{e\in F}w_e\max(0,-\delta_e).
```
In fact choose $`\eta_e=w_e\,\mathrm{sgn}(\delta_e)`$. The sum of the potential times the change in outdegree over all vertices is nonpositive, since reversing each ordinary arc $a\to b$ contributes $\phi(b)-\phi(a)\le0$. Grouping the two endpoints of every matched edge gives the inequality. An orientation covering all positive-weight pairs must therefore reverse the majority endpoint at one or more $F$-pairs whenever $Z$ is nonempty. A change of just one toward the minority would leave such a pair uncovered.

There is also an inequality against **every nowhere-zero three-flow on the original graph**, even when its ordinary orientation is unbalanced on a contracted pair. Give all matched edges weight one. At each covered pair direct the unique matched current so that its unit value gives the required ternary circulation. Its two vertices have opposite integral divergences $\pm3$; write their signs as $\sigma$. At every missing pair choose the opposite signs arbitrarily and choose $\eta_e$ so that the plus endpoint lies one unit higher. Take an integral potential, normalized by $\min\phi=0$. At each positive upper level $`S_j=\{v:\phi(v)\ge j\}`$ every ordinary boundary edge points outwards. Its crossing matched edges consist of $f_j$ pairs from $F$ with their majority endpoint inside and $z_j$ pairs from $Z$ with their plus endpoint inside. The ordinary divergence sum is $2f_j$, since the two ordinary divergences cancel on each internal pair. Hence
```math
 |\delta_G(S_j)|=3f_j+z_j,\qquad
 3\sum_{v\in S_j}\sigma_v-|\delta_G(S_j)|=2z_j .
```
Each missing pair crosses precisely one level. If $\sigma'$ is the native divergence sign vector of any nowhere-zero three-flow, then $3\sum_{S_j}\sigma'_v\le |\delta_G(S_j)|$ by summing its divergences. Therefore
```math
 3\sum_v(\sigma_v-\sigma'_v)\phi(v)\ \ge\ 2|Z|.
```
The function can depend on the arbitrary signs at the missing pairs. The exact identities concern nested physical cuts and do not require their shores to be connected.

## Two bonds through each missing target

Set the weights to one on a target set $T$ and zero elsewhere. Use the ordinary directed arcs and use both directions on every matching edge except an edge of $F$, where only the direction from majority to minority is retained. Suppose $e=uv$ is a missing target. After deleting both its arcs there is neither a directed $u$-to-$`v`$ path nor a directed $v$-to-$`u`$ path. Such a path plus the appropriate arc of $e$ would be a simple switch gaining at least one target and losing none.

Let $S$ be the vertices that can reach $u$ after this deletion. Its underlying graph is connected, it excludes $v$, and there is no incoming arc. Add to $S$ all components of its physical complement except the component containing $v$. These added components each touch $S$ and have no edges to the retained component, so the enlarged shore is connected and still has no incoming arc after deleting $e$. Its complement is now connected as well. All its crossing matched edges except $e$ belong to $F$ and have their majority endpoint inside. If there are $k$ of them, the ordinary outflow is exactly $2k$ by divergence, and all ordinary crossing edges point out. Thus the physical bond has width $3k+1$ and matching load $k+1$. Four-edge connectivity gives $k\ge1$.

Starting with the vertices that reach $v$ gives another such outward shore containing $v$ and excluding $u$. The two bonds are distinct. If they were the same, their outward shores would be complementary and the same $2k>0$ ordinary crossing edges would have to point out of both. On either connected side let $p$ be its number of complete matched pairs. Its order is $2p+k+1$, so quinticity and the bond width give $5p+k+2$ internal edges and cycle rank $3p+2$.

The same directed graph describes which bundles of missing targets can occur on a single cut. Every missing target is an undirected bridge inside its strongly connected component, when its two opposite arcs are regarded as one edge. Indeed, deleting its arcs leaves its endpoints incomparable by reachability. In the acyclic digraph of the resulting strong components, restoring these arcs joins the two endpoint components alone: a third component could join them only if it lay on a directed path between the endpoints before restoration. Thus exactly two strong components replace the old one, with no arc between them after deletion. Deleting all these bridges gives a tree of strong components inside each old component. Within each remaining piece, directed paths can omit excursions across a bridge because they return to the same endpoint.

Choose old strongly connected components forming an antichain in the reachability order. Prescribe **any subset** of their missing targets. Two-color each of their bridge trees so that exactly the prescribed bridges have differently colored ends. Form a shore from the first color in every selected component together with every strict predecessor component. Any incoming arc from outside the selected components would begin in a predecessor already in the shore. Within a selected component only a missing target can cross. Thus the missing targets crossing this shore are exactly the prescribed subset. If there are $z$ of them and $f$ other crossing matched edges, the latter are all majority-outward fragile pairs and all ordinary crossing edges point outwards. The width is $3f+z$ and three times the matching load exceeds it by exactly $2z$. This one-cut conclusion permits disconnected shores and arbitrary separations among missing targets in the same strong component.

If $T$ is inclusion-minimal among noncoverable sets, choose an orientation covering $`T\setminus\{e\}`$ for each chosen $e$. Its covered target weight is already maximum; its only missing target is $e$. This proves the two-bond assertion with matching traces contained in $T$. During the deletion procedure, an initially noncoverable target set would contain such a minimal subset, and none of that subset's edges could be deleted first. The argument leaves open whether every graph admits some matching with an empty residual set, or whether some nonempty residual sets nevertheless admit a simultaneous lift.

The restriction to single-cycle changes matters even in a five-edge-connected graph. Take vertices $h_1,h_2,u,v,l_1,l_2$. Use two copies of each ordinary arc along each of the directed paths $h_1,u,l_1$ and $h_2,v,l_2$. Add opposite ordinary arcs between $h_1,h_2$ and between $l_1,l_2$, and match $uv,h_1l_1,h_2l_2$. This orientation has matching outdegree profile $(2,3,3)$. After deleting $uv$ from the network of safe changes, neither $u$ nor $v$ reaches the other. Hence no simple cycle increases the covered weight with all weights one. For example the two upper shores consisting of both $h$ vertices and precisely one of $u,v$ give its two width-seven witnesses. Enumerating the 31 cuts up to complementation gives edge connectivity five. Of the 346 quotient Euler orientations, 32 cover the full matching. The verifier also checks every feasible outdegree profile and every weight vector in $`\{0,1,2\}^3`$.

[Exact replay of cut witnesses, potentials and orientation changes](verify_matching_repair_potentials.py).
