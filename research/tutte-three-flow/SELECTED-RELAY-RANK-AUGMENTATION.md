# Selected-relay rank augmentation with physical basin arms

A signed zero-sum argument gives a sufficient rank condition for a complete physical relay packet. Its witness satisfies every outside Hall inequality, including singleton and proper-shore conditions. Predecessor basins supply the required selected-to-core arms at all but at most three eligible core vertices. All original ports and intermediate vertices remain.

At a minimum of the full weak-class potential, every such arm system therefore satisfies

```math
|P_0|\le s-c+2r_c-e_{\mathrm{even}},
```

where the right side uses the actual selected relay components and the rank of the three arm-start counts on those components. The argument does not force a violation of this inequality, bound path lengths or graph order, or produce a smaller ordinary graph. The [original conditional source gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates) remain.

## 1. The actual weak class and orientation

Use the [seven-owner source and full weak class](UNIT-DEFECT-BOUNDARY-BISECTION.md#1-exact-orientation-demands-and-a-weak-witness). The five majority owners form $`M`$, the two minority owners form $`N`$, owner degrees are four, and all other degrees are five. Fix a weak set $`A`$, write $`S=A`$ and $`U=V\setminus A`$, and suppose its extremal minimum negative shore $`R`$ is contained in $`U`$. Its common exterior is $`C`$. Thus

```math
d_A(v)=1+3\mathbf1_S(v)-\mathbf1_N(v),\qquad
\rho_A(X)=d_A(X)-e(X)\ge-1,\qquad \rho_A(R)=-1.
\tag{SR1}
```

Fix $`p\in R`$ and $`q\in C`$. The [actual orientation supplied by OF](ORIENTATION-FREE-RELAY-CRITERION.md#1-fixed-data-and-the-criterion) has

```math
d_D=d_A+\mathbf1_p-\mathbf1_q.
\tag{SR2}
```

Every edge of $`\delta(R)`$ is directed into $`R`$. An eligible vertex is a member of $`R`$ with exactly three physical exterior incidences. Denote their set by $`L`$. The [collective support calculation](COLLECTIVE-EXCESS-COMPONENT-CONGRUENCES.md#1-at-most-seven-exceptions-and-eight-paths) places $`L`$ on at most eight paths, but the present argument does not assume a bound on their lengths. The positive error vertex $`p`$ may be eligible.

The potential is the [full-class potential of the directed exchange](DIRECTED-EXCESS-CORE-EXCHANGE.md#3-exact-potential-decrease-with-all-internal-edges-retained):

```math
m(A)=\#\{\text{monochromatic physical edges}\},\qquad
q_{\mathrm{des}}(A)=|M\cap S|+|N\cap U|,\qquad
\Psi=m+q_{\mathrm{des}}+2|Z|.
\tag{SR3}
```

Here $`Z`$ is the extremal middle and $`q_{\mathrm{des}}`$ is a count, distinct from the error vertex $`q`$. A minimum is taken over the entire weak class. No property of TM's different monochromatic-edge minimum is imported.

Away from $`q`$, a selected ordinary vertex has outdegree four and indegree one; a selected majority owner has outdegree four and indegree zero; and a selected minority owner has outdegree three and indegree one. Consequently, in any physical subgraph oriented as $`D`$,

```math
-1\le\mathop{\mathrm{div}}(v)\le4
\quad(v\in S\setminus\{q\}),\qquad
\mathop{\mathrm{div}}(v)\equiv0\pmod3
\ \Longrightarrow
\ \mathop{\mathrm{div}}(v)\in\{0,3\}.
\tag{SR4}
```

The indegree bound one will also identify every nonisolated neutral selected vertex as a literal one-in, one-out relay.

## 2. Predecessor basins at unselected entry ports

Outside $`R`$, an unselected vertex has outdegree one unless it is a minority owner or the error vertex $`q`$, when its outdegree is zero. If $`q\in U`$, nonnegativity excludes $`q\in N`$. If $`q\in S`$, its outdegree is three at an ordinary or majority vertex and two at a minority vertex. In particular

```math
d_D(q)\le3,\qquad q\in U\Longrightarrow d_D(q)=0.
\tag{SR5}
```

Fix a physical boundary edge $`e=u\to v`$ with $`u\in U\setminus R`$ and $`v\in R`$. Follow the unique outgoing edge of an outside unselected vertex for as long as the path remains in $`U\setminus R`$. Let $`B_e`$ consist of the vertices whose forward path first enters $`R`$ through this particular physical edge, without first meeting a selected vertex.

The basin contains $`u`$. Every basin vertex has outdegree one, and its forward path reaches $`e`$. Thus it contains neither a minority owner, nor $`q`$, nor a directed cycle. Its induced physical graph is a tree: all vertices connect to $`u`$ by their forward paths, every vertex other than $`u`$ has its unique outgoing edge inside the basin, and $`u`$ has outgoing edge $`e`$. Any further internal edge would add an outgoing incidence at one of its endpoints. With $`b=|B_e|`$, there are exactly $`b-1`$ internal edges.

The only outgoing boundary edge is $`e`$. Every other boundary edge enters $`B_e`$. Its tail cannot lie in $`R`$, because $`R`$ has no outgoing edge. An unselected tail outside the basin would have a forward path entering the basin and then using $`e`$, and would itself belong to $`B_e`$. Hence all other boundary tails lie in $`S`$.

Put $`m_e=|M\cap B_e|`$. Basin vertices have degree five except these $`m_e`$ majority owners, which have degree four. The exact number of selected entry edges is

```math
e_D(S,B_e)=5b-m_e-2(b-1)-1
         =3b+1-m_e\ge2b+1\ge3.
\tag{SR6}
```

This counts physical incidences; entry tails need not be distinct. No bound on basin size or its unused boundary has been assumed.

Basins belonging to different physical entry edges of $`R`$ are disjoint. A vertex has one forward path and hence one first entry edge. This also applies to different ports at the same eligible core vertex.

## 3. Three arms, with at most three exceptional candidates

A direct selected port $`s\to v`$ gives a one-edge arm. It is bad only when $`s=q`$. For an unselected port $`e`$, choose any selected entry edge $`s\to x`$ of $`B_e`$ with $`s\ne q`$, follow its unique basin path, and finish with $`e`$. This is a directed physical arm with entirely unselected interior outside $`R`$. The basin port is bad only when every selected entry edge in SR6 has tail $`q`$.

Charge each bad direct port to its outgoing edge at $`q`$, and each bad basin port to one of its physical $`q`$-entry edges. These charged edges are distinct: different basins are disjoint, and an edge directly entering $`R`$ is not a basin entry. By SR5 there are at most three bad ports. Therefore

```math
\#\{\text{eligible vertices containing a bad port}\}\le3.
\tag{SR7}
```

If $`q\in U`$, no port is bad. A bad basin in fact uses at least three outgoing incidences at $`q`$, but SR7 needs no further case distinction or simplicity assumption.

Discard bad vertices only from the candidate set; keep all their graph incidences. At every remaining eligible vertex fix one arm for each of its three exterior ports. Every arm starts in $`S\setminus\{q\}`$ and ends through its specified original port. All unselected interiors are pairwise disjoint, even across different eligible vertices. Arms can share selected starting vertices, and the three arms at a core vertex share that terminal. These are their only possible shared vertices.

Choose any candidate set $`P_0`$ from these good eligible vertices. Its three arms per vertex remain fixed throughout the following argument. An arm is never an artificial edge replacing its physical path.

## 4. Selected relays and the exact columns

Let $`S_0\subseteq S\setminus\{q\}`$ contain every selected arm start. Write $`s=|S_0|`$ and $`\ell=|P_0|`$. Choose any physical subgraph $`H`$ of $`\Gamma[S_0]`$, on the full vertex set $`S_0`$, oriented as $`D`$.

Each vertex has indegree at most one. Consequently each connected component of the underlying undirected graph of $`H`$ is a tree or unicyclic, including isolated vertices: summing indegrees gives at most as many edges as vertices. Every undirected cycle is directed cyclically, since its vertices must use their one incoming incidence on that cycle. Different cycles lie in different components.

Omit one chosen edge of every odd cycle, producing a permitted relay subgraph $`F`$. These edges are merely unused by this packet construction. They remain in $`\Gamma`$, all degree and cut data, and the original minimum class. Omitting such an edge does not disconnect its component. If $`c`$ is the component count of $`H`$ and $`e_{\mathrm{even}}`$ its even-cycle count, then

```math
|E(F)|=s-c+e_{\mathrm{even}}.
\tag{SR8}
```

Its directed cycles are exactly those $`e_{\mathrm{even}}`$ even cycles.

In $`\mathbf F_3^{S_0}`$, assign one column to each arm-star and each permitted selected relay edge:

```math
a_v=\sum_{\text{three arms ending at }v}e_{\text{selected start}}
       \quad(v\in P_0),\qquad
a_{xy}=e_x-e_y
       \quad(xy\in E(F),\ D:x\to y).
\tag{SR9}
```

Repeated starting vertices have their actual multiplicities. Let $`r`$ be the rank of all these columns. Every column has coordinate sum zero modulo three. The sufficient augmentation condition is

```math
\ell+|E(F)|>2r.
\tag{SR10}
```

## 5. A signed coefficient excludes all neutral Eulerian witnesses

Let $`W`$ be the $`r`$-dimensional column span and work in its group algebra $`\mathbf F_3[W]`$. In coordinates this algebra is

```math
\mathbf F_3[y_1,\ldots,y_r]/(y_1^3,\ldots,y_r^3),
\qquad y_i=x_i-1.
```

Its augmentation ideal $`I`$ satisfies $`I^{2r+1}=0`$. Under SR10 the product of $`1-x^a`$ over all columns in SR9 therefore vanishes. Its identity coefficient is

```math
\sum_{\substack{\mathcal J\text{ a binary column subset}
                 \\ \sum_{a\in\mathcal J}a=0}}
       (-1)^{|\mathcal J|}=0.
\tag{SR11}
```

A zero-sum subset containing no arm-star consists of physical edges of $`F`$. By SR4 its integer divergences are all zero or three. Their total is zero, so each is zero. A nonempty Eulerian subgraph with indegree at most one is a disjoint union of directed cycles. Thus the star-free zero-sum subsets are exactly the unions of the even cycles of $`F`$. Each has even edge count, and their complete contribution to SR11 is

```math
2^{e_{\mathrm{even}}}\ne0\quad\text{in }\mathbf F_3.
\tag{SR12}
```

Some zero-sum subset must therefore contain an arm-star. This discriminates the neutral Eulerian supports; an unspecified binary circulation would not suffice. The argument includes empty $`F`$ and zero-dimensional $`W`$.

## 6. Unfolding gives the full physical relay packet

Take a star-containing zero-sum subset. Let $`P\subseteq P_0`$ be its selected arm-stars. Form $`J`$ from all three complete arms at each member of $`P`$ and the selected physical edges of $`F`$, with the old orientation $`D`$.

These are distinct physical edges. At every $`P`$ vertex all three original exterior incidences point inward, and there is no other $`J`$ incidence. Its divergence is $`-3`$. No $`J`$ edge lies inside $`R`$. At each unselected arm interior, disjointness gives exactly one incoming and one outgoing edge. At selected vertices, the sum of SR9 columns is precisely the divergence modulo three. SR4 makes the integer divergence zero or three.

Let $`Q`$ be the selected vertices of divergence three. Integer divergence sums to zero, so

```math
|Q|=|P|>0,\qquad q\notin V(J).
\tag{SR13}
```

In particular balance and cardinality are proved by the witness, rather than imposed on an earlier raw choice of $`Q`$. Every nonisolated neutral selected vertex has one incoming and one outgoing edge by the indegree bound. Together with the arm interiors, these are exactly the physical relays.

A directed component made only of neutral relays is a cycle. It cannot traverse an arm, since the arm ends in $`R`$ with no outgoing $`J`$ edge. Remove all such cycle components from the packet. They contain neither $`P`$ nor $`Q`$ and do not alter any divergence. The remaining graph has

```math
\mathop{\mathrm{div}}_{D|J}=-3\mathbf1_P+3\mathbf1_Q,\qquad
\deg_J(t)=2\quad(t\in T),
\qquad
T\subseteq V\setminus(R\cup Q\cup\{q\}).
\tag{SR14}
```

This is the [full two-colour relay packet DR1](DIRECTED-EXCESS-CORE-EXCHANGE.md#5-the-physical-relay-patch). It retains every intermediate vertex. Every unused incidence in the basins and elsewhere, including the omitted odd-cycle edges, remains in the original graph.

Reverse $`J`$. The exact outdegrees become $`d_A+3\mathbf1_P-3\mathbf1_Q+\mathbf1_p-\mathbf1_q`$. The [whole-family reachability and physical cost proof](DIRECTED-EXCESS-CORE-EXCHANGE.md#6-weak-membership-and-the-entire-negative-family-with-relays) gives another member of the weak class and, writing $`c_P`$ for the path-component count of $`\Gamma[P]`$ and $`T_U=T\cap U`$, gives

```math
\Delta\Psi\le-2(c_P+|T_U|)\le-2.
\tag{SR15}
```

Here $`c_P\ge1`$ by the saved eligible-core path-forest argument. The payment includes every unused physical attachment; it does not suppress the basins or spend a cost proportional to relay length.

The [orientation-free equivalence](ORIENTATION-FREE-RELAY-CRITERION.md#1-fixed-data-and-the-criterion) now implies, for this actual pair $`P,Q`$ and every $`X\subseteq O=V\setminus R`$,

```math
3|Q\cap X|\le
\rho_A(R\cup X)+1-\mathbf1_{q\in X}+e(P,X).
\tag{SR16}
```

Thus all singleton and proper-shore Hall inequalities hold simultaneously. No prior choice of $`Q`$, independent component rounding, or generic whole-slot integrality assertion was used.

## 7. Exact component rank and the remaining forcing problem

Let $`H_1,\ldots,H_c`$ be the connected components of $`H`$, unchanged in $`F`$. The incidence columns of $`F`$ span exactly the vectors whose coordinate sum on every component is zero, a space of dimension $`s-c`$. An even cycle does not change this span, because a spanning tree already gives it.

Project each arm-star column to component sums. Define

```math
b_v=\bigl(
\#\{\text{arms of }v\text{ starting in }H_i\}
\bigr)_{i=1}^c\pmod3,\qquad
r_c=\mathop{\mathrm{rank}}_{\mathbf F_3}\{b_v:v\in P_0\}.
```

These are actual physical start counts, including repeats. The rank is exactly

```math
r=s-c+r_c,\qquad r_c\le c-1\quad(c\ge1).
\tag{SR17}
```

The inequality uses the three starts of each star. If $`c=0`$, then $`S_0`$ and $`P_0`$ are empty and all ranks are zero.

Combining SR8, SR10 and SR17, a sufficient condition for the complete packet is

```math
|P_0|>s-c+2r_c-e_{\mathrm{even}}.
\tag{SR18}
```

Consequently a minimum of $`\Psi`$ with $`R\subseteq U`$ forces the reverse inequality for **every** choice of good eligible candidates, their physical basin-entry arms, the selected domain and its permitted subgraph. Only at most three eligible core vertices need be discarded to obtain the arms.

For a connected selected tree, $`r_c=0`$ and $`|P_0|\ge s`$ forces augmentation. For a connected even unicyclic subgraph, $`|P_0|\ge s-1`$ suffices. These statements still require all three fixed arms of each candidate to be included. An odd cycle loses a permitted edge and receives no even-cycle improvement.

The actual component rank is not replaced by the number of components. Three starts in a single component give a zero quotient column; other arm choices can change the column rank. The basin construction removes the requirement that all three original exterior neighbours already be selected, but it does not force SR18. The selected domain and its odd cycles can be large, and component columns can be independent.

The earlier collective congruence result and the present sufficient condition have different conclusions: the former selects raw component totals at its numerical threshold; the latter, at SR18, constructs the complete packet and hence all Hall inequalities. Neither theorem presently forces SR18 or a packet in the retained source. No path-length bound, graph-order bound, boundary-response compression or unconditional upstream reduction follows.

## 8. Physical path columns remove relay-interior rank cost

The selected relay edges can be grouped into actual directed paths before forming the columns. This strengthens the sufficient criterion when long interiors are present. Every chosen path is unfolded into the original graph; no ordinary graph contraction or minimum-class return is asserted.

Retain the good candidates and three fixed arms from Sections 2–3. Choose a set $`V_*`$ of selected vertices avoiding $`q`$ and containing all selected arm starts. Choose physical directed paths in $`\Gamma[S\setminus\{q\}]`$ with endpoints in $`V_*`$, each containing at least one physical edge. Their interiors are pairwise disjoint and avoid $`V_*`$; distinct paths share only endpoints and no edge. Closed directed paths based at one endpoint are allowed, with no other repeated vertex.

Let $`K_*`$ be the endpoint multigraph with one edge per path. Its loops and parallel edges record distinct physical paths, not new edges of $`\Gamma`$. At every endpoint its indegree is at most the original indegree, hence at most one. It is therefore a pseudoforest with directed cycles in distinct components. A loop has path-column cycle length one, and opposite parallel paths give length two.

Put $`t=|V_*|`$, let $`c_*`$ count its components, and let $`e_*`$ count cycles with an even number of **path columns**. Omit one permitted path column from each odd cycle to form $`F_*`$. Components remain unchanged and
```math
|E(F_*)|=t-c_*+e_*.
\tag{PC1}
```
All omitted paths and their unused incidences remain in the physical graph.

Use the same whole-arm-star columns at their selected starts and one column $`e_x-e_y`$ for each permitted physical path from $`x`$ to $`y`$. The odd loop columns have been omitted. If their span rank is $`r_*`$, the sufficient condition is
```math
|P_0|+|E(F_*)|>2r_*.
\tag{PC2}
```

Indeed the augmentation product vanishes as in Section 5. Unfold a star-free zero-sum subset into its complete paths. Its interior divergences are zero, and at endpoints SR4 makes them zero or three. Integer summation makes all of them zero. The physical subgraph is Eulerian with indegree at most one, so it is a union of complete cycles; equivalently, the endpoint subgraph is a union of the even cycles of $`F_*`$. Atomic path selection prevents a partial cycle. The signed coefficient counts columns, not physical edges, so these neutral subsets contribute exactly $`2^{e_*}\ne0`$ in $`\mathbf F_3`$.

A zero-sum subset containing a star therefore exists. Unfold both its paths and its whole arm-stars. Selected path interiors are not arm starts; arm interiors are unselected. Their disjointness preserves every physical edge and makes all these interiors one-in, one-out. The endpoints have divergence zero or three, while the chosen $`P`$ vertices have divergence minus three and use all original ports. Hence $`|Q|=|P|>0`$. Remove isolated neutral cycle components. The result satisfies SR14 and the literal two-colour DR theorem, including
```math
\Delta\Psi\le-2(c_P+|T_U|)\le-2.
\tag{PC3}
```
It also satisfies every outside Hall inequality SR16.

The permitted path columns span the vectors with zero coordinate sum on each endpoint component. Let $`r_{c,*}`$ be the rank of the three arm-start counts on these actual components. Then
```math
r_*=t-c_*+r_{c,*},\qquad
|P_0|>t-c_*+2r_{c,*}-e_*
\quad\Longrightarrow\quad\text{a complete relay packet}.
\tag{PC4}
```
The right side counts retained endpoints, not the physical vertices inside paths. At a full-class potential minimum its strict inequality is impossible for every permitted physical path system.

To construct such a system from the selected graph $`H`$ of Section 4, let $`A_*`$ be its distinct arm starts and put $`a=|A_*|`$. Discard components with no arm start. Repeatedly remove a leaf that is not an arm start, together with its permitted edge. These are packet omissions only. The resulting physical graph $`K`$ has the same starts and one surviving component for every original component containing a start. Every leaf is an arm start.

A tree component has one indegree-zero root, because its edge count is one less than its order and every indegree is at most one. Retain all arm starts, all vertices of degree at least three, and also the root if its degree is two. Every other degree-two vertex is one-in, one-out and lies on a maximal directed path between retained vertices. **The degree-two root has two outgoing edges and must not be suppressed through.** Degree-one vertices are already retained as starts; a single-vertex component is also retained.

In a unicyclic component every vertex has indegree one. Retain all starts and all vertices of degree at least three. The other vertices have degree two and lie on directed paths. At least one vertex is retained. When just one retained vertex lies on the cycle, that cycle becomes a closed physical path based there. These constructions meet all the hypotheses above.

Here are the precise endpoint counts. A nontrivial tree component with $`a_i`$ starts has $`l_i\le a_i`$ leaves and
```math
\sum_{\deg_K(v)\ge3}(\deg_K(v)-2)=l_i-2.
```
It has at most $`a_i-2`$ branch vertices. Counting starts, branches and at most one additional degree-two root gives
```math
t_i\le2a_i-1\qquad\text{for a tree component}.
\tag{PC5}
```
This also holds for a single vertex, where $`t_i=a_i=1`$.

For a unicyclic component the same degree-excess sum is $`l_i`$. Its branch count is at most $`l_i\le a_i`$, including the case of a cycle with no pendant tree. Thus
```math
t_i\le2a_i\qquad\text{for a unicyclic component}.
\tag{PC6}
```
If $`c_T`$ and $`c_U`$ are the surviving tree and unicyclic component counts, then
```math
t\le2a-c_T,\qquad c_*=c_T+c_U.
\tag{PC7}
```
All other physical incidences at every path interior remain. This does not bound their number.

For a pruned tree, suppressing $`b`$ non-start, degree-two non-root interiors lowers both the permitted-column count and the incidence rank by $`b`$. The component partition and arm-count rank do not change. The right side of the sufficient threshold therefore drops by exactly $`b`$. This is stronger than assigning a separate column to every physical edge.

For a unicyclic component the even-cycle term must be recomputed in path columns. If an even physical cycle becomes an odd endpoint cycle, its bonus is lost; the opposite parity change gains that bonus. The old physical parity must not be silently retained. Omitting one path of an odd endpoint cycle remains valid.

For example, a connected selected tree skeleton forces a packet when $`|P_0|\ge t`$; the endpoint bound makes $`|P_0|\ge2a-1`$ sufficient independently of physical path lengths. When all arms start at one vertex, a single whole star already gives the direct minus-three/plus-three packet, consistent with $`a=t=1`$.

The bound $`a\le3|P_0|`$ does not force PC4: the starts can be distinct, retained paths can branch, and the component columns can have large rank. No negative-family or criticality argument has yet excluded those cases. The result removes selected path-interior cost from a genuine packet criterion; it gives neither a forced packet nor an order bound.

The [weighted rooted-basin continuation](WEIGHTED-ROOTED-BASIN-TENSORS.md) permits normalized sums of actual active basin states, including full quintic merges. Higher augmentation order can strengthen the physical packet threshold. Its port-overlap connectors form path forests at a potential minimum, and selected directed paths cannot reconnect a connector component; its incoming-basin continuation retains those physical incidences with a two-state transfer, while disconnected overlaps and the actual boundary-support rank remain open.

## Written-proof review

The author wrote and read the complete selected-star augmentation SA1–SA9 and basin extension BA1–BA8. The coordinating and independent five-flow reviewers read both actual proofs and the saved DR/OF dependencies and passed them. Their reviews cover the selected owner profiles, disjoint physical basins, three exceptional candidates, signed even-cycle coefficient, exact component rank and full two-colour packet reconstruction. The present note combines those proofs. The author and both reviewers then read the complete saved proof and both navigation diffs and passed the final package. No numerical test or formal verification is claimed.

The author and both reviewers subsequently read the complete physical path-column proof PC1–PC8 and passed its literal lift, path-column parity, mandatory directed-root guard and pruning counts. Every permitted path has positive physical length. Section 8 retains that proof. The author and both reviewers then read the complete saved addition and both file diffs and passed the updated proof and navigation.
