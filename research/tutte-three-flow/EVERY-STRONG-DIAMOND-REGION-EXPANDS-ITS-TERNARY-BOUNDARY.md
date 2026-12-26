# Every strongly connected diamond region expands its ternary boundary

A directed diamond has two ternary input currents at its spines and two output currents at its ears. All five edges inside the diamond must carry nonzero currents. Join ears to spines to form a finite directed network, leaving $t$ labelled inputs and $t$ labelled outputs. Call a region strong if its directed network is strongly connected and has at least two sites. Inputs and outputs themselves can vanish. For a set $X$ of input words of fixed total $s\in\mathbb F_3$, let $N(X)$ contain all physically obtainable output words.

**Every nonempty proper subset of a fixed-total fiber strictly expands in one pass through any strong region.** This requires only strong connectivity. In particular it holds when the input and output contacts cannot be linked by vertex-disjoint paths. For $t\ge2$, put $h=t-1$ and
```math
 D=(4h^2+6h)5^{\lceil\log_2 h\rceil}.
```
At most $2\lceil(14D+1)h\log 3\rceil+2$ successive strong regions on $t$ wires suffice to realize **every** balanced input and output word, for any intervening permutations. The bound is uniform in their orders and their numbers of unavoidable shared path sites. The bound is $O(t^{3+\log_2 5})$. [Physical diamond table and the original linkage criterion](ACYCLIC-DIAMOND-REGIONS-IN-A-MINIMUM-THREE-FLOW-COUNTEREXAMPLE.md).

## The obstruction to linking all contacts

Put current one on every ordinary arc and external wire, as an auxiliary nonnegative integer routing. Each site has two units entering and two leaving. Remove the arcs of a directed cycle while the positive ordinary support has one. Every step preserves the two exterior words and conservation, so the remaining arcs give an acyclic routing of all contacts with each ordinary arc used at most once. Pair the entering and leaving units at each site in arbitrary order. The resulting $t$ named paths can share a site, where each uses a different entering and leaving slot. The unused arcs are balanced at every site.

There is a precise obstruction if vertex capacity one is imposed. Let $k$ be the maximum number of vertex-disjoint paths from the input contacts to distinct output contacts, with arbitrary pairing. In a strong region the input owners are distinct, as are the output owners. An owner of both types gives an eligible one-site path. By Menger's theorem $k$ is the minimum number of sites whose deletion destroys all input-to-output paths, including paths whose first or last site is deleted. Choose such a minimum separator $S$. In the remaining network, let $A$ be the sites reachable from surviving inputs and let $B$ be the rest. There is no arc from $A$ to $B$, every surviving input lies in $A$, and every surviving output lies in $B$. With $e(U,V)$ the number of arcs from $U$ to $V$,
```math
 2k-t=e(S,S)+e(B,S)+e(S,A)+e(B,A).
```
Indeed the input count of $S$ plus $e(A,S)+e(B,S)+e(S,S)$ equals $2k$. The all-unit routing on $A$ gives $e(A,S)$ equal to its input count plus $e(B,A)+e(S,A)$. If $k<t$, both $A$ and $B$ contain a surviving contact. Strong connectivity requires at least one unit on the right. For $t\ge1$ this gives $k\ge\lceil(t+1)/2\rceil$. If $2k-t=1$, there is exactly one return arc from $B$ to $A$: a return from $B$ through $S$ would need two of the counted arcs. There are no arcs inside $S$, from $B$ to $S$, or from $S$ to $A$. After exposing the single return wire, the other connections pass in order from $A$ through the independent sites of $S$ to $B$.

## What almost-constant boundary size implies at a crossing

Label the exterior words by the paths of a chosen acyclic routing. Set all unused currents to zero. In topological order, an unvisited site has zero contact currents, a singly used site passes its path value unchanged, and a doubly used site applies the full diamond table to its two named wires. At a double site the input pair $a,b$ can give any output pair $c,d$ with $c+d=a+b$, except that $a=b$ prohibits two nonzero outputs. The table contains both invertible maps
```math
 T_{PQ}x=x+(e_P-e_Q)x_P,\qquad T_{QP}x=x+(e_Q-e_P)x_Q .
```
Here the coordinates are identified by the chosen pairing of the two paths. The map $T_{PQ}$ sends currents $a,b$ to $-a,b-a$. [Derivation from the five physical edge currents](FOUR-CONTACT-DIAMOND-REDUCTIONS-WITH-THREE-BARE-EDGES.md#a-diamond-with-four-exterior-contacts).

For any subset of the three ordered pairs of a given total, its cardinal gain in this one-site transfer bounds the number of original pairs lost from the set. For total zero an individual pair can always reappear unchanged. At nonzero total the only possible loss is an isolated equal pair $(a,a)$: its two different output pairs replace one word by two. If another pair was present the full fiber is obtainable. Summing over the other fixed wire coordinates gives the same bound for any named frontier.

Write $\Delta=|N(X)|-|X|$. Each frontier cardinality of the acyclic routing is nondecreasing, and the final frontier is contained in $N(X)$. At any intermediate frontier $X_F$, with gain $d_F=|X_F|-|X|$, the preceding losses telescope to
```math
 |X\setminus X_F|\le d_F\le\Delta,\qquad
 |X_F\setminus X|\le 2d_F,\qquad |N(X)\setminus X|\le2\Delta .
```
For the last inequality compare $N(X)$ with the final acyclic frontier: the uncovered part has size $\Delta-d_{\rm end}$.

At each double site choose one of its two physical invertible maps. For any composition $U$ of these choices up to a given frontier, $UX\subseteq X_F$, so $|UX\setminus X|\le2\Delta$. For any composition $V$ after a given frontier, $VX_F\subseteq N(X)$ and therefore $|VX\setminus X|\le3\Delta$. These estimates also hold for the inverse displacements because the maps are permutations. They are independent of the number of crossings along the paths.

## Strong connectivity supplies the missing transfers

Group the named paths by the equivalence relation generated by meeting at a double site. Different groups form separate parts of the acyclic routing, with no shared sites or used arcs between them. For each crossing of $P,Q$, insert both directed arcs $P\to Q$, $Q\to P$ in an auxiliary graph on path labels. Also insert an arc $P\to Q$ when they lie in distinct groups and there is a directed connector whose interior avoids every named path. Its first and last sites are singly used. At a doubly used site every incident slot already belongs to the acyclic routing. The auxiliary graph is strongly connected: record the successive groups visited along any directed walk between occupied sites, and use the bidirectional crossing arcs within each group.

For every auxiliary arc $P\to Q$, there is a one-pass native bijection $VT_{PQ}U$ with $U,V$ of the preceding prefix and suffix types. At a crossing simply choose the indicated map. For a connector, schedule the two distinct acyclic groups up to its departure and arrival sites before processing either site. Treat these sites together, then finish each group. This is possible because the groups have no mutual order constraints in the acyclic routing. Send only $-x_P$ along the connector from the value on $P$ at this frontier. Its interior sites each have a single transit. At departure the outgoing value on $P$ becomes $-x_P$ and at arrival the value on $Q$ becomes $x_Q-x_P$. The other unused arcs remain zero. Thus the modified map is physical, even though the original region may have arbitrarily many directed cycles.

For equal-cardinality sets let their distance be half the size of their symmetric difference. This distance is unchanged by simultaneous permutation. Since $VT_{PQ}UX\subseteq N(X)$, its distance from $X$ is at most $2\Delta$. Adding the prefix and suffix displacements gives
```math
                         |T_{PQ}X\setminus X|\le7\Delta .
```
In particular, a set with zero gain is invariant under every auxiliary reflection.

On any strongly connected graph of label reflections, the word-diameter argument gives every map $(v,s)\mapsto(Mv+bs,s)$ within $D$ generators, where $v$ lists the first $h$ coordinates, $M$ is invertible and $b$ is arbitrary. It uses the identity $T_{PR}=(T_{PQ}T_{QR})^2T_{PQ}$ along a directed path, then row operations on $v$. The group is transitive on a nonzero-total fiber and on the nonzero words of total zero. [Explicit word bound and row operations](ACYCLIC-DIAMOND-REGIONS-IN-A-MINIMUM-THREE-FLOW-COUNTEREXAMPLE.md#a-full-boundary-from-successive-strongly-connected-regions).

If $\Delta=0$, invariance under permutations of this group together with the last frontier inequalities gives $N(X)=X$. At total zero a physical transfer from zero to a nonzero opposite pair, and from any word to zero, is always available by the strong-region two-output theorem. Thus a nonempty proper fixed-total subset cannot have zero gain. With $t=0,1$ each fixed-total fiber of words that occurs is a singleton and already has its full response.

For the quantitative estimate take $X=S$ in the nonzero-total orbit $O$, and $`X=\{0\}\cup S`$ for $S$ in the orbit of nonzero words of total zero. Transitive averaging and telescoping through a group word give
```math
                 7D\Delta\ge |S|\bigl(1-|S|/|O|\bigr).
```
In the second case zero remains available, so the increase in the number of obtainable nonzero words is exactly $\Delta$. One initial section guarantees both zero and some nonzero word at total zero by the two-output theorem. The occupied part grows by a factor at least $1+1/(14D)$ until it occupies half the orbit. After that the missing part shrinks by a factor at most $1-1/(14D)$. Since $|O|\le3^h$, the stated serial bound follows. Arbitrary permutations between sections preserve fixed totals and cardinalities.

## A one-pass test using directed cycles through the exits

Fix any balanced boundary word on a strongly connected region of at least two diamonds. **It extends if all but at most one of its nonzero exits can be assigned to distinct vertex-disjoint directed cycles through their owners.** This condition allows arbitrarily many nonzero exits in one region.

Keep the assigned cycles and contract each to one vertex in the incidence digraph. If there is an unmatched exit, root a spanning tree at its diamond or at the contracted cycle containing that diamond. Otherwise choose any root. Direct the tree toward its root using arcs of the contracted digraph, which is strongly connected. Keep the cycle arcs and the one selected arc on each tree link, and give every other internal arc current zero. The current leaving a subtree is the sum of its prescribed inputs minus its prescribed outputs. These currents conserve the total at every contracted vertex, including the root by boundary balance.

Each singleton diamond has at most one possibly nonzero output, namely its outgoing tree arc or the unmatched true exit if it is the root. The physical diamond gate accepts every such balanced transfer. A nonroot cycle has at most one assigned true exit and one outgoing tree arc. A root cycle may instead have two true exits. For fixed other inputs and outputs at the successive cycle sites, conservation determines all cycle currents up to one additive shift. A site with a zero other output accepts every shift. At any other site, equality of its two inputs can rule out at most one of the three shifts. With at most two such sites, a shift survives. The cycle choices are independent because their connecting tree currents have already been fixed. This also covers an empty set of nonzero exits.

For the native consequence, contract the physical region in a minimum, choose any three-flow of the smaller graph, and give arbitrary nonzero currents to the removed edges outside the selected diamonds. An exposed physical site can belong to more than one diamond. Put its entire remaining demand on one exposed spine whenever it has one. Let $L$ consist of the physical sites with nonzero remaining demand and only exposed ears. For any packing of vertex-disjoint directed cycles, join a site of $L$ to each cycle containing a diamond with an ear exposed there. Matching all but one member of $L$ would give the preceding lift: choose the matched ears, and put the possible last demand on any ear at its site. Therefore for every packing there is a subset $S$ of these physical sites with
```math
                             |N(S)|\le |S|-2 .
```
Indeed, adjoining one right vertex adjacent to all of $L$ converts the stated matching problem into Hall's condition. In particular, if there are exactly three such sites, no two disjoint directed cycles can pass through ear owners of two different sites. The theorem gives a sufficient test for a single region; failure of the matching test alone does not decide its boundary support.

## A bounded number of strong regions in the physical minimum

Let $G$ be a simple quintic graph of minimum order among all four-edge-connected loopless multigraphs with no nowhere-zero three-flow. Let $t$ be the number of inputs of its entire directed diamond network; the number of outputs is also $t$. **If $t\ge1$, contracting every strongly connected component in the directed network leaves at most**
```math
                       176+\frac{3^{2t-1}-3^t}{2}
```
**component sites, each with at most $t$ input and $t$ output contacts.** No restriction on the directed circuits, tree width or full contact linkage is required.

Process components in topological order, retaining the complete relation between the original $t$ inputs and the $t$ frontier currents. At a nontrivial strong component, sort rows by the original input word, the current wires outside the component and the total current within it. Every nonempty proper input fiber gains at least one. If the relation does not grow all those fibers are empty or full. Replacing the component by a single junction accepting every balanced local word then gives exactly the same frontier. In the original physical graph, contract all of its diamond vertices and discard loops. All cuts of the smaller graph lift, so it has a three-flow by minimality. Restore removed edges outside the selected diamonds with arbitrary nonzero currents. Assign their remaining local physical demands to the appropriate contacts; demands at a common physical site need only add up to its required divergence. This is a balanced junction word. The prefix equivalence restores the original graph, a contradiction. A component with no external wires cannot avoid the same contradiction since its unique word is realized. Thus for the case $t=0$ no nonempty diamond network is possible in this minimum.

Every nontrivial component therefore increases the global relation; all except at most 176 singleton diamonds do so by physical smoothing. Each increase costs at least two by sign reversal, starting at $3^t$ diagonal pairs and ending at no more than $3^{2t-1}$ balanced pairs. This gives the displayed bound. A component can use no more inputs than the whole frontier. If $q$ counts bare edges and $k$ the nonempty components of the triangle-edge union, then $t\le11q-21k$, and the nondiamond banks have total order at most $18q-42k$. This bounds both the number of remaining strong-region interfaces and their individual numbers of contacts solely in terms of the native bare edges. It gives no bound on the order of a single strong component. [Native smoothing, contact counts and the independent order bound for components made of rings](ACYCLIC-DIAMOND-REGIONS-IN-A-MINIMUM-THREE-FLOW-COUNTEREXAMPLE.md).

In the exact replay, two directed binary trees meet at an independent middle layer. Their three, four or five external contacts cannot all be routed on disjoint vertices. Each of the 24 tested regions realized all its balanced boundary pairs in a single pass. A separate check excludes parallel incidence arcs and directed circuits of length at most three in these fixtures. Two further fixtures compare 900 assignments from the cycle-packing test against their exact physical tables for every balanced input. They include a shared ear site, an unmatched exit on a root cycle, and an unmatched exit on a root singleton. [Exact separator, arc routing and transfer checks on regions without full vertex-disjoint linkage](verify_unlinked_diamond_regions.py).
