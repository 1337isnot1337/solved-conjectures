# Many short induced cycles with a connected common exterior

[Issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296) · [Sources, overlap and checks](FRONTIER-SOURCES.md) · 12 December 2026

**Working partial result.** Call a graph free if it contains no simple cycle of length $`2^j`$ for $`j\ge2`$. All graphs are finite and simple. The question of Erdős and Gyárfás is whether there can be a nonempty free graph of minimum degree at least three.

**Packing theorem.** There are absolute constants $`b,L`$ and $`\varepsilon>0`$ with the following property. In a nonempty connected free graph $G$ on $n$ vertices, prescribe at most $`\varepsilon n`$ vertices to be kept, including all vertices of degree below three. One can delete at least $`\varepsilon n`$ pairwise vertex-disjoint induced cycles of length at most $L$, using only vertices of degree at most $b$ and avoiding the prescribed vertices. There are no edges between the cycles. What remains after **all** deletions is nonempty and connected.

We use the argument of Nostos's [Theorem B](https://zenodo.org/records/24635956) as a written input giving a linear packing of disjoint short cycles, including a small change to allow defects. The division into small pieces and bounded annuli takes inspiration from [EvanDashRust's packing proof](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/PhysicalPeripheralPacking.md) for individual connected complements under 3-connectivity. The route to a connected common exterior uses a separate bound on the size of a graph in which every tree connecting prescribed vertices meets every cycle. The constants below are intentionally loose. The proof gives no common simple cycle traversing the packed cycles. Their independent length choices cannot yet be added on a single simple route in general.

## A tree and a disjoint cycle

Fix a constant $`d\ge 2`$ such that every free graph has at most $d$ times as many edges as vertices. Such a constant follows from [Liu and Montgomery, Theorem 1.1](https://arxiv.org/abs/2010.15802) since their interval of even lengths contains a power of two for sufficiently large average degree. We use this bound also for graphs on terminal sets obtained by projecting paths.

Put
```math
 A=10d+6,\qquad B=94+42A,\qquad C=(1+3d)B+6A .
```

**Lemma 1.** Let $H$ be a connected free graph. Let $S$ be a nonempty set of $s$ vertices containing every vertex of degree below three in $H$. If $`|V(H)|>Cs`$, some tree containing $S$ is vertex-disjoint from some cycle in $H$.

In this lemma alone, if $H$ is a subgraph of a counterexample of minimum order among all counterexamples, one can take $d=2$ and $C=8458$. Indeed every smaller free graph is 2-degenerate, and the nonempty path projections used below have strictly fewer vertices than the counterexample.

**Proof.** Suppose there is no such tree and cycle. Take a tree $T$ of minimum order containing $S$. Its complement $`F=H-V(T)`$ is a forest. More generally, whenever a replacement gives a connected subgraph containing $S$, the vertices left outside it induce a forest. The case $s=1$ is immediate. A nonempty forest off a singleton has a vertex of degree at most two in $H$. Hence assume $`s\ge2`$.

Mark the vertices of $S$ and all vertices of tree degree different from two. Every leaf of $T$ belongs to $S$, so there are at most $2s-2$ marks. The paths between consecutive marks, called links, number at most $2s-3$. Write a link as $`Q=q_0\ldots q_h`$, and call $`\min(i,h-i)`$ the depth of $`q_i`$ on the link.

We will use three consequences of minimality and the assumption on cycles.

1. Each link is geodesic in $H$. A shorter route between two of its vertices would allow us to discard the intervening internal vertices. More generally an internally off-tree path of length $k$ from $`q_i`$ at depth greater than $k$ to the tree must end on $Q$. Otherwise remove the part from $`q_i`$ to the end of $Q$ on the side of the new contact and reconnect by the new path. This saves vertices. In particular, a vertex at depth at least two has a neighbor in $F$.
2. An off-tree detour between positions $i<j$ of $Q$ can replace the portion between them. The same applies from position $i$ to a tree vertex on the side of $`q_0`$ or $`q_h`$, replacing the part up to that end. A cycle disjoint from the resulting connected subgraph containing $S$ is impossible. Here a side includes its corresponding endpoint.
3. Internally vertex-disjoint paths of a fixed length two or four with ends in a set $X$ and interiors outside $X$ give at most $`d|X|`$ paths, provided each has different endpoints. Two copies of an endpoint pair would give a 4- or 8-cycle. On projecting the paths to edges on $X$, every simple cycle lifts with length multiplied by two or four. Thus the projection is free. This is the dyadic path projection used, for example, by Nostos in Appendix B.

### Leaves of the outside forest

Let $l$ count the vertices of degree zero or one in $F$. We prove $`l\le As`$. Each such vertex has at least two neighbors on $T$. The tree vertices within depth two of link ends number at most $10s$, including the marks. Vertices with all their tree neighbors in this set contribute at most $10ds$ by projecting a two-edge path through each.

If one tree neighbor is at depth at least three, all tree neighbors are on the same link and within a span of two positions. A pair at distance two would give a 4-cycle. Thus the vertex is a leaf in $F$, adjacent on $T$ to exactly $`q_a,q_{a+1}`$. This gives a triangle. No two leaves use the same pair, again by exclusion of 4-cycles.

We claim there cannot be two such leaves on a link with starts $`a<b`$ and $`b\ge a+3`$. We prove the claim for any two leaf triangles with all four tree vertices strictly internal to the link. Consider an off-tree neighbor of $`q_{a+2}`$, which exists by its depth. Its component $W$ in $F$ can attach to $T$ only at strictly internal vertices of $Q$. Indeed a route from $`q_{a+2}`$ through $W$ to the left side would bypass the first triangle, and one to the right would bypass the second. Neither leaf could be internal on such a route, since it is a leaf in $F$ and neither of its tree neighbors is a route endpoint.

Here is the structure of **any** component $W$ all of whose tree contacts are strictly internal on $Q$. It cannot be an isolated vertex, as three contacts within a span of two give a 4-cycle. Every leaf has exactly two consecutive contacts. Take leaves with first and last starts $`u<v`$. The detour through the unique path in $W$ between them from $`q_u`$ to $`q_{v+1}`$ would bypass the triangle of any other leaf with intermediate start. Such a leaf cannot be internal on the path. This excludes every third leaf of $W$ and also intermediate leaf starts from any other component. Thus $W$ is a path $`w_1\ldots w_m`$, ordered from the first leaf to the last. Every contact is in $`[u,v+1]`$. A contact farther left on an internal path vertex would let us bypass the first leaf triangle by continuing to the last leaf and exiting at $`q_{v+1}`$. The other direction is symmetric.

Every $`w_i`$ needs a tree neighbor. The only possible contact of $`w_2`$ is $`q_{u+3}`$. The distance from $`q_u`$ is at most three by the route through $`w_1,w_2`$, and each of the first three positions gives a 4-cycle. In particular $m>2$. The same position $`u+3`$ is the only possible contact of $`w_3`$. It is within distance four of $u$, cannot repeat either contact of $`w_1`$ at distance two in $W$, and cannot sit one position from the contact of $`w_2`$. In particular $m>3$. Reversing the argument shows that $`w_{m-1},w_{m-2}`$ have only the contact $`q_{v-2}`$.

We have $`v\ge u+2`$. If $v=u+2$, the two forced pairs of path vertices cannot overlap, so $`m\ge6`$. There are two internally disjoint four-edge paths from $`q_u`$ to $`q_{u+3}`$, through the first three and the last three path vertices respectively. This gives an 8-cycle.

If $`v\ge u+3`$, apply the same bypass observation to $`q_{u+2}`$ and the two leaf triangles of $W$. Each off-tree neighbor of $`q_{u+2}`$ lies in a component with all contacts strictly internal on $Q$. It has to be $W$ itself. Indeed, for any two such components the intervals of their first and last **starts** are disjoint, since no intermediate start is possible and starts are unique. Their contact intervals can therefore share at most an endpoint. Now the neighbor of $`q_{u+2}`$ on $W$ is some $`w_i`$ with $`i\ge4`$. From there follow the path to $`w_m`$ and exit at $`q_{v+1}`$. This bypasses the triangle on $`w_2,w_3,q_{u+3}`$, a contradiction.

Thus the two separated leaf starts cannot occur. At most three starts per link are possible for leaves reaching depth at least three, proving $`l\le(10d+6)s`$.

### Paths of vertices of forest degree two

There are at most $2l$ vertices of $F$ of degree different from two, by the degree sum in each tree. The forest vertices of degree two form at most $2l$ path components, as is seen by suppressing them in $F$. Each of their vertices needs a tree contact.

Call a contact deep if its depth is at least four. In one of these paths consider a maximal run of successive vertices with deep contacts. Choose one deep contact $`q_{a_i}`$ of each vertex $`z_i`$ of the run. All chosen contacts are on one link, since two consecutive ones can be joined in three edges off the tree. Every other contact of a run vertex is on the same link, differing by at most one from its chosen label by the two-edge argument.

We show that the chosen indices in a run have span at most 16. Write $`D_i=a_{i+1}-a_i`$. The only increments are $`0,\pm2,\pm3`$, by geodesicity and the 4-cycle exclusion.

* Two successive zero increments would give a 4-cycle. Two successive nonzero increments must have opposite signs and distinct magnitudes. Equal and opposite increments give a 4-cycle. A sum of absolute value at least four would either shortcut $Q$ or close an 8-cycle using the four-edge detour.
* Three successive nonzero increments are impossible. In that case $`a_i,a_{i+1},a_{i+2},a_{i+3}`$ are distinct and the first and third are consecutive positions, as are the second and fourth. The two three-edge paths through $`z_i,z_{i+1}`$ and through $`z_{i+2},z_{i+3}`$ close an 8-cycle using the two edges of $Q$.
* A zero increment gives a triangle at position $p$, on two consecutive run vertices. Neither can have another contact, since it would be next to $p$ on the link and would give a 4-cycle. On either side of these two vertices along the run, all contacts are weakly on one side of $p$. Indeed contacts strictly straddling $p$ on the same remaining piece would allow a detour bypassing the triangle.

Between successive zero increments there must therefore be just one nonzero increment. Two would put the intermediate label strictly outside the interval of the two triangle positions, contradicting the last observation for one of the triangles. Thus from the first to the last zero pair all run vertices come in triangle pairs, with successive triangle positions differing by two or three. No such step can jump over another triangle position occurring anywhere in the run. Both ends of that step would lie on the same remaining piece for the jumped triangle and straddle its position. Consequently the distinct triangle positions in sorted order have gaps at least two.

Let $p<q$ be the extreme triangle positions if there are at least two distinct ones. Use one occurrence of each to make a detour from $`q_p`$ to $`q_q`$ along the run, taking the full two pairs at its ends. No interior tree position strictly between $p$ and $q$ missing from the triangle positions can have a neighbor on this detour off the tree. Each such missing position requires an off-tree neighbor.

After deleting the detour's off-tree portion, at most two components of its original forest tree remain, since every deleted vertex had forest degree two. Each component can have at most one edge to positions strictly between $p$ and $q$. Otherwise after the detour the unused vertices would contain a cycle, even if the two edges have the same contact on the link.

No other forest tree can supply a neighbor to a missing position. If one did, all its contacts would have to lie in $`[p,q]`$. A contact anywhere else on $T$ would give a detour bypassing the triangle at $p$ or at $q$. Such a tree cannot be isolated at a single vertex, as there cannot be three contacts on $Q$ from one vertex. Each of its two or more leaves has two consecutive contacts and so uses at least one position strictly between $p$ and $q$. This again leaves a cycle outside the tree with the detour.

Thus there are at most two missing positions, so $`q-p\le4`$. The same span bound is automatic for a single triangle position. The prefix and suffix each have at most two nonzero steps, each of size at most three. This proves the bound of 16 on the whole span. With no zero increment there are at most two steps altogether.

If the run has a neighbor outside it on the same forest degree-two path, that neighbor has a tree contact, necessarily at depth at most three. It is on the same link and within three positions of a chosen label of the run. All contacts of the run then have depth at most $6+16+1=23$. Otherwise the whole path has deep contacts and they use at most 19 positions, including alternative contacts.

### Counting the vertices

Every tree vertex at depth at least 24 needs a forest contact. A forest vertex of degree different from two can serve at most two such positions, again by the two-edge argument. The vertices at depth below 24, including marks, number at most $`2s+46(2s)=94s`$. Hence
```math
 |V(T)|\le94s+2(2l)+19(2l)\le Bs .
```

On each path of forest degree-two vertices, group consecutive triples from one end, leaving at most two vertices unused. Attach the first and last vertex of each triple to the tree. A common endpoint would close a 4-cycle, so we obtain internally disjoint paths of length four with different ends on $T$. Projection bounds the number of triples by $`d|V(T)|`$. Consequently
```math
 |V(F)|\le2l+2(2l)+3d|V(T)|,\qquad
 |V(H)|\le(1+3d)Bs+6As=Cs .
```

This proves Lemma 1.

## From many individual cycles to a common exterior

**Lemma 2.** Let $H$ be connected, with a nonempty set $S$ containing all vertices of degree below three. Suppose there is no 4-cycle. Let a cycle $Z$ miss $S$, with all of $S$ in one component $R$ of $`H-V(Z)`$. Then there is an induced cycle disjoint from $R$ whose deletion leaves $H$ connected.

**Proof.** Among cycles avoiding $R$, take one $D$ maximizing the order of the component $U$ containing $R$ after deletion. It is induced, since a chord allows a smaller cycle still avoiding $U$ and we may minimize length to break ties. If another component $W$ exists, it is a tree. A cycle in $W$ would free the whole of $D$ for $U$. This tree has at least three distinct attachments to $D$. A singleton needs three, and if a nonsingleton had only two, both leaves of a longest path would reach both attachments, giving a 4-cycle.

Choose a vertex of $D$ adjacent to $U$. Two attachments of $W$ avoid it. Join them through $W$ and use the arc of $D$ missing the chosen vertex. This cycle frees the chosen vertex for $U$, a contradiction. This is a relative form of the bridge maximization argument of Bondy and Vince.

**Lemma 3.** Fix $`0<\alpha\le1`$ and an integer $k$. There exist constants $L$ and $`\eta>0`$ as follows. Let $H$ be connected and free, of order at most $n$, and let $S$ contain every vertex of degree below three, with $`1\le |S|\le\eta n`$. If $H-S$ contains at least $`\alpha n`$ vertex-disjoint cycles of length at most $k$, then some induced cycle in $H-S$ of length at most $L$ has connected complement in $H$.

**Proof.** Fix a root in $S$. For each of the given cycles $D$ let $`W_D`$ consist of its vertices and all components of $`H-V(D)`$ except the one containing the root. Its only vertices that can have neighbors outside $`W_D`$ belong to $D$. Both $`W_D`$ and its complement induce connected graphs.

The sets $`W_D`$ are laminar. A second disjoint cycle inside $`W_D`$ lies in a nonroot component, and its set is strictly contained in $`W_D`$ since the root reaches $D$ without meeting the second cycle. If each cycle is outside the other's set, all of $`W_D`$ can reach the root without meeting the second cycle, so the sets are disjoint. Form the inclusion forest and assign to each node its set minus the sets of its children. These assigned parts are disjoint, and each contains the node's entire cycle.

Take an integer $`r>2Ck`$, where $C$ is from Lemma 1, and put
```math
 K=\lceil 100r/\alpha\rceil,\qquad
 \eta=\alpha/(100r),\qquad L=K+k .
```

If a leaf set of size at most $K$ misses $S$, use Lemma 2 with its cycle and the root component. Otherwise the number $f$ of leaves is at most $`|S|+n/K\le 2\eta n`$. At most $2f$ nodes have other than one child. Discard these and all nodes whose assigned part meets $S$. What remains splits into at most $`3f+|S|`$ runs of consecutive one-child nodes. Indeed there are at most $f$ roots, at most $2f$ children of branching nodes in total and at most $`|S|`$ discarded one-child nodes. Split the runs into groups of $r$ successive nodes. Counting the discarded nodes and the final incomplete groups loses at most
```math
 2f+|S|+r(3f+|S|)\le(5+7r)\eta n\lt \alpha n/2 .
```
There are at least $`\alpha n/(2r)`$ groups, so in some group the assigned parts together have size at most $K$.

Let $D$ be its first cycle and $E$ the cycle of the child just below the last group node. The group parts together are $`W_D\setminus W_E`$. Let $J$ be induced by their union with $`V(E)`$. It misses $S$, has order between $r$ and $K+k$, and is connected. In fact every vertex of $`W_D\setminus W_E`$ can reach $D$ there by following a path to the root in the complement of $`W_E`$. The cycle $E$ has a neighbor outside $`W_E`$ and cannot have one outside $`W_D`$. All vertices of $J$ outside $D,E$ retain every neighbor in $H$.

Apply Lemma 1 in $J$ with terminal set $`V(D)\cup V(E)`$. Its order exceeds $2Ck$. The resulting cycle $Z$ misses a tree joining the two whole boundary cycles. Therefore every vertex outside $J$ lies in the root component of $`H-V(Z)`$. Vertices outside $`W_D`$ are on the root side and every component inside $`W_E\setminus V(E)`$ attaches to $E$. In particular the root component contains $S$. Lemma 2 now gives the required induced cycle, wholly within $J$.

### Allowing a small set of defects

Here is the precise change to Nostos's proof. There are absolute constants $`\rho,c>0`$ and an integer $k$ such that a nonempty free graph on $n$ vertices with at most $`\rho n`$ vertices of degree below three has at least $cn$ vertex-disjoint cycles of length at most $k$. This input alone does not address the connected complement. Related small-subdivision estimates are noted in the [source ledger](FRONTIER-SOURCES.md).

In a spanning subgraph $J$ minimize the number of edges subject to retaining degree at least three at all originally nondefective points and retaining all original incident edges at the defective set $Z$. Every edge has an end of degree at most three. Use Nostos's Proposition 2.1 and the proof of Lemma B.1, with tolerance $0.001$ and its constants $`\gamma,K`$ for the incidence estimate. That estimate still holds in $J$ for sets $Y$ containing $Z$. To check this, in the proof of B.1 begin the enlargement at $Y$. The only initial edge bound needed is $`|E(J)|\le3n`$. All vertices outside the enlargements had degree at least three in $J$, so the marks, path exclusions, two-core argument and count (B.1) are unchanged. In the final incidence count, contribute at most three per vertex of degree **at most** three in $Y$. Every neighbor of a higher-degree vertex in $Y$ has degree at most three, and if outside the enlargement it had degree exactly three. This gives the same final upper bound in B.1.

Take $`0<\rho\le\min(10^{-4},\gamma/4)`$, and fix an integer $`b_0>24/\gamma`$. Choose $k$ larger than $K$ and both girth bounds in Proposition 2.1(2),(3), the latter with maximum degree $`b_0`$ and excess parameter $0.003$. If $`\gamma n/2`$ or fewer vertices hit all such short cycles in $J$, adjoin $Z$ and all vertices of degree above $`b_0`$. The set $Y$ obtained has size at most $`\gamma n`$ and degree sum below $0.001n$ by the estimate. Put $`x=\sum_v\max(0,d_J(v)-3)`$. The degree sum of $J$ is at least $`3n+x-3\rho n`$.

If $`x\le0.006n`$, delete at most $x$ edges to make $J$ subcubic, each time deleting an edge incident with a vertex of current degree above three. Deleting $Y$ as well leaves degree sum at least $`3n-x-3\rho n-0.002n>2.99n`$. Otherwise, deleting $Y$ alone leaves degree sum above $3.003n$ and maximum degree at most $`b_0`$. Both contradict Proposition 2.1 since no short cycle remains. Taking a maximal disjoint family now gives $`c=\gamma/(2k)`$.

### Proof of the packing theorem

Let $`c,k`$ be the constants just obtained. Decrease $c$ to at most one. Use Lemma 3 with $`\alpha=c/2`$. Choose an integer $b$ so large that $`2d/b\le\eta/8`$. Keep a fixed set $X$ consisting of all vertices of degree greater than $b$, the prescribed vertices, and one additional root if needed. For $`n\ge8/\eta`$ and at most $`\eta n/8`$ prescriptions, $`|X|\le3\eta n/8`$.

Suppose $Y$ is the union of the cycles chosen so far, $`H=G-Y`$ is connected and
```math
 |Y|\le \eta n/(4(b+1)).
```
Take $`S=X\cup(N_G(Y)\setminus Y)`$. As the cycles avoid $X$, $`|S|\le|X|+b|Y|\le\eta n`$. All vertices of $H$ outside $S$ retain their original degrees. At most $`|S|+|Y|\le2\eta n`$ of the original disjoint cycles are affected, so Lemma 3 applies. Its cycle can be deleted next, without touching the previous cycles or their neighbors. The root stays in the connected exterior. Since every deletion costs at most $L$ vertices, this gives at least $`\eta n/(4(b+1)L)`$ cycles.

For smaller orders increase $b$ and $L$ to at least $`\lceil 8/\eta\rceil`$ if necessary, and choose $`\varepsilon`$ positive and smaller than $`\rho`$, $`\eta/8`$ and $`\eta/(4(b+1)L)`$. There are no prescriptions at those orders. Deleting any one root leaves minimum degree at least two and hence a cycle. Lemma 2 with that root as the only terminal gives one induced cycle with connected complement, which suffices.

## Returns to a frontier

This part does not use the packing or a global expansion assumption. Let $U$ be a proper set of vertices of a connected graph $G$ of minimum degree at least three and with no 4-cycle. Suppose $`G[U]`$ is connected and contains a cycle. Write $`F=N_G(U)\setminus U`$ for the outer frontier. Suppose $`|F|\ge2`$ and, for every $`x\in U`$, every component of $`G-x`$ meets $F$ or lies entirely outside $U$. This holds in a 2-connected graph. In an order-minimal counterexample it holds whenever $`|U|\lt (|V(G)|-1)/2`$, by [Ducoffe and Dumitru, Theorem 2.3](https://arxiv.org/abs/2609.28594). In that size range the frontier also has at least two vertices.

**Lemma 4.** One can fix an induced cycle $D$ in $U$ before partitioning $F$ into any two nonempty classes. For each partition there are two vertex-disjoint paths from distinct vertices of $D$ to different classes, meeting $D$ and $F$ only at their respective ends and otherwise inside $U$. In fact the unavailable shifts on the cyclically indexed vertices of $D$ form a proper subgroup. A shift is available if some ordered pair at this shift has such paths.

Consequently one can insist on adjacent starts, or instead on starts splitting $D$ into arcs differing by one, two or four. The two choices of arc keep the same exterior contacts and the same two connecting paths.

**Proof.** In $`G[U\cup F]`$ add a fresh root linked to every vertex of $F$. Choose a cycle in $U$ maximizing the connected root side after deletion, breaking ties by shortest length. The argument of Lemma 2 works unchanged. Indeed any component outside that side and the cycle lies in $U$ and has full degree in the enlarged graph, and the replacement cycle avoids the entire root side. Thus all vertices off the chosen induced cycle $D$ can reach $F$ without using $D$.

Collapse each of the two classes of frontier vertices to an absorbing target. Delete all edges within $D$ and direct all other edges at its vertices outward. Edges inside $`U\setminus V(D)`$ can be used in either direction. Each potential start on $D$ reaches at least one target since the cycle is induced and the original degree is at least three. Two disjoint paths from the set of starts to the targets exist by vertex Menger. Indeed deleting one target leaves the other reachable by connectedness inside $U$ and truncation at the last cycle vertex. Deleting one vertex in $U$ still allows a surviving cycle vertex to reach some point of $F$ by the component assumption. Truncate at the last cycle vertex and first frontier point.

Call two starts incompatible if they do not admit such a disjoint pair, including a start paired with itself. This is an equivalence relation. Given disjoint routes at $u,v$, follow any route from a third start until it first meets one of the two, possibly at the absorbing target. Continue along the route met. The third start is therefore compatible with at least one of $u,v$, proving transitivity of incompatibility. This is the elementary parallel-class argument for a loopless linkage matroid.

Write $`t=|V(D)|`$. A shift $a$ is unavailable precisely if every index is equivalent to its translate by $a$ in $`\mathbb Z/t\mathbb Z`$. These shifts are closed under addition and negation, and some shift is available. In particular the shift $1$ is available. For $t=2h+1$ the shift $h$ generates the group, giving arc difference one. For $t=2h$ we have $`h\ge3`$ and at least one of $`h-1,h-2`$ is available because they are consecutive. These give differences two and four.

Equivalently, join two frontier points if they are the contacts of such a pair with arc difference in $`\{1,2,4\}`$. The resulting graph on $F$ is connected, since it crosses every nontrivial cut. The same is true if adjacency of the two starts is required instead. This does not guarantee a prescribed pair of contacts in the first graph. For a tree interior the elementary alternative is $`|\delta_G(U)|\ge |U|+2`$, counting edges leaving $U$, by the degree sum.

The uncolored version of this parallel-class proof was also obtained independently by worker eg11 for cyclic components off a path.

**The rank-three refinement.** For any choice of classes, if there are three vertex-disjoint routes from distinct starts to three different classes then a difference of one or two can be required between two classes. Indeed repeat the argument with that many targets. For $t=2h$ the shift $h-1$ generates a subgroup of index at most two. If it were unavailable, each coset would be entirely in one parallel class, precluding a triple of pairwise compatible starts. In a 3-connected graph with $`|F|\ge3`$ the hypothesis holds when the frontier points are all left distinct. After any two vertex deletions, some start can still reach the remaining frontier. Truncating and applying Menger as above suffices.

For two prescribed colors this refinement can fail even in a 3-connected graph without 4-cycles. Take a 6-cycle as $G[U]$ with one private neighbor per cycle vertex and color the six neighbors alternately. Distinct colors require an odd shift, giving arc difference zero or four. For an ambient example take a 6-cycle in the Heawood graph, the incidence graph of the Fano plane. Its girth is six, so each exit is private. The graph is 3-connected. After deleting any two vertices the remaining point vertices are connected via the surviving lines. For a pair whose line is removed, use an intermediate point off the line and off the other removed line if any. Every surviving line still has a point.

## Sparse cuts with prescribed contacts

Let $U$ be a nonempty connected region in a free graph of minimum degree at least three. Write $H=G[U]$ and let $S$ be the set of vertices in $U$ having neighbors outside $U$. Either
```math
 |S|>\varepsilon |U|
```
or there are at least $`\varepsilon |U|`$ bounded cycles as in the packing theorem, inside $U$, anticomplete to the outside and with a connected common complement **in** $H$. For a ball in breadth-first search, $S$ is contained in its last level. Consequently if the second alternative fails for successive balls, their orders grow by a factor greater than $`1/(1-\varepsilon)`$ at each such step.

In the second case fix any one packed cycle $D$. Its individual complement is connected since every other packed cycle has a neighbor in the common complement. Let $B$ be the maximal 2-connected block of $H$ containing $D$. Every vertex of $H$ outside $B$ has a unique attachment to $B$ from its component in $H-V(B)$, since a path with distinct ends on $B$ and interior outside it would enlarge the block. Map each vertex of $B$ to itself.

**Lemma 5.** For any prescribed $x,y$ in $S$ with different attachments there are two simple paths from $x$ to $y$ in $H$ differing only in the arcs they use on $D$, of lengths differing by one, two or four. In particular **every** packed cycle works separately for **every pair** of distinct contacts if $H$ is 2-connected.

**Proof.** Every start on $D$ reaches $x$ or $y$ off $D$ because $D$ is induced, it misses $S$ and $H-V(D)$ is connected. There are two vertex-disjoint routes to $x,y$. Indeed the two paths from the terminals to their attachments, taken up to the first vertex on $B$, are disjoint. Inside $B$ there are two disjoint paths to $D$ from the attachments by 2-connectivity and Menger, allowing trivial paths. Truncate at the first vertex of $D$ and reverse. The parallel-class proof of Lemma 4 with the two actual targets now applies.

If $G$ is 2-connected and $U$ proper, at least two attachments occur for each packed cycle. Otherwise deleting the sole attachment disconnects the rest of $B$ from the outside. This shows what can be guaranteed even if the region itself has cut vertices. No assumption on maximum degree is needed.

One can use one switch per region on a cyclic sequence of disjoint regions if the intervening paths have interiors off all regions, are mutually vertex-disjoint and the two terminals in each region have distinct attachments for its chosen cycle. The region paths then concatenate to a simple cycle for each choice of arcs. For example if $m$ differences equal $a$, all $m+1$ lengths at step $a$ are obtained with the other choices fixed.

## Remaining problem

Even on the common exterior from the packing theorem, disjoint routes to the frontier of each region need not concatenate to a single simple cycle in a chosen order. Connectedness of a graph of acceptable contact pairs gives no control yet of the lengths or intersections of the joining paths. This leaves the unrestricted Erdős–Gyárfás question open.
