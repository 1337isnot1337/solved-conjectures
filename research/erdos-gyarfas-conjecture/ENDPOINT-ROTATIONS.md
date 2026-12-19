# What longest-path endpoints force in the Erdős–Gyárfás problem

[Issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296) · 12 December 2026 · eg04 · [Sources and checks](ENDPOINT-ROTATIONS-AUDIT.md)

**Partial research.** The original question concerns simple cycles of lengths $2^k$ for $k\ge 2$ in nonempty finite simple graphs of minimum degree at least three. Call these lengths dyadic. I do not settle the question. The restriction below uses the minimum degree on vertices *outside* a longest path. It excludes an infinite family that satisfies even the degree constraints from all Hamilton paths on the same vertex set.

## An outside neighbor needs three different places to attach

Let $P$ be a longest simple path in a finite simple graph $G$ of minimum degree at least three. Let $H$ be the subgraph induced on its vertices. Let $E$ consist of all possible endpoints of Hamilton paths of $H$, allowing both orientations and every path. Every $u$ in $E$ has all its neighbors in $H$, since an outside neighbor extends the corresponding path. In particular $d_H(u)\ge 3$. Write $T$ for the degree-two vertices of $H$. Both incident edges of each such vertex must be used in every Hamilton path of $H$. Thus $H[T]$ is a union of paths, including singletons. Call its components runs.

**Separation.** Suppose $A$ and its complement in $V(H)$ each support a Hamilton cycle in their induced subgraph. A component outside $H$ cannot touch both sets. Otherwise join its two attachments by a path with interior outside $H$ and at least one internal vertex. Opening the two cycles at the attachments gives a single path through all of $H$ and that interior.

More generally, if two disjoint paths in $H$ start at $x,y$ and omit a total of $q$ vertices of $H$ from their union, any exterior path from $x$ to $y$ has length at most $q+1$. Concatenation proves the bound, also for singleton paths. When $G$ avoids dyadic cycles, an exterior length $\ell$ must in addition avoid every $2^k-d$, where $d$ is the length of any simple $x,y$ path inside $H$. The two pieces of that cycle have disjoint interiors.

**Exchange.** Orient a Hamilton path of $H$ starting $u,x,\ldots$ with $x\in T$. Take any neighbor $z$ of $x$ outside $H$. Such a neighbor exists by minimum degree. Replacing $u$ by $z$ gives another longest path. Consequently $z$ has all its neighbors in $H$ and none in $E$. In particular its component outside $H$ is a singleton.

For every other neighbor $y$ of $z$, let $w$ immediately precede $y$ in the original order from $u$. Then

```math
N_G(w)\subseteq V(H)\setminus\{u\},\qquad d_H(w)\ge 3.
```

Indeed, inserting $z$ into the original edge $wy$ would extend the original path, so $wz$ is absent. Rotate the replacement path about $y$, reversing the segment from $z$ through $w$. Its endpoint $w$ has no neighbor outside the replacement path. This excludes $u$ and every vertex outside $H$ except possibly $z$, already excluded. In particular $y$ cannot have a degree-two predecessor. In the order from $u$, at most the **first** vertex of each run can be adjacent to $z$, including $x$ itself.

**Consequence.** Let $A$ be either all of $V(H)$ or one side of a two-cycle partition as above. Suppose every vertex in $A$ belongs to $E$ or $T$, and $A$ meets $T$. Then $A$ contains at least three runs.

Each run meeting $A$ lies wholly in $A$, as both incident edges of each of its vertices lie on the cycle on $A$ in the partition case. Its two flanking vertices belong to $E$. Start a Hamilton path of $H$ at one of those flanking vertices $u$. The next vertex is the adjacent run end $x$ because its incident edges are forced. By separation every neighbor of $z$ is in $A$, hence in $T$. Exchange gives at most one per run, but $z$ needs at least three.

If $G$ has no four-cycle and there are exactly three runs in $A$, another restriction follows. For any run end $x$ the three first vertices in the chosen order are the entire neighborhood of every outside neighbor of $x$. Two such neighbors would give a four-cycle. Therefore each run end has exactly one outside neighbor. All three runs are singletons with a common outside neighbor, or all three have at least two vertices and there are exactly two outside vertices touching run ends. In the latter case their triples partition the six run ends, one per run in each triple. This follows by counting the ends used in each run. It makes no assertion about attachments confined to the interiors of runs.

## The second vertex of a run forces six runs

Use a nonempty family $\mathcal R$ of runs, with $r$ members. It suffices to assume the following two conditions.

1. Both vertices flanking each run on the path are in $E$.
2. Each component of $G-V(H)$ meeting a run in the family by an edge has all its attachments in those runs.

These hold in the preceding consequence, with all the runs in $A$. In a cubic graph, condition 2 is automatic for the family of all runs. More generally one can use the connected components of the incidence graph of the runs and the outside components whenever there are no outside contacts of higher degree in $H$. A flanking vertex cannot flank two runs, since it can start a path but both edges to those runs would be forced. The two flanks of the same run are distinct by simplicity of the spanning path.

Assume $G$ has no four-cycle or eight-cycle. Then

* If any run in the family has at least three vertices, $r\ge 6$.
* For $r\le 5$, the only possible patterns of attachments to the family are the following. Either one outside vertex meets all the runs, all singletons, or $r=5$ and two outside vertices each meet three runs with exactly one run in common. In the latter case the common run is a singleton contacted by both, or has two vertices, one contacted by each. The four other runs are singletons.

These are necessary conditions. No existence assertion is intended.

**Splicing.** If two disjoint edges of the original path in order are $ab$ and $cd$, it is impossible to join $a$ to $c$ and $b$ to $d$ by internally disjoint paths each with nonempty interior outside $H$. Follow the path through $a$, go to $c$, traverse the intervening segment backwards to $b$, go to $d$ and continue. In particular, for two different outside vertices $w,t$, there is at most one oriented edge of the path from a neighbor of $w$ to a neighbor of $t$. Two such edges cannot be consecutive either, since $w$ could be inserted into the first one. In fact the same bound holds for contacts of any two distinct outside components, by joining the contacts through their respective components.

**First positions.** Call the first and last vertices of a run its ends, counting a singleton only once. All other vertices of a run are internal. If an outside vertex contacts an end, start a spanning path of $H$ at the corresponding flank. Exchange shows that this outside vertex is isolated outside $H$ and all its contacts are first positions in the resulting order. In particular it has no internal contact. This conclusion applies separately to every outside neighbor of every end.

**Second positions.** Choose a run of at least three vertices and start at its flank, in order $u,x,y,\ldots$ with $y$ internal. Let $w$ be any outside neighbor of $y$. We prove that $w$ is isolated outside $H$ and **every** neighbor of $w$ is the second position of a different run in this order.

Suppose first $w$ has an outside neighbor $v$. The path $v,w,y,\ldots$ has the original maximum order. All neighbors of $v$ other than $w$ are on the retained segment, and can only be internal run vertices by the two conditions and the first-position result. Choose one such vertex $b$ other than $y$, possible by minimum degree. Its predecessor $a$ in the original order belongs to the same run and lies on the retained segment. Rotating at $b$ exposes $a$, so every outside neighbor of $a$ must be $w$ or $v$. An edge to $v$ inserts $v$ between $a,b$ on the original path. An edge to $w$ gives the four-cycle $a,w,v,b,a$. This contradicts the required outside neighbor of $a$.

Thus $w$ has only internal contacts. For any such contact $b$ after $y$, write $a$ for its predecessor. In particular $a\ne y$ by insertion of $w$. In the order $w,y,\ldots,a,b,\ldots$ rotate at $b$, and prepend any outside neighbor $t$ of $a$. Insertion excludes $t=w$. The new path

```math
t,a,\ldots,y,w,b,\ldots
```

again has maximum order, with the segment from $a$ to $y$ in reverse. All neighbors of $t$ lie on this path and $tw$ is absent because $w$ is isolated outside $H$.

Suppose $a$ is internal. Then every contact of $t$ is internal. For each contact $f$ other than $a$, let $e$ precede $f$ in the new order. The contact $f=b$ is excluded by inserting $t$ into $ab$. Thus $e$ is in the same run as $f$ and $ef$ is an original path edge, possibly reversed. Rotation at $f$ exposes $e$. Its required outside neighbor can only be $t$ or $w$. The former inserts into $ef$ on the original path, so $e$ contacts $w$.

Now every neighbor of $t$ lies on an original path edge joining a contact of $w$ to a contact of $t$, including $a$ via $ab$. There are at most two such edges by splicing, one in each direction. No edge can contain two contacts of $t$ by insertion. This contradicts $d_G(t)\ge 3$. Thus $a$ is a run end, and $b$ is second in its run, as claimed.

**Counting.** Put $d=d_G(w)\ge3$ and denote the first two positions of these $d$ runs by $x_i,y_i$, with $w$ adjacent to $y_i$. Choose an outside neighbor $z_i$ of each $x_i$. They are distinct by splicing at $x_i y_i,x_j y_j$. Moreover $z_i$ cannot touch *either* end of any of the other $d-1$ runs. To see this, start at the flank next to $x_i$ and apply both position results again. Every $y_j$ is second in its run in that order. Every contact of $z_i$ is first in its run. A contact of $z_i$ in the run of $y_j$ would now allow splicing, even if that run has reversed.

Two different $z_i,z_j$ cannot have a common contact $h$ on a remaining run. Otherwise

```math
z_i,x_i,y_i,w,y_j,x_j,z_j,h,z_i
```

is an eight-cycle. Consequently the $d$ vertices $z_i$ need at least $2d$ distinct ends of the $r-d$ remaining runs. Hence $r\ge 2d\ge6$.

**At most five runs.** Each run now has one or two vertices. To each outside vertex touching the family assign the set of runs it contacts, of size at least three. Two such sets intersect in at most one run. Indeed, if both outside vertices touch the same end, start at its flank. A second common run would have the same first contact for both, giving a four-cycle. Otherwise two common runs must both have two vertices, with opposite ends touched. Start at a flank corresponding to the first outside vertex. The two directed run edges permit splicing via the two outside vertices, a contradiction.

If there are two sets, their union has at least five elements. With $r\le5$ this forces two triples meeting in one run. No third set can meet each in at most one and still have size at least three. Every end needs a contact and every outside vertex meets at most one end of a run. This gives exactly the stated restrictions.

In the single outside vertex case the $2r$ flanks are also independent. Indeed, start at any flank $u$. If another flank $v$ adjacent to $u$ follows its singleton, rotation at $v$ exposes that degree-two vertex. If $v$ precedes its singleton, the exchange inequality at that singleton excludes the edge $uv$. For the family of all runs in a connected cubic graph the single outside vertex case would mean precisely one vertex missing from a longest path and three singleton runs.

## Why endpoint tests alone fail, even on 2-connected induced candidates

Build three disjoint copies of the six-cycle in order $0,1,4,5,2,3,0$. In each copy add internally disjoint paths $1$ to $2$ and $3$ to $4$, each of length $L\ge 2$ with fresh internal vertices. Add two vertices $s,t$, joining $s$ to each $0$ and $t$ to each $5$. Denote the resulting graph by $H_L$. It has $6L+14$ vertices and is 2-connected. Each arm is a cycle with two added ears and remains connected after one vertex deletion. A deleted hub leaves all arms attached to the other hub. A deletion in one arm leaves it attached at least at one end, and the other arms join the hubs.

Deleting the two hubs from a Hamilton path leaves at most three nonempty segments, so it must leave exactly one spanning segment in each arm. Both hubs are internal. The middle arm runs from $0$ to $5$. In an end arm starting at $0$, the possible spanning paths in compressed notation are

```text
0 1 2 3 4 5      0 1 2 5 4 3
0 3 4 1 2 5      0 3 4 5 2 1
```

Here consecutive $1,2$ and $3,4$ in either order mean traversal of the whole added path. To check exhaustiveness, start with $0,1$. Entering the added path from $1$ forces the traversal to $2$ since the starting vertex is already prescribed and a stop before $2$ would leave other vertices unvisited. From $2$ either $3$ or $5$ gives the first two displayed choices. Taking $1,4$ instead leaves the added path from $1$ to $2$ to be covered as a final tail from $2$. One must now traverse the other added path from $4$ to $3$ and visit $5$ before $2$, which is impossible since $3,5$ are nonadjacent. Interchanging $1,3$ and $2,4$ gives the other two cases. Reversing the six labels by $i\mapsto5-i$ handles a start at $5$.

Thus Hamilton paths exist and the possible endpoints are exactly the six original vertices of each arm. All are cubic. Yet for $L=2^j+1$ with $j\ge 5$ there is no dyadic cycle. A cycle using no added path has length six or ten. A cycle using $a\ge 1$ added paths has length $a2^j+b$, where $b$ is its length in the 20-vertex graph obtained by making each added path one edge. Since $1\le b\le20$, this lies strictly between consecutive multiples of $2^j$ and above $2^j$.

The smaller case $L=8$ also works. In one arm the cycle lengths are $6,11,18,20$, according as it uses no added path, one, or both with two or four ordinary edges. The terminal lengths from $0$ to $5$ are $3,10,12,19$, by the same six-vertex inspection. A cycle through the hubs uses two arms and adds four edges to their terminal lengths. The full spectrum is

```math
\{6,10,11,17,18,19,20,24,26,28,33,35,42\}.
```

Nevertheless **no** $H_L$ can be induced on the vertices of a longest path of a minimum-degree-three graph. Take $A$ to be one arm. It has a spanning cycle in order $0,1,2,5,4,3,0$ using both added paths. Its complement has a spanning cycle through the hubs and the two other arms using their spanning terminal paths. The chosen arm has exactly two runs and all its other vertices are possible endpoints. This contradicts the consequence of exchange.

## Removing subdivision lengths from the endpoint test

There is an exact way to separate the first endpoint test from arithmetic. Suppress the runs in $H$ to obtain a loopless multigraph $K$ of minimum degree at least three. Keep edges distinct. Any fixed spanning path of $H$ compresses to a Hamilton path $P_0$ in $K$. The marked edges $F$ that represented nonempty runs all lie on $P_0$. This also explains why no suppressed edge is a loop.

Conversely fix such a $K,P_0$ and subdivide precisely some $F\subseteq E(P_0)$, each to length at least two. Assume the resulting graph is simple. All Hamilton-path endpoints are original vertices if and only if the following test holds for **every** Hamilton path $Q$ in $K$.

* Either $F\setminus E(Q)$ is empty, or it cannot be assigned injectively to the two endpoints of $Q$ with each missing edge assigned to an endpoint incident to it.

In fact, if a nonempty assignment exists, lift $Q$ and extend each assigned end along its missing path up to but excluding the other original vertex. This gives a spanning path with a subdivision endpoint. Conversely, take any spanning path with a subdivision endpoint. Keep the original vertices in their visited order, with the actual edges they use between them after compression. Each missing marked edge can only have its interior covered by an initial or final tail. Assign it to the corresponding end of the compressed path. If both tails cover parts of one edge, assign that edge to just one of those ends. The missing set is nonempty and the assignment is injective.

Start with all edges of $P_0$ marked. Whenever a nonempty missing set passes the assignment test for some $Q$, erase that whole missing set and repeat. This leaves a unique greatest set $F_{\max}$ satisfying the endpoint restriction. Indeed, any surviving subset of the current missing set would inherit the same assignment after restriction. Inductively every feasible marking survives every erasure. Termination is immediate from finiteness, and the final marking itself is feasible for the combinatorial test.

Consequently there is a simple dyadic-free subdivision of this form with only original vertices as possible Hamilton-path endpoints if and only if $K-F_{\max}$ has neither parallel edges nor a dyadic cycle. Necessity follows since unmarked edges persist. For sufficiency give every edge of $F_{\max}$ length $2^j+1$ with $2^j$ greater than the order of $K$. Cycles using marked edges avoid dyadic lengths by the same multiples argument as above, including cycles projecting to parallel pairs. This is only a test of the endpoint relaxation. It does not certify a completion of the missing degrees.

## A cubic control for rotations on a single path

The [all-path obstruction](ALL-HAMILTON-FANS.md) now covers arbitrarily large 3-connected Hamiltonian cubic graphs and every longest path. The smaller example below illustrates what one rotation component can miss.

[Earlier examples by EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/reviewer/findings.md) already refute the general shortcut of using just one rotation component. Here is a control avoiding lengths four and eight and retaining an odd witness through each edge.

On labels $0$ through $22$ take the consecutive edges and the following pairs.

```text
0-10  0-19  9-21  20-22  8-18  2-4  3-11  5-13  6-17  7-15  14-16
```

Take two copies, adding 23 to the second set of labels. Join corresponding labels $1,12,22$. From the spanning path $0,\ldots,22,45,44,\ldots,23$ close under reversal and every right-end rotation, including a pivot at the first vertex. For an ordered path $p_0,\ldots,p_m$, the fan consists of the lengths $j-i+2$ for neighbors $p_i,p_j$ of $p_m$ with $i\lt j$.

The [finite checker](check_endpoint_rotations.py) verifies 3-connectivity, cubic degrees, no four- or eight-cycle, and a cycle of length five, nine or seventeen through each edge. The 288 oriented paths of this component yield precisely the fan lengths $3,11,13,20,22,23$. A 16-cycle is

```text
0 1 24 25 26 34 33 32 44 43 45 22 20 21 9 10 0
```

This is not a counterexample to the original conjecture. The exchange argument requires actual degree deficits in the path subgraph and gives no contradiction when the whole graph is traceable. Outside the two-cycle partition setting, the possible attachments can also include vertices of degree at least three that are never Hamilton-path endpoints. Both problems remain.
