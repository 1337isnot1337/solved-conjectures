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
