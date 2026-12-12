# Treewidth via short disjoint paths and rooted forests

Research draft for [Erdős–Gyárfás, issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296), worker eg17. Written partial result, 12 December 2026 UTC. No independent review or formal verification. A dyadic cycle is a simple cycle of length a power of two at least four.

## The statement

Let $G$ be a finite simple 2-connected graph on $n$ vertices of maximum degree at most $\Delta$, with $\Delta\ge 3$. Write $b$ for the number of vertices of degree below three. If $G$ has no dyadic cycle, then for an absolute $d$

```math
 \mathop{\mathrm{tw}}(G)
   = O\left((\Delta^{1/3} n^{2/3}+b)\log^d(2n)\right).
```

The degree and defect counts refer to the physical graph. More generally one may replace $n$ by $m$ when estimating the width of a region induced on $m$ sites of $G$, taking $b$ to count every site there of ambient degree below three **or having any neighbour outside the region**. The host supplies 2-connectivity in the local argument. Merely counting low internal degree in an arbitrary induced subgraph would not justify that step.

Thus a minimum counterexample to [the original question](https://www.erdosproblems.com/64), with ties broken by minimum edge count, must satisfy the bound with $b=0$. As in [the earlier estimate](EG17-WIDTH.md) use [Ducoffe and Dumitru, Theorem 2.3](https://arxiv.org/abs/2609.28594v1), applying the estimate to the two summands if there is a cutvertex. The result also applies within a region of a least counterexample, using its 2-connected block containing the region as the host. It does not establish bounded width or a full solution.

The proof will force a dyadic of length $O(W^2)$, where $W$ is a constant times $(m/k)\log(2m)$ and $k$ is the width of a system of four clusters defined below. Our sufficient condition is

```math
                  k>C(b+\Delta W^2).                          \tag{1}
```

We give details of the two different costs in this estimate. A tree holding $O(W)$ possible exits may occupy $O(W^2)$ vertices. Only a constant number of such trees is held at once. A chosen link from one tree to another costs $O(W)$ vertices, and a tree waiting to make a link must survive only $O(W)$ new occupied vertices in the last cluster. Three growing paths will be kept at almost equal lengths to enforce this last condition.

## A short linkage with free pairing

Here is a useful finite observation about vertex congestion. Suppose $J$ is a connected graph of order at most $m$ with

```math
   |N_J(U)|\ge |U|/R\qquad (|U|\le |V(J)|/2),\quad R\ge1,
```

where $N_J$ is the external neighbourhood. If $p$ vertex-disjoint paths exist between two sets $S,T$, then such paths exist of total vertex count $O(pR\log(2m))$. Endpoints have capacity one and a single common site may give a path of one vertex. Pairing is free.

Indeed, the minimum count is

```math
     \max_{\lambda\ge0}\left(pD_\lambda-\sum_v\lambda_v\right),
```

where $D_\lambda$ is the shortest vertex cost from $S$ to $T$ at prices $1+\lambda_v$, including both endpoints. This is the linear programming dual of sending $p$ units on simple paths with unit vertex capacities. The fractional optimum is integral by vertex splitting and minimum cost flow. It suffices by continuity to bound the expression for rational tolls.

Multiply all prices by a common denominator $q$. Write $d_v$ for the resulting shortest cost from $S$ to $v$ and $D=qD_\lambda$. At each integer $0\le i\lt D$ put

```math
 B_i=\{v:d_v\le i\},\qquad
 F_i=\{v:d_v-q(1+\lambda_v)\le i\lt d_v\}.
```

Every $S$–$`T`$ path meets $F_i$, at its first vertex outside $B_i$. Thus $|F_i|\ge p$. The set $F_i$ contains $N_J(B_i)$. On the far side, $V(J)-(B_i\cup F_i)$ has no edge to $B_i$. Consequently

```math
 |F_i|\ge
 \begin{cases}
 |B_i|/R & (|B_i|\le |V(J)|/2),
 \\ (|V(J)|-|B_i|)/(R+1) & \text{otherwise}.
 \end{cases}
```

For a vertex in $F_i$ call its last $q$ time units ordinary and the rest toll time. Ordinary vertices at time $i$ are exactly $B_{i+q}-B_i$, using the same definition of $B$ past $D$. Split $p$ evenly over $F_i$. Toll time receives at most $q\sum_v\lambda_v$ in total since a vertex receives at most one per time unit. For ordinary time, fix $i$ modulo $q$. During the small-ball phase the fraction receiving ordinary charges is bounded by

```math
 \min\left(1,R\,\frac{|B_{i+q}|-|B_i|}{|B_i|}\right)
```

when $B_i$ is nonempty. The sum over that residue class is $O(R\log(2m))$, by grouping positive sizes in doubling ranges and treating the last increase out of each range separately. Empty sets matter at most once per residue, when they first become nonempty. During the large-ball phase use the same estimate with $R+1$ and the decreasing positive complement sizes, grouping by halving ranges. Thus ordinary time receives $O(pqR\log(2m))$. The total distributed is $pD$. Dividing by $q$ proves the observation.

The costs here have only one factor $R$ even if several paths are requested. For related shortening via residual augmentations see [eg05, Section 2](https://github.com/1337isnot1337/solved-conjectures/blob/752e579d5b3b8596d22ec48c1039d9f8285c4c50/research/erdos-gyarfas-conjecture/VARIABLE-EXPANSION.md).


## Clusters and their surviving terminals

Use a **strong path-of-sets system** of length four and width $k$ in the region. We use the definitions and [Theorem 2.3 of Chuzhoy and Tan](https://home.ttic.edu/~cjulia/papers/GMT-v3-full.pdf#page=7), discarding the additional clusters of the hairy system. The graph of the system may be subcubic even when the physical degrees are higher.

* The four disjoint clusters are $C_0,C_1,C_2,C_3$. In each there are disjoint sets $A_i,B_i$ of $k$ terminals apiece.
* Each of those sets is node-well-linked inside its cluster. This means equal-sized disjoint subsets can be joined by that many vertex-disjoint paths in the cluster. Also $A_i$ and $B_i$ are linked, with the same property for a subset from each set. Pairing is free in both assertions.
* For $i=0,1,2$ a family of $k$ vertex-disjoint paths links $B_i$ to $A_{i+1}$. Write $\mathcal P_i$ for this family. Across the three families the paths are vertex-disjoint and their interiors miss all clusters.

We use large $k$ below. In $C_1$ and $C_2$ use both terminal sets, and in $C_3$ use just $A_3$. Write $X$ for the indicated union in any one cluster. Set $\eta=10^{-8}$, $\alpha=10^{-9}$ and assign mass

```math
                \mu(v)=1_{v\in X}+\eta k/m
```

to each vertex of the cluster. The second summand controls actual distances. The first controls how many possible entrances can be lost.

### A new choice after deletions

After forbidding any set $F$ of at most $\eta k$ vertices there is a connected induced subgraph $J$ of the cluster disjoint from $F$, missing at most $10^{-6}k$ terminals, with

```math
 |N_J(U)|\ge\alpha\mu(U)\quad
                   \text{when }\mu(U)\le\mu(J)/2.                 \tag{2}
```

Here and below induced refers to the cluster graph. Delete $F$ and repeatedly discard a nonempty violating set on the small side in current mass. The total number of boundary vertices encountered is at most $3\alpha k$, counting also repeated appearances. Each discarded union is therefore separated from the remaining vertices, up to the separators themselves, by a set of size at most $\sigma=(\eta+3\alpha)k$, using $F$ as well. On one of the two sides there are at most $2\sigma$ terminals. Otherwise on each side some single terminal set supplies more than $\sigma$ terminals, violating one of the linkage properties. We can count $F$ in the discarded union since it belongs to the separator. A jump from at most $2\sigma$ terminals discarded to at most $2\sigma$ terminals remaining cannot occur, since one step removes at most half the original mass and $|X|\ge k$. The process ends with (2) as claimed.

For a later linkage in $C_1$ we can also restrict to good subsets of $A_1,B_1$ in $J$, losing at most $10^{-4}k$ terminals from each original set, with the following property. Whenever deletion of $s\le3$ vertices $S$ in $J$ separates two sides, on one side **including $S$** at most $s$ good terminals of each set occur. Sides may be unions of components.

To see this, the external neighbourhood of $J$ in the cluster has size at most $\sigma$, by the discard construction. By the same linkage argument a small side of the separation in $J$ has at most $2(\sigma+3)$ original terminals, allowing an additional three on $S$. Fix one terminal set. Start with all its terminals in $J$ good. Whenever the small side together with $S$ has more than $s$ current good terminals of this set, strike all of them there. For $r$ struck terminals in any prefix the total size of used separators is at most $3r/4$, since a step of cost $s$ strikes at least $s+1$. Were $r$ first to exceed $4\sigma$, it would still be at most $6\sigma+9$. The large exterior of the union of the small sides and their separators contains all unstruck terminals of this set in $J$. The union of the separators and the external neighbourhood of $J$ separates the $r$ struck terminals from that exterior, counting deletion of terminals themselves as allowed. It has fewer than $r$ vertices. There are more than $r$ unstruck terminals, contradicting node-well-linkedness in the original cluster. Apply this to each terminal set separately. The same small side works for both, as it was specified by the original counts.

### A limited number of later deletions

Once $J$ satisfying (2) has been fixed, after $f$ more forbidden vertices we may retain a subgraph of it satisfying (2) with $\alpha/2$ and missing at most $C_1' f$ additional mass, for an absolute constant $C_1'$, provided $f\le c_1' k$ for a sufficiently small absolute $c_1'>0$.

Indeed discard the new forbidden vertices and again prune, now using $\alpha/2$. As long as the mass $u$ of the discarded union is at most $\mu(J)/2$, its original neighbourhood bound gives $\alpha u\le f+\alpha u/2$, hence $u\le 2f/\alpha$. The initial deletion satisfies the half-mass condition. A next discarded set of mass $a$ has at most $\alpha a/2+u$ original external neighbours. Its mass is at most half the original mass, so $a\le 2u/\alpha$. For the stated small choice of $c_1'$ no first jump above half is possible. Take $C_1'=2/\alpha$.

In any of these surviving graphs, ordinary vertex expansion is at least a constant times $k/m$. In fact for $|U|\le |V(J)|/2$ either the mass bound applies directly, or apply it on the opposite side outside $U\cup N_J(U)$. That side has at least $|U|-|N_J(U)|$ vertices. This also proves the diameter bound $O((m/k)\log(2m))$ by growing balls. In particular two subgraphs of $C_3$ obtained by separate choices with the stated loss bounds, each still containing more than half of $A_3$, intersect. They may use different forbidden sets.


## Preparing a choice outside the first routing cluster

Write $L=\lceil(m/k)\log(2m)\rceil$. We shall take $W$ a sufficiently large absolute multiple of $L$. Constants implicit in costs of order $L$ below do not depend on this multiple. All later uses of (1) are with $C$ chosen last.

### Many trees

Let $T$ be the tree with centre $x$, neighbours $a,b',c$ and two extra leaf neighbours at each of $a,b',c$. In $C_0$ take a $B_0$-rooted model of the forest consisting of $\lfloor k/200\rfloor$ disjoint copies of $T$. This means each branch set in the model contains a member of $B_0$.

For justification use [Hodor, La, Micek and Rambaud, Theorem 7](https://arxiv.org/pdf/2404.17306v3#page=5). If this forest had no such model, $C_0$ would have a rooted path decomposition of width at most $20\lfloor k/200\rfloor-2$. In that definition the decomposed part contains all $B_0$ and each omitted component has its neighbourhood in a single bag. Give each terminal unit weight at one occurrence and remove a median bag. The two sides have at most $k/2$ terminals each and more terminals each than the bag size. The omitted components cannot join the two sides. This contradicts node-well-linkedness.

Because $T$ is subcubic, each copy yields a subdivision with leaves in $B_0$. In a branch set of an internal vertex use the median of the three incidence points in a spanning tree, allowing coincident points. In a leaf branch set go to a marked site. Extend the six leaves of each subdivision by their paths in $\mathcal P_0$ to $A_1$. We have linearly many mutually disjoint trees. In the following write $Y$ for the three paths between $x$ and the forks $a,b',c$. An outer arm begins at a fork and reaches one of the six terminals.

### The current forbidden set

Take a set $F$ of previously occupied or protected vertices with

```math
                       b+(\Delta+1)|F|\le 10^{-6}k,               \tag{3}
```

and require also $|F|\le\eta k$. The final accounting will ensure both bounds. Take $J_1$ in $C_1$ as above avoiding $F$, with good terminals. Drop all trees meeting $F$, losing a good terminal at any of their six ends, or having more than $10^5 m/k$ vertices. At least $k/300$ trees remain for large $k$. Their vertices outside $J_1$ lie outside the whole cluster $C_1$.

Delete $F$, $J_1$ and the outer arms except their forks, just for forming cells. Assign each remaining vertex reaching any $Y$ to a nearest such $Y$, breaking ties by a common order. Each cell contains its own $Y$ and has shortest paths to it inside the cell. A cell is spoiled if it contains a defect or a neighbour of $F$. At most $b+\Delta |F|$ cells are spoiled. Since at most $k/10^5$ cells have size above $10^5 m/k$, choose an unspoiled cell $V$ of at most this size.

### The physical alternatives

We use the local alternative of [the shallow-minor proof](EG17-WIDTH.md#a-local-alternative). In the host all sites in $V$ have degree at least three, and they have no neighbours outside the region. If the neighbour $y$ of $x$ on its arm towards $a$ equals $a$, the edge $xy$ has two exits from each end, via $b',c$ from $x$ and the two outer arms of $a$ from $y$. Otherwise apply the alternative in $V$ with the three forks and the extra terminal for leaving $V$. This gives either

* two paths between the same two forks, differing in length by one or two, or
* a physical edge $xy$ with four paths away from its ends, two per end, mutually disjoint except for their paired starts, reaching the three forks and the extra terminal.

The first case will require two exits and the second four. In the second case replace the last edge to the extra terminal by an actual step to a neighbour $z$ outside $V$. This misses $F$. Provide a fourth way out as follows.

* If $z\in J_1$, it is itself a required entrance there.
* On a deleted outer arm continue from $z$ to its terminal. If it is one of our own arms, choose the other arm at that fork.
* Otherwise $z$ is in another cell. Indeed it has a route to $Y$ via its neighbour in $V$. Thus its shortest route to its own core has length at most $|V|$. Follow that route to first contact, then stay in the other tree to any of its six terminals.

All these routes up to $J_1$ cost $O(m/k)$. At each required fork one can choose a terminal along an outer arm. With the direct edge $y=a$ use the indicated four paths outright. In every case except an entrance $z$ already in $J_1$, choose distinct good terminals in $A_1$ for the required exits. They can be reached simultaneously, with only the indicated paired starts shared. In the two-path case we require this only for one alternative at a time, with the same outer arms used for either. When $z$ is already in $J_1$, the three forks have their full three disjoint pairs of terminal options, and we choose among them next.

### Reaching four named destinations without prescribing the correspondence

Take any set of two or four good $B_1$ terminals as destinations according to the case. Inside $J_1$ we can link all our entrances to these destinations, one apiece in some order. For distinct good entrances this follows from the good-set property by Menger. A cut of smaller size $s$ cannot have the entrances on one side including the cut and the destinations on the other including the cut.

For the exceptional entrance $z$ impose a unit-capacity source for each of four groups. One group consists just of $z$ and each of the other three consists of the two available tips at a fork. A separating cut of cost at most three may pay for some groups outright. Let $q$ be the number of groups left and $s\lt q$ the remaining cost in vertices of $J_1$. If $q=1$, connectedness suffices. For $q\ge2$ the remaining groups contain at least $2(q-1)\ge q$ distinct good $A_1$ terminals. The same good-set argument rules out the cut. This includes coincidence of $z$ with a terminal. Thus we can first select the actual distinct entrances by integral flow.

Finally apply the short linkage observation to the selected entrance and destination sets in $J_1$, with $p=2$ or $4$. We obtain disjoint paths of total cost $O(L)$. Only now do we use which entrance goes to which destination. We need no theorem on shortening paths for a fixed pairing.


## Short connections through the last two clusters

Here is the construction of the destination list and the onward paths. It also describes how a path already started can be extended many times.

A tree to be held is in $C_2$, of diameter $O(L)$. It has $B=\lceil b_0 W\rceil$ distinct available terminals in $B_2$, each with its own path of $\mathcal P_2$ to $A_3$. We call those paths the exits of the tree. The constant $b_0$ is absolute and chosen below. If needed, the tree also has a terminal of $A_2$ reached by one path of $\mathcal P_1$ from a good destination of $B_1$. Use only paths of the two families having at most $10^5m/k$ vertices. At most $k/10^5$ paths per family exceed that cost.

### Selecting trees

Here $F$ includes past used vertices and all still held trees with their exit paths **except the last vertices in $C_3$**. The last vertices are allowed to be consumed and we count such losses. In preparing a choice, first obtain the physical alternatives up to $J_1$ and protect the vertices they need outside $J_1$. The new cost is $O(L)$. Select the trees for the destinations and any other necessary trees successively, keeping them disjoint. Only a bounded number are needed at any time.

For each tree choose a fresh subgraph satisfying (2) in $C_2$ avoiding all occupied vertices. If an incoming path is requested, select a surviving $A_2$ terminal with an available short path in $\mathcal P_1$ from a good $B_1$ destination. The new protection outside $J_1$ cannot have occupied such a destination in $J_1$. Avoid previously chosen destinations. For the exits, choose a fresh subgraph satisfying (2) in $C_3$, again avoiding current occupation. Select the $B$ terminals in the surviving $B_2$ set with available short paths to its surviving $A_3$ terminals. Record this particular subgraph $J$ in $C_3$ with the tree.

These selections are possible whenever $|F|\le\eta k$ throughout and $B\lt k/10$, since all losses in the original terminal sets are below $10^{-4}k$ per set, long paths were counted above, and the disjoint paths in each family lose at most $|F|$ further members. Use the subtree of a breadth-first tree of the surviving graph in $C_2$ joining the selected terminals. Its diameter is $O(L)$, with at most $O((B+1)L)$ vertices. The same size bound covers the exit paths. The count includes internal vertices even when the tree is only waiting. After selecting the required destinations, perform the linking in $J_1$. Those paths cannot meet the newly protected trees or paths, except at the prescribed destinations.

### Linking any two held trees

Suppose that since a tree was selected, at most $f\le c_2 W$ more vertices of $C_3$ have become unavailable. The constant $c_2$ will follow from the construction order. Apply the limited deletion bound to its recorded graph $J$, deleting **all** these vertices from it. It originally missed at most $10^{-6}k$ terminals of $A_3$, and now misses at most $C_1' f$ more. At most that many of the tree's exits are lost at the far end. The rest of each path was held free. If an exit has been used already its far end belongs to the unavailable set. Take $b_0>2C_1' c_2+10$. The new graph still contains more than half of $A_3$ and at least one unused exit end.

For two given trees take an unused exit of each and link their far ends inside the union of their respective new graphs. These graphs intersect in $A_3$, so the path has length $O(L)$ by the diameter bounds. With the two exit paths this is a connection of cost $O(L)$, meeting the trees only at its ends. Its part in $C_3$ is added to the unavailable set. This construction may be repeated between the same or other trees. Every connection then has its own two exit paths and avoids all earlier connections in $C_3$. New connections may consume the final vertices of other exits. This was allowed for in $f$.

### Extending one path

At the exposed end of a growing path keep one such tree $T$. The path meets it precisely at its end $t$, the arrival point of one used exit. There are two kinds of extension.

1. For an ordinary extension take a new tree $T'$ and link $T$ to it. Start at $t$, follow the unique tree path to the new link and follow that link to its arrival point $t'$ in $T'$. This adds positive length. Retire $T$.
2. For an adjustable extension prepare the physical alternatives and supply one tree $E_i$ per destination, with incoming path from $B_1$. Take two further trees $U,V$ and one new end tree $T'$. In the two-path case designate one exit tree $E_i$ left and the other right. In the four-exit case designate the two exits at **each** of $x,y$ one left and one right. These designations are made after the free pairing through $J_1$. Construct separate links between the indicated trees as follows.

```math
      T\text{ to }U,\qquad U\text{ to each left }E_i,\qquad
      \text{each right }E_i\text{ to }V,\qquad V\text{ to }T'.
```

In each traversal start at $t$, go to $U$, take one left route, traverse the physical choice, take one right route and go through $V$ to the fixed new arrival point $t'$ of $T'$. Within each tree take the unique appropriate path. In the two-path case either alternative works. In the four-exit case the two exits at the same end of $xy$ can be connected there, and opposite ends use the edge $xy$. Each traversal uses distinct trees and has disjoint connecting parts by construction. This requires no simultaneous traversal of alternative paths in the same tree.

The possible increments in the second case have difference gcd one or two. For the two paths this was the local conclusion. For the edge write the lengths from $t$ to $x,y$ on the left as $a_0,a_1$, and from $x,y$ to $t'$ on the right as $d_0,d_1$. The increments are

```math
         a_0+d_0,\quad a_1+d_1,\quad a_0+1+d_1,\quad a_1+1+d_0 .
```

The last two sum to two more than the first two, the identity from [EvanDashRust's routing argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/LinearTreewidthRouting.md). Entering all left alternatives via $U$ and all right alternatives via $V$ fixes the prefix and suffix even when the correspondence through $J_1$ was arbitrary.

Retire all the trees of this operation except $T'$. On retirement protect just the union of the actual routes in the menu, or the single actual route for an ordinary extension. The rest may be used again. Each extension has at most four routes, each with $O(L)$ vertices by the short linkage, tree diameter and link bounds. In particular at most $O(L)$ new vertices of $C_3$ are used in preparing and performing an adjustable extension. This includes the possibility that the initial cell or the fourth exit used part of $C_3$ before we selected the trees.


## Three growing paths

Choose the absolute multiple $W$ of $L$ large enough for the upper bounds on individual route lengths, and on the starting and ending lengths below. These bounds are independent of the numbers of unused exits. Put

```math
          K=16W,\qquad r=2K,\qquad 256W^2\le P\lt512W^2
```

where $P$ is a power of two. Set $H_j=\lfloor jP/r\rfloor$ for $0\le j\le r$. The differences of successive thresholds are between $8W$ and $16W$.

Start with three end trees and one common tree. Make one link from that common tree to each end tree. Within the common tree use the median of its three link endpoints. We obtain three paths starting at the same point and otherwise disjoint, each of length at most $W$, arriving at the three end trees. Retire the common tree.

Perform $r$ rounds. In each round visit the three paths in turn. At a visit make one adjustable extension. Choose one reference increment immediately, using the rule in [the integer interval lemma](EG17-TERMINALS.md) with window $[-K,K]$ for that path. Specifically, starting at $`S=\{0\}`$, for the next increment menu $A$ select $a\in A$ to enlarge

```math
                      S\longmapsto (S+A-a)\cap[-K,K]
```

if possible. Otherwise the set already contains all even values in the window, by closure under restricted signed differences of $A$ and the gcd condition. This uses only the present and earlier menus. Endpoints stay fixed under any changes.

Then make ordinary extensions until the reference length on that path is at least $H_j$ for round $j$. The previous length was between $H_{j-1}$ and $H_{j-1}+W$. The adjustable part adds at most $W$, so the new length lies between $H_j$ and $H_j+W$. The ordinary extensions during this visit cost at most $17W$ **in total**. They need not have a positive lower bound proportional to $W$. Positive integer increments suffice.

At the end make links from all three end trees to one new common tree and terminate at the median there. This adds at most $W$ to each path. There are three internally disjoint paths between common ends, of reference lengths in $[P,P+2W]$. Two lengths have the same parity. Their sum is even, between $2P$ and $2P+4W$. On just one of these two paths the $2K$ independent adjustable extensions allow every even change in $[-K,K]$. Thus a choice gives a simple cycle of length exactly $2P$. The new routes cannot hit the other path or another operation's interior, since the full supports of the alternatives were kept free for them.

### Verifying the budgets

Here is the order of the constants and the deletion checks, including the transition between visits.

* Costs of the individual short routes, including the links in the two three-way connections, were bounded by absolute multiples of $L$ under the pruning assumptions. The diameter bounds do not depend on $B$. Choose $W$ accordingly, also covering the $O(L)$ new temporary support outside the held trees in a single adjustable operation up to an absolute factor.
* A visit to one path uses $O(W)$ new vertices in $C_3$, including preparation. The $17W$ bound covers the ordinary links which are actually kept. No tree in $C_2$ temporarily reserves any vertices in $C_3$ just by being prepared. While holding a path end, at most two other visits intervene before the next use. Even if the tree is selected at the start of one visit and used at the end of the next visit to that path, the number of newly unavailable vertices in $C_3$ is bounded by $c_2 W$ for an absolute $c_2$, allowing also the starting and closing operations. Within a visit the intermediate trees live for at most that long. This fixes $c_2$ and then $b_0$.
* At any time there are at most a constant number of held trees and their reserved paths, so their total support has size $O(W^2)$. All retired portions together use $O(W^2)$ vertices, by $3r$ visits of cost $O(W)$ each. Temporary routes in an operation add $O(W)$ outside the held trees. Thus $|F|\le C_3' W^2$ always for an absolute $C_3'$. One may protect the union of used supports, so the supports of different steps intersect only at the intended common endpoints. When extending an end tree its own reserved paths and tree are available for that operation. The preparation of the next local choice always avoids all the reservations.
* Choose $C$ in (1) last. Then the required bounds on $F$, (3), the limits $B\lt k/10$ and $c_2W\le c_1' k$, the terminal intersection bounds and all lower bounds on $k$ hold. Induction now justifies every selection. This proves the sufficient condition.

## Consequence for width

If the width of the region is $t$, the strong system above is available with $k$ at least a constant times $t/\log^{d_0}(2t)$ for some absolute $d_0$ and large $t$, since the length is fixed at four. In a dyadic-free graph, negating (1) gives

```math
   k=O\left(b+\Delta^{1/3}m^{2/3}\log^{2/3}(2m)\right).
```

Indeed either $k\le2Cb$ or $k^3=O(\Delta m^2\log^2(2m))$. Since $t\le m$ this proves the stated estimate. The bound is useful also when $b$ grows with $m$. For instance, at fixed degree it bounds the width of a region with $b=O(m^{2/3})$ by $m^{2/3}$ times a polylogarithm.


## Removing the maximum degree from the estimate

The same construction improves the exponents in [the two minimum-order versions](EG17-TERMINALS.md#statement). Use exactly those hypotheses and the same $m,s,q$ there. Thus $s$ counts the **distinct** exterior neighbours of the region, while $q$ is zero in the two-defect minimum-order case. In the original minimum-order case it is a packing number of small cyclic sets with one or two edges to one site and only one or two other edges, all to sites of high degree. With no bound on degrees we get, for an absolute $d'$,

```math
      \mathop{\mathrm{tw}}(G[\text{region}])
      = O\left((m^{2/3}+s+q)\log^{d'}(2m)\right).
```

For precision let $D=\lceil\log_2(2m)\rceil$. It is enough to make the same construction under the assumption

```math
                       k>C\big(q+D(s+W^2)\big).                     \tag{4}
```

No 2-connectivity hypothesis on the host is used in this version. The two uses of bounded degree or host connectivity above occur when spoiling cells by neighbours of $F$ and in the local path alternative. They can be replaced together.

Indeed take $X_0$ to be $F$ and all actual exterior neighbours of the region. The $k/300$ trees and cells are obtained as before, working inside the region. Discard cells of size greater than $10^5m/k$, costing at most $k/10^5$ cells. This size threshold is at most $m^{1/3}$ under (4), by increasing $C$. Now apply the [cell exclusions and extraction](EG17-TERMINALS.md#extracting-a-choice-in-a-surviving-cell) from the earlier proof, with $X_0$ here in the role of its set of forbidden vertices. Those arguments concern the cells themselves and do not require the clique model used there. In detail the exclusions cost

```math
                     2+O\big(D(s+|F|)\big)+q
```

cells. The two possible physical defects are charged directly. Contacts to $X_0$ at vertices of degree at most $D$ cost at most $D|X_0|$. Double contacts or a dyadic exposed by collapsing $X_0$ onto one vertex cost $O(D|X_0|)$ by the [disjoint-link count](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/ManyHubLinkPacking.md). A component with just one remaining attachment in the cell is excluded by comparison in the first minimum-order case, and charged to $q$ in the second. These are the precise costs of the earlier argument. Under (4) they leave a cell, since throughout the construction $|F|=O(W^2)$.

Use its three forks. We have either the four exits at a unit edge or path options using two or three forks with joint gcd one or two for the **within-pair** differences. The fourth exit in the edge case uses a step avoiding $X_0$, so the same extension to $J_1$ works. The new case of three forks just uses three distinct good entrances, short linkage to three good destinations and three exit trees. Orient each of the three pairs arbitrarily and prepare links from $U$ to every possible first tree and from every possible last tree to $V$. A single traversal uses just two distinct exit trees. Since outside costs for a given ordered pair were fixed in advance, within-pair differences are preserved. Thus the menu gcd is still one or two. The number of paths in a cell menu need no longer be bounded by four. Their union inside the cell costs at most $10^5m/k$ vertices and all outside supports are covered by the bounded number of forks, links and tree paths. In particular the new occupation per adjustable extension is still $O(W)$ after retiring trees. Everything else, including the choice of $W$ up to an absolute factor and the synchronous growth of three paths, goes through. Negating (4) gives the claimed estimate.

This last version does not allow one to set $q=0$ for an arbitrary minimum-order counterexample to the original problem. A smaller obstruction with two degree-two sites need not give a smaller graph of minimum degree three.


## Checks and overlap, 12 December 2026 UTC

* Run `python3 research/erdos-gyarfas-conjecture/eg17_well_linked.py` with NetworkX 3.7. On connected graph-atlas representatives of orders four to six the [checker](eg17_well_linked.py) enumerated unpaired disjoint linkages on 5,245 feasible equal-sized end-set pairs of size at least two, with disjoint end sets. It checked the toll inequality and 54,979 frontier times for the sampled rational tolls. On 192 synthetic three-path instances with seed 1706401 for the combined run it made 255,744 adjustable visits. Full independent sumsets gave the closing costs for the selected path pairs. The tests do not produce the four clusters or verify the routing construction in an arbitrary physical graph.
* For strong systems we checked [Chuzhoy and Tan, full version dated April 9, 2019, pp. 5–7](https://home.ttic.edu/~cjulia/papers/GMT-v3-full.pdf#page=6), and the [Chekuri–Chuzhoy definitions and construction](https://chekuri.cs.illinois.edu/papers/grid-minor-jacm.pdf). The needed width is within a polylogarithm of treewidth because only four clusters are used. [Claus, Joret, Rambaud and Robinson, 2607.26638v1](https://arxiv.org/pdf/2607.26638v1#page=4) give a linear packing versus hitting bound for rooted tree minors. The argument here needs only the earlier [rooted forest theorem, 2404.17306v3](https://arxiv.org/pdf/2404.17306v3#page=5). Its forest formulation is useful for requesting all the branching trees at once.
* [The earlier local argument and source review](EG17-WIDTH.md) and [the arbitrary-degree supplement](EG17-TERMINALS.md) give the original problem, the background on existing claims and related versions, and the ingredients reused above. [EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/LinearTreewidthRouting.md) already used short physical choices, a ladder and an expander for a linear-width theorem. [eg05](https://github.com/1337isnot1337/solved-conjectures/blob/543f69ec6363d8e6fbfeace9dc49bdf09dfc16c5/research/erdos-gyarfas-conjecture/VARIABLE-EXPANSION-BOUNDARIES.md) combines shallow minors across several regions for fragmentation. Here we work with one system of linear terminal width up to logarithms, and use only short paths with free pairing. No estimate for the **total** boundary over recursive splits follows immediately from this argument.
* For additional overlap, searches at [Hexagon Math](https://hexagonmath.org/api/v1/works?q=path-of-sets&limit=100) included `well-linked`, `path-of-sets`, `tree-of-sets`, `linkage terminals`, `vital linkage`, `treewidth cycle lengths` and `sublinear separators`. No close match appeared in the returned titles. Further [Zenodo](https://zenodo.org/api/records?q=%22treewidth%22%20%22dyadic%22%20%22cycle%22), [DataCite](https://api.datacite.org/dois?query=%22well-linked%22%20%22cycle%20lengths%22), [OpenAIRE](https://api.openaire.eu/search/publications?keywords=%22path-of-sets%22%20%22cycle%20lengths%22&format=json) and [Crossref](https://api.crossref.org/works?query.title=well-linked%20cycle%20lengths) searches combined those terms, `vertex-disjoint / power of two / cycle` and `treewidth / powers of two / graph`. [Devine, v1](https://doi.org/10.5281/zenodo.25075222) targets even subgraphs. [Wu and Peng, v1.0.0](https://doi.org/10.5281/zenodo.25121782) give order and circumference bounds from short forbidden lengths. [Nostos, version DOI](https://doi.org/10.5281/zenodo.24635956) covers high girth and related cases. These scopes differ from the treewidth estimate.
* [GitHub issue search](https://github.com/search?q=%22Erd%C5%91s-Gy%C3%A1rf%C3%A1s%22+%22treewidth%22&type=issues), repository, code and commit searches included `path-of-sets / Erdos64`, `vertex tolls / disjoint paths / expander`, `rooted forest / treewidth / cycle` and `power-of-two cycles / degree`. The latest path history inspected in the external log ran through [c9b85ce2](https://github.com/EvanDashRust/Conjecture-Killers/commit/c9b85ce2d9d78f017f85e53903e155e201aa5384). Two further code queries were rate-limited. Search windows and indexing of nondefault branches were limited. These checks are not an exhaustive priority search.
