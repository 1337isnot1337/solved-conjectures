# Exact even cycle lengths with variable expansion

**Research draft, 12 December 2026.** [Erdős problem 64](https://www.erdosproblems.com/64) · [issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296) · [sources, overlap and checks](VARIABLE-EXPANSION-SOURCES.md). This is a proposed partial theorem for Cinna Davis's research campaign, written by worker eg05. The unrestricted minimum-degree-three problem remains open.

## Statement

In a finite simple graph $`G`$, write $`\partial_G S`$ for the **vertices outside** $`S`$ with a neighbor in $`S`$. Call $`G`$ an $`h`$-expander if $`\lvert\partial_G S\rvert\ge h\lvert S\rvert`$ whenever $`\lvert S\rvert\le \lvert G\rvert/2`$. Order counts vertices and path length counts edges. A path may be a single vertex.

**Theorem.** There is an absolute polynomial $`P`$ with positive coefficients with the following property. Let $`0\lt h\le1`$, $`r\ge\max\{3,\Delta(G),1/h\}`$, and let $`G`$ be a 2-vertex-connected $`h`$-expander of order $`n\ge P(r)`$. Suppose at most $`n/P(r)`$ vertices have degree two. Then every even integer in

```math
[P(r)\log(2n),\ n/P(r)]
```

is the length of a simple cycle in $`G`$.

**Consequence for the conjecture.** For some absolute $`\gamma>0`$, every sufficiently large 2-connected graph of minimum degree at least three and maximum degree at most $`n^\gamma`$ with vertex expansion at least $`n^{-\gamma}`$ has a cycle of power-of-two length. In fact one can also allow $`n^{1/2}`$ degree-two vertices. Choose $`\gamma`$ so small that $`P(n^\gamma)\le n^{1/4}`$ eventually. The displayed interval then contains a power of two since its endpoint ratio exceeds two and its lower endpoint exceeds four. In particular, an arbitrary fixed power of $`1/\log(2n)`$ as global expansion suffices for large bounded-degree graphs. The theorem applies to any subgraph meeting the hypotheses, using its own order and degrees.

There is no uniform lower bound here on the expansion of an arbitrary 2-connected graph. The conclusion does not cover every order, every maximum degree, or every cut structure. Attaching graphs at single vertices can destroy the interval assertion.

**Larger allowance without 4-cycles.** The [constant allowance supplement](VARIABLE-EXPANSION-POLES.md) replaces $`n/P(r)`$ in the degree-two hypothesis by $`n/1000`$ when the graph has no 4-cycle. It also gives the avoidance and disjoint packing statements below for that setting. A 4-cycle already answers the original question in a graph containing one. That case is retained in the present proof because an exact interval is a stronger conclusion.

**Sparse cuts.** The [separator consequence](VARIABLE-EXPANSION-CUTS.md) analyzes failed attempts to build the interval and gives a polynomial deletion bound for a minimum-order obstruction in the larger class allowing two degree-two vertices. It imposes no degree cap.

## Proof conventions and strategy

Set $`L=\log(2n)`$ with natural logarithms. In this proof $`O_r(f)`$ always means an upper bound $`C r^C f`$ for an absolute constant $`C`$, with the constant allowed to change. Every requirement expressed as a sufficiently large polynomial or a sufficiently small reciprocal polynomial has this uniform meaning. The proof uses a fixed number of such choices in order. For fixed $`a,b`$ we can impose $`n\ge C r^a L^b`$ by imposing a polynomial lower bound on $`n`$ in terms of $`r`$, since $`L^b\le\sqrt n`$ for large enough $`n`$. No iteration raises a loss factor to a power depending on $`r`$ or $`L`$.

We use three paths starting in a common tree. Each contains many disjoint places where a replacement adds one or two edges. A bipartite subgraph on the remaining vertices lets us select two paths whose ends can be joined with the right parity. For this last connection we adapt the rooted tree argument of [Friedman and Krivelevich](https://arxiv.org/abs/1912.11011) to get within $`O_r(1)`$ of the required length. The two paths supply the final correction. The construction uses the peripheral-cycle and linkage ideas in [thatnealpatel/proofs](https://github.com/thatnealpatel/proofs/issues/73#issuecomment-7260829652) and the admissible-path theorem of [Fan, as stated by Gao, Huo, Liu and Ma](https://doi.org/10.1093/imrn/rnaa324). We give the details because quantitative losses, avoidance and parity matter here.

### 1. Deletion and connected sets

We record estimates for an $`\alpha`$-expander $`J`$ of order $`N\ge n/4`$ and maximum degree at most $`r`$, where $`0\lt\alpha\le1`$ and $`1/\alpha=O_r(1)`$.

* After deleting $`k\le\alpha N/16`$ vertices, one component has more than $`N/2`$ vertices. Otherwise a union of components of size between $`N/4`$ and $`N/2`$ contradicts expansion. The other components together have at most $`k/\alpha`$ vertices. Each component has diameter $`O((k+L)/\alpha)`$. A ball either fills its component or grows by at least one vertex per step up to size $`2k/\alpha`$. After that, growth by a factor of at least $`1+\alpha/2`$ holds up to half the original graph. Two balls of size greater than half meet.
* For any seed $`A`$ of size $`a\le\alpha^2 N/100`$, there is an induced $`\alpha/2`$-expander avoiding $`A`$ with loss at most $`(1+2/\alpha)a`$. Delete $`A`$ and repeatedly discard a nonempty set of at most half the current order whose external neighborhood in the current graph has size less than $`\alpha/2`$ times its size. If the union of discarded sets has size $`u\le N/2`$, its original external neighborhood has size at most $`a+\alpha u/2`$, so $`u\le2a/\alpha`$. The next set has size at most $`2(a+u)/\alpha`$ by comparing its own neighborhoods. Thus the union cannot first exceed $`N/2`$. This proves the estimate and termination with the required survivor.
* Given $`0\lt\eta\le1`$ with $`1/\eta=O_r(1)`$, any prescribed set of at most $`\eta N/(10R)`$ vertices lies in a connected set of size at most $`\eta N`$ and intrinsic diameter $`O_r(L)`$, for a suitable integer $`R=O_r(1)`$. Take $`R`$ a sufficiently large fixed power of $`10/(\alpha\eta)`$. Every radius-$`R`$ ball has size at least $`\min\{N/2,(1+\alpha)^R\}\ge100 R/\eta`$. Take a maximal set of centers at pairwise distances greater than $`2R`$, including any chosen root. There are at most $`\eta N/(100R)`$ centers, and every vertex lies within $`2R`$ of one. Joining centers at distance at most $`4R+1`$ gives a connected auxiliary graph of diameter at most $`1+\mathrm{diam}(J)`$, by mapping a shortest path to nearby centers. Realize a breadth-first tree of this graph by paths of length at most $`4R+1`$, then add paths of length at most $`2R`$ from the prescribed vertices to centers. Retain the root even when it is the only center. These counts give both assertions.

We also need a large 2-connected block after deleting a seed in the original graph $`G`$. Let $`H`$ be the survivor in the second estimate with $`J=G`$ and $`\alpha=h`$. Assume the seed is small enough that all losses below total at most $`n/2`$. In the block-cut tree of $`H`$, give each cut vertex weight one and each block weight equal to the number of its noncut vertices. A weighted centroid, obtained by moving toward any branch of weight greater than half until none remains, cannot be a cut vertex. Indeed there would be at most $`r`$ components at its deletion, each of size at most $`2/h`$ by expansion. At a centroid block $`B`$ each component outside the block attaches at exactly one block vertex and has size at most $`2/h`$ by the same argument. Each such component has an edge to $`G-H`$ by 2-connectivity of $`G`$. Consequently

```math
n-|B|\le(1+2r/h)(1+2/h)|A|.
```

Thus $`B`$ has order at least $`n/2`$, is not a bridge block, and is 2-connected. Its induced graph has vertex expansion at least $`\beta=h/(2r)`$. Indeed lift a cut in $`B`$ to $`H`$ by assigning each outside component to the side of its attachment. The number of crossing edges is unchanged and the smaller side has size at least that of the smaller side in $`B`$. Apply vertex expansion in $`H`$ to lower bound the edge cut, then divide by $`r`$.

### 2. Finding two short ways between terminals

**Lemma.** Let $`B`$ be any 2-connected $`\beta`$-expander of order $`N\ge n/2`$ and maximum degree at most $`r`$, with $`1/\beta=O_r(1)`$. If the number of vertices of degree two is at most a sufficiently small reciprocal polynomial in $`r`$ times $`N`$, then for any set $`T`$ of $`\lceil2/\beta\rceil+3`$ vertices, two distinct members of $`T`$ are joined in $`B`$ by paths of lengths differing by one or two. Their combined vertex set has size $`O_r(L)`$. They can share vertices. Their terminals are the same for both choices.

**Small sides touching defects.** Write $`E`$ for the vertices of degree two in $`B`$ and $`s=\lceil2/\beta\rceil`$. Cover every component of order at most $`s`$ of $`B-S`$ for $`|S|\le2`$ that meets $`E`$. This requires at most $`|E|s(s+1)^2`$ vertices in all. For each fixed $`v\in E`$ start with no deletions. If its current component has size at most $`s`$, include the component and stop the branch. Otherwise take any connected set of $`s+1`$ vertices containing $`v`$. Any remaining deletions making the component small while retaining $`v`$ must hit this set. Branch over the choice of one such hit, delete it, and continue to depth two. Branches with no deletion left and a large component contribute nothing. This covers every eligible component, including those further reduced by deletions after a branch stops.

**Peripheral cycle.** By Section 1 choose a connected set $`K`$ containing this cover, $`E`$ and $`T`$, of size at most $`N/(20r)`$. We can first use $`\eta=1/(40r)`$ and then extend it one vertex at a time so its size exceeds $`L_0/\beta`$, where $`L_0=2\lceil\log_{3/2}(2n)\rceil+4`$. All size requirements hold by the polynomial choices in the lemma. The graph $`B-K`$ has average degree at least $`3-r|K|/(N-|K|)>5/2`$. Deleting vertices of degree zero or one preserves this lower bound and leaves a nonempty graph. The [irregular Moore bound of Alon, Hoory and Linial](https://doi.org/10.1007/s003730200002) gives a cycle $`C_0`$ of length at most $`L_0`$.

In $`B-C_0`$ the giant component $`U_0`$ contains $`K`$ because all other components together have at most $`L_0/\beta`$ vertices. In $`B-U_0`$ choose an induced cycle $`C`$ maximizing the size of the component $`U`$ of $`B-C`$ containing $`U_0`$. Such cycles exist by taking a shortest cycle there, and

```math
|C|\le |B-U_0|\le (1+1/\beta)L_0.
```

We recall the relative peripheral-cycle argument. Every component of $`B-C`$ has at least two distinct neighbors on $`C`$ by 2-connectivity. If another component $`W`$ has neighbors $`a,b`$ and $`U`$ has a neighbor $`z`$ outside $`\{a,b\}`$ on the cycle, join $`a,b`$ through $`W`$ and take the arc avoiding $`z`$. An induced cycle inside this union avoids $`U`$ and $`z`$, contradicting maximality. Hence if there is any other component, all components have exactly the same two neighbors on $`C`$. Since $`C`$ is induced, a third cycle vertex then has degree two in $`B`$, impossible outside $`K`$. Therefore $`B-C`$ is connected.

**Linkage.** Consider paths from $`C`$ to $`T`$ leaving $`C`$ immediately and never returning. Orient edges leaving the cycle outward and omit its internal edges. Every cycle vertex can reach $`T`$, since it has degree at least three and $`B-C`$ is connected. Two distinct sources are called dependent if they lack vertex-disjoint paths to distinct targets, with all capacities including starts and targets equal to one. Dependence with equality included is an equivalence relation. Indeed, by vertex Menger a dependent pair has a single vertex on every path from either source to $`T`$. If $`a,b`$ have such a vertex $`v`$ and $`b,c`$ have $`w`$, take a path from $`b`$ to $`T`$. If $`v`$ precedes $`w`$ there, every continuation from $`v`$ to $`T`$ passes through $`w`$, by concatenation and removal of loops. Hence $`a,c`$ also have the common obstruction $`w`$. The other order is symmetric, and equality is immediate.

The maximum number of disjoint paths from $`C`$ to $`T`$ is at least two. This follows from 2-connectivity and Menger, starting each path at its last cycle vertex. If the maximum is at least three, there are at least three dependence classes. Write $`c=|C|`$ and take the step

```math
d=\begin{cases}
(c-1)/2 & \text{for odd }c,
\\ c/2-1 & \text{for even }c.
\end{cases}
```

The step has at most two orbits on the cycle because $`\gcd(c,d)\le2`$. Some step pair lies in different classes. Fix that pair. The two arcs between them differ by one or two, and there are two disjoint paths from the pair to distinct targets avoiding all other cycle vertices.

If the maximum is two, an ordinary two-vertex set $`S=\{x,y\}`$ in $`B`$ separates $`C`$ from $`T`$, allowing its vertices to be on either side. Indeed any undirected path avoiding $`S`$ could be truncated at its last cycle vertex to yield a directed one. The giant component of $`B-S`$ contains a member of $`T`$ by the size of $`T`$. Pick a component $`W`$ meeting $`C-S`$. It is outside the giant and has size at most $`s`$. It cannot meet $`E`$, since then the small-side cover would include a vertex of $`C`$. All vertices of $`W`$ have their full degree, at least three, in $`B[W\cup S]`$. Adding $`xy`$ if necessary makes this graph 2-connected. After any vertex deletion, paths in the remaining $`B`$ between remaining vertices of $`W\cup S`$ can be shortened across excursions outside by the edge $`xy`$, and no such excursion between distinct surviving vertices of $`S`$ is needed if one was deleted.

By [Gao, Huo, Liu and Ma, Theorem 2.1, from Fan's Theorem 2.5](https://doi.org/10.1093/imrn/rnaa324), two $`x,y`$-paths in the capped graph have lengths at least two and differ by one or two. Neither uses $`xy`$. Two disjoint $`C,T`$-paths must meet the two different vertices of $`S`$. Their tails from these vertices avoid $`W`$, because a return from $`W`$ would have to use the other separator vertex or repeat a vertex. The tails may be trivial. Thus the new choices again admit disjoint connections to distinct targets.

**Shortening with both starts fixed.** In either case let $`a,b`$ denote the chosen starts, and let $`D`$ consist of the other cycle vertices in the first case or $`W`$ in the second. In $`B-D`$ there are two disjoint paths from $`\{a,b\}`$ to $`T`$. Any such pair suffices, since one path cannot pass through the start of the other. In particular neither uses an edge $`ab`$. The following argument gives such a pair on $`O_r(L)`$ vertices without assuming any length bound on the given linkage.

Split each vertex into an input and an output joined by a unit arc, put a unit arc in each direction of each original edge from output to input, and add a source to the two start inputs and arcs from the target outputs to a sink, also of capacity one. Send one unit along a shortest available path. Its support $`F`$ in $`B-D`$ has size $`O_r(L)`$ by the component diameter estimate in Section 1, as $`|D|=O_r(L)`$. A residual augmenting path exists since two units are feasible. In $`B-(D\cup F)`$ there is a giant component of diameter $`O_r(L)`$ and all remaining components together have size $`O_r(L)`$. On the split vertices of the giant, internal arcs and edge arcs are untouched. Any ordered pair of split nodes there has directed distance $`O_r(L)`$ inside it. Follow an ordinary shortest path and, if necessary, use a neighbor for the trip from an output to its own input.

On a shortest residual augmenting path, the part from first to last visit to this giant therefore has length $`O_r(L)`$. Outside it there are only $`O_r(L)`$ nodes. Augmentation and removal of any flow cycles now give two disjoint paths of total length $`O_r(L)`$. Combining them with the two alternatives between the starts proves the lemma.

### 3. A long path with a specified end and a small error

Let $`J`$ satisfy the assumptions of Section 1 with $`N\ge n/2`$. For a vertex $`y`$ and a set $`X`$ of at least $`p(r)L^2`$ vertices, for some polynomial $`p`$, there is an $`X,y`$-path of length in $`[d,d+p(r)]`$ whenever

```math
p(r)L\le d\le n/p(r).
```

Here $`p`$ may depend polynomially on the bound used for $`1/\alpha`$. The path can pass through other members of $`X`$.

**A rooted tree with bounded depth changes.** We construct a spanning tree $`F`$ rooted at $`y`$ and an ancestor-closed set $`D`$ containing $`y`$ such that

* $`F`$ has depth $`O_r(L)`$,
* across each edge of $`J`$ the endpoint depths in $`F`$ differ by at most $`O_r(1)`$,
* $`|D|\le\eta N`$ for $`\eta=\alpha^2/1000`$, and
* each component of $`F-D`$ has size at most $`s=O_r(1)`$.

Take the centers from Section 1 with this $`\eta`$, starting with $`y`$. Partition the vertices by nearest center, breaking ties by a single priority order. Every part has a spanning tree of radius at most $`2R`$ from its center, since shortest paths to the chosen center stay in the part. Fix one such tree per part, of diameter at most $`4R`$.

Process the part of $`y`$ first, with its tree rooted at $`y`$. At each step among all edges from a processed vertex to an unprocessed part, choose one with minimum depth of its processed endpoint. Add that edge and the tree of the entire new part rooted at the entering vertex. Let the entry depth be the depth of that vertex, zero initially. Entry depths are nondecreasing. Indeed the old candidates all had proposed entry depth at least the chosen one, and new candidates start in the new part at depths at least its entry depth. For any two adjacent parts the later entry depth is at most the earlier entry depth plus $`4R+1`$, because their joining edge was available until the later part was chosen. All depths in a part are within $`4R`$ of its entry depth. Thus along any edge of $`J`$ depths change by at most $`8R+1`$. Since $`J`$ has diameter $`O_r(L)`$, the depth bound follows.

Include in $`D`$ the entry vertices and the internal tree paths in each part from its entry to each departure for a child part. For $`m_0`$ parts this costs at most $`(4R+1)m_0\le\eta N/10`$ vertices. Also include all vertices with more than $`s=\lceil10(4R+1)/\eta\rceil`$ descendants counting themselves **in their own rooted part tree**. This costs at most $`(4R+1)N/s`$ by counting ancestor-descendant pairs inside each part. The resulting set is ancestor-closed in $`F`$. Each component of $`F-D`$ is contained in one part and is a rooted subtree of size at most $`s`$. Call these components clusters. A route to $`y`$ from a cluster follows $`F`$ only in that cluster and $`D`$.

Prune $`D`$ from $`J`$ as in Section 1 to leave an induced $`\alpha/2`$-expander $`J_0`$ of order at least $`3N/4`$. We will enter $`J_0`$ from $`X`$ while retaining enough clusters with unobstructed routes back to $`y`$.

**An entrance avoiding most return routes.** For any fixed polynomial $`p_1`$ we may pack $`m=\lceil p_1(r)L\rceil`$ vertex-disjoint paths from $`X`$ to $`J_0`$, of length $`O_r(L)`$ each, provided $`p`$ is sufficiently large. After previous paths are removed, at most $`O_r(mL)`$ vertices are missing. Prune all vertices on the previous paths in the original $`J`$. This costs at most $`O_r(mL)`$ vertices and retains an expander of diameter $`O_r(L)`$ meeting both sets. Truncate each path at its first $`J_0`$ vertex, allowing a path of length zero.

For each vertex of $`J_0`$ consider its whole cluster together with the tree path in $`D`$ from its cluster's attachment to $`y`$. This set has size $`O_r(L)`$ and so meets at most $`O_r(L)`$ packed paths. By averaging, one entrance $`Q`$ meets such sets for at most $`O_r(NL/m)`$ vertices. Choose $`p_1`$ sufficiently large to make this at most $`(\alpha/2)^2|J_0|/1000`$. Prune these bad vertices from $`J_0`$, leaving an $`\alpha/4`$-expander $`J_1`$ of order at least $`N/2`$. Every cluster meeting $`J_1`$ avoids $`Q`$ and has its tree route to $`y`$ disjoint from $`Q`$. In particular $`Q`$ avoids $`y`$. Let $`U`$ be the union of those whole clusters. From the last vertex of $`Q`$ take a shortest path in $`J_0`$ to $`U\cap V(J_0)`$, of length $`O_r(L)`$, and call its endpoint $`z`$. This extension misses $`D`$ and meets $`U`$ only at $`z`$.

**Choosing the length.** Make an auxiliary graph on the clusters meeting $`J_1`$, joining two whenever an edge of $`J_1`$ crosses between them. Give each cluster weight equal to its number of vertices in $`J_1`$, between one and $`s`$. This graph is connected. Run depth-first search from the cluster of $`z`$. Stop when the finished vertices first have weight at least $`|J_1|/4`$. Their weight is at most $`|J_1|/4+s\le |J_1|/2`$. All neighbors in $`J_1`$ outside these finished clusters lie in active clusters. Thus by expansion the active stack, a simple path starting in the cluster of $`z`$, has at least $`\alpha |J_1|/(16s)`$ clusters.

Realize this path from $`z`$ using one crossing edge for each step and simple internal paths in the whole clusters, each visited just once. Consecutive first visits to clusters are at most $`s`$ edges apart. For each cluster visited let $`v_i`$ be its first vertex and $`a_i`$ the length from $`X`$ up to this first visit, counting the entrance and extension. Define $`f_i=a_i+\mathrm{depth}_F(v_i)`$. Following the tree back to $`y`$ immediately upon first visiting that cluster gives a simple path of length $`f_i`$. It uses no earlier cluster on its return. Its part in $`D`$ avoids $`Q`$ by construction and misses the extension in $`J_0`$ and the cluster path.

We have $`f_1=O_r(L)`$, the last value is at least $`\alpha |J_1|/(16s)-1`$, and

```math
f_{i+1}-f_i\le (8R+2)(a_{i+1}-a_i)\le(8R+2)s.
```

Enlarging $`p`$ ensures that $`f_1\lt d`$ and the last value is at least $`d`$. At the first crossing the error is at most $`(8R+2)s=O_r(1)`$. No monotonicity of $`f_i`$ is required. The upper endpoint is a fraction of $`n`$ depending polynomially on $`1/r`$ because $`s`$ is polynomial in $`r`$ alone.

### 4. Trees with many short paths to later survivors

We now prepare disjoint connected sets whose vertices will serve as possible attachment points. This avoids choosing large metric buffers around every earlier path.

Suppose we need $`m=O_r(L)`$ disjoint trees on $`D`$ vertices each, where $`D=\lceil p_2(r)L^4\rceil`$ with a sufficiently large polynomial $`p_2`$. Let $`Z_0=O_r(L^2)`$ be a bound on the number of vertices to avoid later, independent of $`p_2`$. Put

```math
K=\left\lceil (1+2r/h)(1+2/h)(mD+Z_0)\right\rceil,
\qquad M=4K.
```

We can require $`n`$ to dominate all the polynomial times logarithmic sizes in this construction. Each tree $`X_i`$ will be inside its own set $`W_i`$, with all $`W_i`$ pairwise disjoint. Its diameter and all the path lengths below are bounded by $`p_3(r)L`$, where $`p_3`$ is independent of $`m,D,K,Z_0`$. We require the following property.

> For any later set $`B`$ missing all the trees with $`|G-B|\le K`$, and any forbidden $`Z`$ outside the trees with $`|Z|\le Z_0`$, each tree has paths inside its own $`W_i`$ to at least $`p(r)L^2`$ distinct vertices of $`B`$, avoiding $`Z`$. Such a path meets its tree only at the start and $`B`$ only at the end. Here $`p`$ may be prescribed in advance, for example from Section 3. Paths for the same tree need not be disjoint.

To build $`W_i`$, prune the union of all earlier $`W_j`$ in the original $`G`$, leaving an $`h/2`$-expander $`J`$ of order at least $`3n/4`$. Take any breadth-first tree trimmed to its first $`D`$ vertices as $`X_i`$. For a sufficiently large absolute constant $`C`$, let $`t=\lceil C L/h\rceil`$. From $`X_i`$ build $`M`$ paths, each on at most $`t`$ vertices, to distinct endpoints in $`J`$. Give each vertex a load equal to the number of these paths using it. At each step forbid all vertices of load at least

```math
b=\left\lceil\frac{100 Mt}{hD}\right\rceil.
```

At most $`Mt/b\le hD/100`$ vertices are forbidden. Pruning them in $`J`$ loses fewer than $`D/2`$ vertices by Section 1. The survivor meets $`X_i`$, has a vertex not among earlier endpoints because $`M\le n/4`$, and has diameter less than $`t`$. A shortest path between such vertices works. Only the endpoint must be new. This keeps every load at most $`b`$. Take $`W_i`$ to be the union of the tree and the paths. Since its size is at most $`D+Mt`$, the total seed for any pruning of earlier sets is at most $`m(D+Mt)=O_r(L^7)`$. This verifies all the preceding size assumptions for sufficiently large polynomial order.

At most $`K=M/4`$ endpoints miss a later $`B`$ and at most $`Z_0 b`$ paths meet $`Z`$. As $`b\le101 Mt/(hD)`$, taking $`p_2`$ sufficiently large makes $`Z_0 b\le M/4`$. Truncate each surviving path at its first contact with $`B`$, then start at its last tree vertex before that contact. At least $`M/(2b)\ge hD/(202t)`$ distinct contacts occur. This exceeds $`p(r)L^2`$ by the same type of choice of $`p_2`$. Distinct trees have disjoint path sets even after these choices, since they use disjoint $`W_i`$. This proves the required property.

### 5. Assembly and parity

Call two alternatives between the same terminals a switch if their lengths differ by one or two. We build three arms, each using $`q`$ switches, from a common center tree to three distinct free trees. All the switches and connectors will use $`O_r(L)`$ vertices each, with constants independent of the number or size of the trees.

**Order of choices.** In Section 3 use $`\alpha=h/(4r)`$. Fix an integer $`e=\lceil p(r)\rceil`$ bounding the error there. Let $`w=\lceil p_4(r)L\rceil`$ bound the length of a Section 4 path plus one tree diameter. Both bounds are independent of $`p_2`$ and the number of trees. Set

```math
q=e,\qquad t_0=\lceil2/\beta\rceil+3,
\qquad m=1+3qt_0.
```

Reserve one center tree and three lists of $`q`$ groups of $`t_0`$ trees each. Throughout, let $`Z`$ consist of all vertices already used **outside** the trees, including both alternatives in every switch. We will use $`3q`$ switches and $`3q`$ connectors. Each switch costs at most two paths of Section 4 plus the support bound in Section 2. Each connector costs at most two paths of Section 4 plus a diameter bound in an $`h/2`$-expander of order at least $`n/2`$. Hence we can fix a bound $`Z_0=O_r(L)`$ for all these operations before choosing $`p_2`$. Require at least $`2(w+1)p(r)L^2`$ contacts in Section 4. This is $`O_r(L^3)`$ and is available by the stronger count $`hD/(202t)`$ there, on increasing $`p_2`$. In particular $`K=O_r(L^4)`$. The polynomial smallness required of the proportion of degree-two vertices is fixed by Section 2. Raise the order threshold so that $`rK`$ is also below a sufficiently small reciprocal polynomial times $`n`$.

For each operation return to the original $`G`$ and use as seed $`A`$ all $`m`$ trees together with the current $`Z`$. Section 1 yields both a survivor $`H`$ of expansion $`h/2`$ and a 2-connected block $`B`$ of expansion $`\beta`$, each missing at most $`K`$ vertices. The number of degree-two vertices in $`B`$ is at most the original count plus $`rK`$, so Section 2 applies.

**One switch per group.** For each tree of the next group take one path in its own $`W_i`$ to $`B`$ avoiding $`Z`$ as in Section 4. The first contacts are distinct and form $`T`$. Use Section 2. Retain only the two selected contact paths and the two alternatives inside $`B`$. This joins two different trees in the prescribed group with a switch. The contact paths are disjoint from one another and meet the inner paths only at the two contact vertices. Add all used vertices outside the trees to $`Z`$. Repeat for every group.

**Connectors.** Orient each switch arbitrarily. In each list, join the center tree to the first input tree and each output tree except the last to the next input tree. For each join, take fresh contact paths from the two specified trees to $`H`$ avoiding $`Z`$ and connect their first contacts by a shortest path in $`H`$. This works since $`H`$ misses the trees and $`Z`$. Again update $`Z`$. At each tree shared by two successive pieces join their attachment vertices by the unique tree path, possibly of length zero. Each incident piece meets a tree only at its selected attachment. No other piece uses this tree except for the intended incidence. Thus every choice gives three simple paths with disjoint supports outside the center tree, each ending at a vertex of its own free tree. At the center we will use exactly two arms and join their attachments by the unique tree path.

**Closing.** With all these operations complete, prune the current seed once more to obtain $`H`$. Take a maximum cut of $`H`$ and let $`J`$ be the spanning graph of crossing edges. For each vertex subset at least half its edge boundary in $`H`$ lies in $`J`$, since flipping the two colors on the subset cannot increase the cut. Thus $`J`$ has expansion at least $`h/(4r)`$. Write $`\chi`$ for its two-coloring with values zero and one.

At each free tree take the full choice of fresh contacts in $`H`$ from Section 4, one path for each contact. An extension to a contact consists of the tree path from the arm end to the path start followed by this fresh path. Its length is at most $`w`$. It meets the arm only at its end and avoids all other arms. Choose any root of the center tree. For each arm classify its contacts $`x`$ by **exact extension length** and by the value modulo two of

```math
\text{distance in the center tree from root to attachment}
+\text{all-short arm length}
+\text{extension length to }x+\chi(x).
```

There are at most $`2(w+1)`$ classes, so a largest class contains at least $`p(r)L^2`$ contacts. Keep one such class per arm. Two arms have the same retained parity. Fix them. The length $`b_0`$ of the all-short path between retained contacts, including both extensions and the center-tree passage, is independent of the contacts and is $`O_r(L)`$. Here $`q=O_r(1)`$ is crucial. Since distance between two vertices in a tree is congruent modulo two to the sum of their distances from a root, any retained pair of extensions and **any** path in $`J`$ between their contacts give an even cycle.

For a desired even length $`\ell`$, use Section 3 on $`J`$ with $`y`$ any retained contact at one end, $`X`$ the retained set at the other end, and

```math
d=\ell-b_0-e.
```

For $`P`$ sufficiently large the theorem's interval ensures $`p(r)L\le d\le n/p(r)`$. The resulting path has length between $`d`$ and $`d+e`$. Use the extensions appropriate to its actual ends. The two extensions are disjoint since their sets $`W_i`$ are disjoint, and meet $`H`$ only at the ends of the joining path. All earlier supports are outside $`H`$. The resulting simple even cycle has length between $`\ell-e`$ and $`\ell`$. It contains $`2q`$ independently replaceable short alternatives. Pair the unit increments and keep the increments of two singly. This gives at least $`q`$ disjoint groups each adding exactly two. Any even correction up to $`e`$ is therefore available, preserving simplicity. This proves the theorem. $`\square`$

## Avoidance and packing

There is a polynomial $`Q`$ such that, under the theorem's hypotheses with $`Q`$ in place of $`P`$, all even lengths in $`[Q(r)L,n/Q(r)]`$ can still be found after deleting any prescribed set of at most $`n/Q(r)`$ vertices. Indeed put

```math
B_0=(1+2r/h)(1+2/h).
```

Apply Section 1 with that set as seed. The block has order $`n'\ge n-B_0 n/Q(r)\ge n/2`$, expansion at least $`1/(2r^2)`$, maximum degree at most $`r`$ and at most $`(1+rB_0)n/Q(r)`$ degree-two vertices. It suffices to choose $`Q(r)`$ larger than $`100r^2`$, $`2B_0`$ and $`2(1+rB_0)P(2r^2)`$, bounding $`B_0`$ above by $`(1+2r^2)(1+2r)`$. The theorem for this block then gives the stated interval since $`\log(2n')\le L`$.

In particular any list of even lengths in this interval, with repetitions allowed and total at most $`n/Q(r)`$, is realized by pairwise vertex-disjoint simple cycles. Apply the avoidance assertion in the original graph each time with all earlier cycles forbidden. This conclusion does not say that their union is a single cycle.
