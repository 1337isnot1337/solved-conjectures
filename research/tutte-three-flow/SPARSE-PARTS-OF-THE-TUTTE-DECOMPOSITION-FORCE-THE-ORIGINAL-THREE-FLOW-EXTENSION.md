# Sparse parts of the Tutte decomposition force the original three-flow extension

Consider a connected ordinary terminal part $`J`$ in the [girth-nine spanning-triangle-tree reduction](EXACT-THREE-FLOW-RESPONSES-UP-TO-MAXIMUM-AVERAGE-DEGREE-FOUR.md). Each site has five incidences, counting its physical terminal legs. Suppose $`J`$ has a tree decomposition in which adjacent bags meet in at most two vertices. For every bag $`B`$ and every nonempty $`W\subseteq B`$, assume that the native ordinary edges satisfy
```math
                         |E(W)|\le 2|W|+j_B .
```
Here $`j_B=0`$ is always allowed. One may take $`j_B=1`$ when every neighboring bag meets $`B`$ in at most one vertex. **Then all the physical boundary conclusions of the [one-part density theorem](EXACT-THREE-FLOW-RESPONSES-UP-TO-MAXIMUM-AVERAGE-DEGREE-FOUR.md) hold for the entire graph.** These include simultaneous currents at two outside stars, one-star conditional variation, the full zero-sum ternary span and the precise unpinned binary marked sums. Such a part can be used at every depth of the owner reduction. If all required terminal parts satisfy the condition, the physical three-flow extends across the original spanning-triangle-tree shore for any conserving choices on the other exterior components.

There is a canonical test. Take Tutte's tree decomposition, whose torsos are cycles, 3-connected graphs, or complete graphs on at most two vertices. Count the original ordinary edges induced by each bag, omitting additional edges used to form the torso. Cycles and small complete torsos satisfy the bound automatically. A failure of the physical boundary conclusions requires a dense native vertex subset in a single 3-connected torso. With the block-cut tree alone it also suffices that each biconnected block satisfies the hereditary one-edge-excess bound. [Tutte decomposition, Theorem 20](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i3p50/pdf/#page=16).

The native density test needs only one bipartite matching per bag. Give each site two slots, allow each native edge to use a slot at either endpoint, and add one common slot when one excess edge is permitted. Hall’s condition for all sets of edges is exactly the displayed vertex-set bound: an edge set sees the two slots of each of its endpoints and the common slot if present. A deficient matching therefore returns an actual dense induced set in the bag.

## Absorbing leaf bags

Intersecting all bags with any induced set preserves the tree-decomposition and density hypotheses. At a leaf write $`A`$ for its intersection with its parent, $`a=|A|\le2`$ and $`X`$ for its private sites. All neighbors of $`X`$ lie in $`X\cup A`$. Absorb $`X`$ into the parent and delete the leaf whenever
```math
           |E(W)|+|E(W,A)|\le2|W| \qquad\text{for every }W\subseteq X .
```
Any subset of the enlarged parent consists of an old part and some $`W`$. The test bounds its added edges, so it inherits the parent's value of $`j_B`$. Intersections with the remaining neighboring bags are unchanged. Repeat until one bag remains or every leaf fails the test.

A failing leaf has more than sixty private sites. For a witness $`W`$ the graph on $`W\cup A`$ has at least $`2|W|+1\ge2|W\cup A|-3`$ edges. A singleton $`W`$ has at most two edges to $`A`$, and girth excludes a witness on fewer than four combined sites. At combined order $`t\ge4`$ the average degree is at least $`4-6/t\ge5/2`$. Prune sites of degree zero or one and select a component having at least this average. At minimum degree two and girth nine the irregular Moore bound at average $`d`$ is
```math
                      P(d)=1+d\big(1+(d-1)+(d-1)^2+(d-1)^3\big).
```
Since $`P(5/2)>21`$ we have $`t\ge22`$. Then $`P(4-6/22)>118`$ gives $`|W|\ge117`$. [Alon, Hoory and Linial, Theorem 1](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf).

## The ordinary 3-core at a stalled prescription

Use the [two-star induction](EXACT-THREE-FLOW-RESPONSES-UP-TO-MAXIMUM-AVERAGE-DEGREE-FOUR.md#realizing-both-groups-including-their-overlap). A site whose ordinary degree plus its pin count is at most three lifts through its two free genuine legs. Assume no such site exists. If absorption leaves a single bag, use the [single-bag theorem](A-MINIMAL-DENSITY-FOUR-OBSTRUCTION-STILL-REALIZES-THE-PHYSICAL-THREE-FLOW-RESPONSES.md) directly. Otherwise at least two leaves have disjoint private sets. One has at most $`p\le3`$ of the six possible pins in its private set $`X`$.

Let $`s=|X|`$, $`b=|E(X,A)|`$, $`h`$ be the number of degree-five sites in $`X`$, and $`\Delta=\sum_{v\in X}(4-\deg_J(v))_+`$. At the stall $`\Delta\le p`$. The total ordinary degree on $`X`$ is $`4s+h-\Delta=2|E(X)|+b`$. Applying the density bounds on $`X`$ and $`X\cup A`$ gives
```math
                    h\le\Delta+2j_B+\min\{b,\,4a-b\}.
```
Suppose the ordinary 3-core among the degree-four sites is empty. Start with the $`r\le h+\Delta`$ nonquartic sites of $`X`$. There are fewer than sixty seeds since $`r\le2p+2j_B+2a`$. Append the quartic sites in their deletion order for the 3-core of the entire graph. Each one has at least two earlier ordinary neighbors when neighbors outside $`X`$ are counted as earlier. Restricting to $`X`$ costs at most one incidence for each edge from $`X`$ to $`A`$ in the entire order. Thus the first sixty sites induce at least $`2(60-r)-b`$ edges. The loss satisfies
```math
 \begin{aligned}
       2r+b &\le 4p+4j_B+\min\{3b,8a-b\}
            \\ &\le 4p+4j_B+6a \le24 .
 \end{aligned}
```
The middle inequality follows on either side of $`b=2a`$. The leaf restrictions give $`4j_B+6a\le12`$. Sixty sites would therefore span at least 96 edges. Pruning and applying $`P(16/5)>60`$ gives a contradiction.

This supplies an owner 3-core for every stalled prescription with more than one remaining bag. Apply the [owner-complement composition and low-site marking induction](EXACT-THREE-FLOW-RESPONSES-UP-TO-MAXIMUM-AVERAGE-DEGREE-FOUR.md#marked-sums-and-the-ternary-span) in the hereditary class. The same argument applies to two outside stars with a shared owner. The old-socket requirement and the final count follow below.

## Counting genuine sockets through the decomposition

For any induced set $`U`$, root the restricted decomposition tree. Assign each site to its highest bag. The ends of an edge have comparable assigned bags, since their occurrence subtrees meet. Charge the edge to the lower of the two assigned bags, including an edge whose ends are assigned together. If a bag has $`s`$ sites assigned to it, all its charges are among those sites or go to its parent intersection $`A`$. Its charge is at most $`2s+2a+j_B\le2s+4`$, taking the root intersection empty. A charge above $`2s`$ requires $`s\ge117`$ by the same size argument as for a failing leaf. Consequently
```math
                         |E(U)|\le2|U|+4|U|/117 .
```
Every component of order $`s\ge4`$ left after a site of degree at most three is removed therefore has at least $`s-8s/117-3>0`$ old genuine terminals. At smaller orders the internal graph is a forest and there are at least $`3s-1`$ old terminals. This gives the lift used in the exact binary classification.

In the [last frontier test](ITERATED-OWNER-THREE-CORES-FORCE-PHYSICAL-EXTENSION.md#a-global-density-estimate-independent-of-recursion-depth), an obstruction $`K`$ would have $`|K|\ge29`$. For its terminal sites $`U`$ the charge bound gives
```math
                          |K|\le28+8|K|/117 .
```
It follows that $`|K|<31`$. Every occupied bag in the charge calculation for $`U\subseteq K`$ now has fewer than 117 assigned sites. No bag can have a charge above twice its assigned order. Reapplying the frontier count with $`|E(U)|\le2|U|`$ gives $`|K|\le28`$. This supplies the socket counts for the original extension.

## Four-edge-connected examples with overlapping bags

Start each bag with a four-edge-connected quartic graph of girth at least nine. Give it an ordinary orientation of outdegree two at every site by an Euler tour. To create an overlap pair $`u,v`$, replace a directed edge $`a\to b`$ by the path $`a\to u\to v\to b`$. Add edges $`u\to c`$ and $`v\to d`$ to two further ordinary sites. Both new sites have outdegree two, and old outdegrees are preserved. Thus the internal ordinary edges of any set in the bag are at most twice its order, with equality on the whole bag. Use disjoint ordinary sites for different overlap pairs. The [physical verifier](verify_sparse_tutte_parts.py) supplies a repeatable 660-site quartic core with attachment choices preserving girth nine.

Form a chain using one overlap pair in each end bag and two in each interior bag. Identify the corresponding sites and their common edge in adjacent bags. A shared site has ordinary degree five. All old sites have degree four or five. Joining along an edge preserves girth: a cycle traversing both sides uses on each side an alternative path between the shared sites, of length at least eight. At each join the orders add with two sites subtracted and the sizes add with one edge subtracted. Thus $`b`$ bags have $`3(b-1)`$ excess ordinary edges above twice the total order.

Any cut splitting the old quartic core of one bag has size at least four because the replaced old edges have edge-disjoint detour paths in that bag. For a cut splitting no old core, contract each core. Adjacent cores have four edge-disjoint paths through the two shared sites, two through each. If all cores are on the same side, a shared site on the other side has four edges to cores. This proves four-edge-connectivity. In particular no nontrivial partition can have a two-forest quotient, since $`k`$ nonempty parts would have at least $`2k`$ edges between them. No cut of width at most three can separate a [junction-tree branch](GLUING-PHYSICAL-THREE-FLOW-RESPONSES-ACROSS-JUNCTION-TREES.md). The adhesion-two criterion still realizes all the physical responses in the chain. The five-bag certificate checks every assignment on two external triples on a graph with 3,308 sites and 6,628 ordinary edges.

A dense subset already inside one 3-connected torso can still obstruct this criterion. The theorem localizes this remaining possibility and does not bound its order.
