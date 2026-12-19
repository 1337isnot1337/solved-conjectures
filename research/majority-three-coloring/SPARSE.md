# Five and eight slots with one large outdegree per strong component

A $p$-slot cover with multiplicity $q$ assigns each vertex $q$ distinct labels from $p$. In any slot a vertex using it may have at most half its original out-neighbors in that slot. The slot sets are then majority-stable and weights $1/q$ give a fractional majority coloring of cost $p/q$. We use finite loopless digraphs without repeated arcs. Opposite arcs are allowed.

**Theorem.** Suppose each strong component has at most one vertex of outdegree greater than two, counting **all** outgoing arcs. Then the following hold.

* Eight slots with multiplicity three suffice exactly when no terminal strong component is a directed triangle.
* Five slots with multiplicity two suffice exactly when no terminal strong component has the form below with $t$ odd.

In the exceptional form a vertex $v$ points to all $t\ge1$ vertices of a set $H$. Each $h\in H$ points to just one vertex $i(h)$ in a third set $I$, and each vertex of $I$ points just to $v$. The sets $`\{v\},H,I`$ partition the component, the map $i$ is onto, and these are all the arcs. Several heads may have the same image. This component has fractional majority coloring number exactly

```math
3-\frac{\lfloor t/2\rfloor}{t}.
```

The case $t=1$ is the directed triangle. The case $t=3$ with a common image is the [example of Ben-Ameur and Maddaloni, §7](https://arxiv.org/pdf/2610.11997v1#page=19). In particular the $8/3$ guarantee is sharp. At maximum outdegree two only the triangle exclusion remains, and $5/2$ is sharp by the directed five-cycle, in which every safe set has size at most two.

## The exceptional components

Set $k=\lfloor t/2\rfloor$. Give $v$ weight $t-k$, every head weight one and each image weight equal to its number of preimages. A safe set containing $v$ has no image and at most $k$ heads. A safe set omitting $v$ cannot contain any head together with its image. Hence every safe set weighs at most $t$, while the total weight is $3t-k$. This gives the lower bound, also when the component is terminal in a larger graph.

For equality use $3t-k$ slots and multiplicity $t$. Give $v$ a set of $t$ labels and all images a second disjoint set of $t$. Give each head the remaining $t-k$ labels and a cyclic interval of $k$ labels from the first set, using all $t$ starting positions once. Exactly $k$ heads use each label of $v$. This proves equality.

## Assigning the components

Work in reverse topological order of the strong components, so all outside successors have their labels. Throughout, $(p,q)$ is $(5,2)$ or $(8,3)$ and $p=3q-1$. A vertex of positive outdegree at most two is safe as soon as it avoids the labels at **one** successor. Thus any path of such vertices into an already assigned region can be colored backwards. Other arcs at those vertices do not affect this guarantee.

If there is no large outdegree in the component and it is nonterminal, every vertex has such a path to the exterior. For a terminal component with no large outdegree use the following cases.

* A singleton sink takes arbitrary labels. On an even directed cycle alternate two disjoint sets of $q$ labels.
* On a directed five-cycle use $12,34,15,23,45$ for multiplicity two, where digits denote the labels at one vertex. For multiplicity three add labels $6,7,6,7,8$ respectively. One can increase the length by two by replacing consecutive assignments $U,V$ by $U,V,U,V$. This handles any odd cycle of length at least five.
* Suppose every directed cycle is a triangle. If the component is larger than a triangle, some vertex $a$ has two successors $b,d$. Simple paths back to $a$ give cycles $a,b,c,a$ and $a,d,e,a$. Neither $c$ nor $e$ belongs to $`\{b,d\}`$, since this would require a loop or a digon. The vertices $c,e$ may coincide. Assign $a=12$, $c=e=34$, $b=15$, $d=25$. For multiplicity three add label 6 at $a$, 7 at $c,e$, and 8 at $b,d$. Each label used at $a$ occurs at most once among its successors. Every other assigned vertex has a specified disjoint successor. With exactly three vertices any extra arc would give a digon, so the remaining case is the excluded directed triangle.

Finish along paths to the assigned vertices. The three vertices of a terminal directed triangle need pairwise disjoint labels, which is impossible for both palettes.

## A component with one large outdegree

Let $v$ be the vertex of outdegree $d\ge3$ and put $k=\lfloor d/2\rfloor$. In a nonterminal component first assign all other vertices that can reach the exterior without passing through $v$, using paths as above. At least one successor of $v$ is now assigned, by taking a simple path from $v$ to the exterior. In a terminal component start with no assignments.

Let $m$ be the number of already assigned successors of $v$. Choose for $v$ the $q$ least used labels there, forming a set $P$. Write $e_1\le\cdots\le e_q$ for their loads. Since at least $p-q+1=2q$ labels have load at least $e_q$ and total load is $qm$, each $e_i\le\lfloor m/2\rfloor\le k$. If $m\gt0$, the two smallest loads sum to at most $2qm/p\lt m$. Thus their remaining capacities sum to at least $2k-(m-1)\ge d-m$.

Each remaining vertex can follow a path to $v$. Choose one successor per vertex along a shortest such path. No path from an unassigned vertex can hit an earlier exterior assignment before $v$, by the first step. Process by increasing directed distance to $v$. Avoid all labels of the chosen successor. If it uses a label in $P$, at least $q$ labels outside $P$ remain available. Otherwise use the $q-1$ available labels outside $P$ and **any** one from $P$. Thus each new successor of $v$ needs at most one place in $P$, with free choice whenever one is needed. If $m\gt0$ the capacity calculation suffices. If $m=0$ it suffices whenever $qk\ge d$. This holds for $q=3$ and also for $q=2$ at even $d$.

## Saving one place at odd outdegree

Only the terminal case $q=2$, $d=2k+1$ remains. Write $P=12$ and $H=N^+(v)$. It suffices for one head to avoid $P$ completely, since the $2k$ other heads can be balanced across its two labels.

All distances in this paragraph are directed distances to $v$. A head at distance one already avoids $P$. If some head is at distance at least three, take one of least such distance $s$. When there is no head at distance $s-1$, require its chosen successor to use one label from $P$. This is possible because that successor's own chosen successor has distance at least one and uses at most one label from $P$. At least one of $3,4,5$ is also available. The head now avoids $P$. If there is a head at distance $s-1$, minimality gives $s=3$. At distance two every vertex already uses one freely chosen label of $P$, so again the head at distance three avoids $P$. No forced choice at an additional head was needed.

We may therefore suppose all heads have distance two. For each choose a path $h\to i(h)\to v$ and let $I$ be the image. It is disjoint from $H$. Use the following assignments, including when several heads choose the same image.

* If $h$ has another successor $w$, put $h=45$ and assign every image $34$. The only extra requirement is that $w$ avoid 4. If $w$ is an image change its pair to $35$. If $w$ is another head its pair can avoid $34$, using 5 and a freely chosen label from $P$. All other heads take the unique label outside $P$ avoiding their image's pair, and a balanced choice from $P$.
* Suppose instead every head has degree one and an image $i(h)$ has a second successor $w$. Put $h=45$, $i(h)=13$ and all other images $34$. The only extra requirement is that $w$ avoid 1. Every other head can use at most one place in $P$ while avoiding its image. In particular, any further head pointing to $13$ can use $45$. If $w$ is an image or $h$ it already avoids 1. If $w$ is another head pointing to $34$, fix it to $25$ before balancing the remaining choices.

In either case, a required avoidance at $w$ outside $`\{v\}\cup H\cup I`$ is possible when completing along paths. It can avoid both a chosen successor's pair and one prescribed label, leaving at least two choices. All vertices assigned earlier are safe regardless of this completion except for the indicated single requirement. If neither case applies, every head and image has degree one. Strong connectivity leaves no other vertices, giving exactly the exceptional form. This proves the theorem.

## Why the component restriction matters for five slots

The [eight-slot conclusion extends to two large outdegrees per component](TWO-HIGH.md). The five-slot criterion does not.

Two vertices of outdegree three in one component already allow fractional cost $8/3$ without the displayed exceptional form. On vertices 0 through 5 use the outgoing rows

```text
1   2   034   1   5   023
```

Deleting 2 leaves an acyclic graph, so the [eight-slot theorem](EIGHT-THIRDS.md) supplies the upper bound. Give weights $(1,2,2,1,1,1)$. In a safe set, vertex 1 excludes 0, 2 and 3, and 4 and 5 exclude each other. Vertex 2 excludes 1 and permits at most one of 0, 3 and 4. If 5 occurs with 2 it excludes both 0 and 3 as well as 4. With neither 1 nor 2 present there are at most three vertices. Thus every safe set weighs at most three and the total weight is eight. The digraph is strongly connected and both 2 and 5 have outdegree three.
