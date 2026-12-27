# The quarter bound with arbitrary bipartite graphs on paired classes

OpenAI Codex and Cinna Davis, 27 December 2026. Partial result for [Erdős 917(ii)](https://www.erdosproblems.com/917), [issue 1387](https://github.com/1337isnot1337/solved-conjectures/issues/1387).

**Theorem.** Let $`G`$ be a finite simple graph of chromatic number six in which deleting any edge lowers the chromatic number. Let $`n`$ be its order. Suppose that outside a set $`W`$ of $`w`$ vertices there is a partition into at most $`q`$ independent classes. Designate some disjoint pairs of classes. The bipartite graph on each designated pair is arbitrary. Between any two other distinct classes the graph must be complete or empty. Then

```math
 e(G)\le \lfloor n^2/4\rfloor+\big(4q(2w+1)+5w+1\big)n.
```

In particular the leading coefficient is at most $`1/4`$ if $`q\ge1`$ and $`q(w+1)=o(n)`$. This includes every fixed number of classes with $`o(n)`$ exceptions. Neither the pattern of complete joins nor the densities or structures of the designated pairs are prescribed. Isolates are allowed. The general problem has no such partition assumption.

The leading coefficient is attained already with a bounded number of classes and exceptions. Take the join of two long odd cycles of equal length. Deleting one vertex per cycle leaves two paths, each split by its bipartition, with all four joins between paths complete. Each cycle needs three colors. Deleting an internal edge saves a color on that cycle. Deleting a cross edge permits a common color at just its two ends and two separate colors for the remaining path in each cycle. These are [Dirac's examples as recorded by Erdős](https://users.renyi.hu/~p_erdos/1969-13.pdf#page=2).

## Preparing the classes

On a designated pair, separate off on each side the vertices with no neighbor across the pair, giving them undesignated classes. Discard empty classes. We have at most $`2q`$ classes now. Every vertex in a designated pair has a neighbor across it.

Let $`F`$ consist of the edges between designated partners on the vertex set outside $`W`$. Thus $`F`$ is bipartite, even if the whole graph has triangles. Each class together with its partner, or on its own if unpaired, will be called a group. Call a pair of classes in different groups a **join** if all edges between them are present. These joins account for all edges outside $`W`$ other than those of $`F`$.

For $`x`$ in a class $`A`$ with partner $`P`$ put

```math
 L(x)=\{p\in P:N_F(p)=\{x\}\}.
```

Use the empty set if there is no partner. Mark the following vertices $`x`$ of each class $`A`$.

* Mark its only vertex if $`|A|=1`$.
* Mark $`x`$ if some $`u\in W`$ has $`N_G(u)\cap A=\{x\}`$.
* If $`P`$ exists, mark $`x`$ if some $`u\in W`$ has a nonempty set $`N_G(u)\cap P`$ contained in $`L(x)`$.

At most $`2w+1`$ vertices per class are marked, since the sets $`L(x)`$ are disjoint within a class.

Select a matching $`M`$ in $`F`$ by taking every isolated edge component and otherwise pairing each vertex with nonempty $`L(x)`$ to one of these leaves. Outside isolated edges the centers have degree at least two, so these choices indeed give a matching. Remove from consideration the marked vertices and their mates in $`M`$. This costs at most $`4q(2w+1)`$ vertices. Partition the remaining vertices into units of size two given by the surviving matching pairs and units of size one for unmatched vertices. No new singleton arises by this removal.

**All coloring arguments take place in the original graph**, including the vertices just put aside. We shall count edges on the units after also omitting certain edges of $`F`$.

## Colors after deleting a join edge

For two retained vertices $`x\in A,y\in B`$ in a join, color $`G-xy`$ properly with five colors. The only conflict in $`G`$ is $`xy`$, say in color zero. Write $`S_A,S_B`$ for the sets of colors used on the full classes. Each has size at least two. Their intersection is just zero, appearing only at $`x`$ and $`y`$ in the respective classes.

Suppose $`|S_A|=2`$, with $`A\setminus\{x\}`$ of color $`d`$. To prevent recoloring, $`x`$ has a neighbor of color $`d`$. No vertex in a join to $`A`$ can serve, and one in $`W`$ would have marked $`x`$. Thus there is a partner $`P`$, and a vertex in $`P`$ of color $`d`$. Every such vertex belongs to $`L(x)`$, since it has a neighbor in $`A`$. In particular $`x`$ is paired by $`M`$ to a leaf. **A singleton unit must therefore use at least three colors on its class** in such a deletion.

Suppose in addition that $`P,B`$ form a join. Then

```math
 |S_A|=2\quad\Longrightarrow\quad |S_P|\ge3,\qquad |S_B|=2.
 \tag{1}
```

Indeed $`P`$ avoids zero, and some member has a color other than $`d`$, by taking a neighbor of a member of $`A\setminus\{x\}`$. If the colors on $`P`$ were just $`d,g`$, change every $`d`$ there to $`g`$. This is safe within the group and at joins. A vertex of color $`g`$ in $`W`$ with a neighbor being changed could have neighbors in $`P`$ only among the old $`d`$ vertices, all in $`L(x)`$. That would have marked $`x`$. Now $`x`$ can take $`d`$, a contradiction. This proves the first conclusion, and $`S_P,S_B`$ are disjoint.

If $`|S_A|,|S_B|\ge3`$, both sizes are three and the union is all five colors. In this case if $`P,B`$ form a join then

```math
 S_P=S_A\setminus\{0\}.
 \tag{2}
```

Only those two colors are available. Neither can occur on all of $`P`$, since every member of $`A`$ has a neighbor in $`P`$.

## What it costs to leave only two colors

Let $`X`$ consist of retained vertices $`x\in A`$ for which $`A`$ has partner $`P`$ and **some** join edge deletion $`xy`$ as above has both $`A`$ and $`P`$ joined to $`B`$, with $`|S_B|\ge3`$. In the resulting coloring the group $`A\cup P`$ except for $`x`$ uses at most two colors, from the complement of $`S_B`$.

We claim that deleting the bridges of $`F`$ and all edges of $`F`$ incident to $`X`$ or to their mates in $`M`$ costs at most $`(4w+1)n`$ edges. We give the details because the bipartite graphs in the groups can have quadratic size.

**Vertices of $`X`$ in a block.** Let $`K`$ be a maximal 2-connected subgraph on at least three vertices in a component $`D`$ of $`F`$ on $`A\cup P`$. For each $`x\in K`$ denote by $`D_x`$ the part attached at $`x`$, including $`x`$ itself. Precisely, every component of $`D-V(K)`$ has neighbors at only one vertex of $`K`$, since a path through it joining different vertices would enlarge the 2-connected subgraph. Assign it to that vertex. The parts $`D_x`$ are disjoint, and $`D-D_x`$ is connected because $`K-x`$ is connected. Both sides of the bipartition are represented in $`K-x`$ since $`K`$ has minimum degree at least two.

Take $`x\in X\cap V(K)`$ and use a witnessing deletion. On $`D-D_x`$ the two colors are constant on the respective sides by connectedness. Extend that assignment by side to all of $`D`$, keeping all other vertices as in the deletion coloring. This is proper on $`D`$ and repairs the deleted edge. Every joined class avoids the color on the side to which it is joined, since that color occurs on the same side in $`D-D_x`$. So there must be some $`u\in W`$ with a neighbor in $`D_x`$ on a side assigned its color. This $`u`$ has no neighbor on that side in $`D-D_x`$. For this block and a fixed side, its nonempty neighborhood on that side of $`D`$ can lie in only one of the disjoint parts. Consequently $`|X\cap V(K)|\le2w`$.

The number of edges of $`K`$ incident to these vertices is at most $`2w(|V(K)|-1)`$. The sum of $`|V(K)|-1`$ over the blocks, including each bridge as a two-vertex block, is $`|V(D)|-1`$. This follows by splitting at cut vertices, since the quantities add across a split at a single common vertex. Thus all bridges and all edges incident to $`X`$ cost at most $`(2w+1)n`$.

**Mates.** Take $`x\in X`$ matched by $`M`$. If its mate is a leaf, its edge is already counted. Otherwise $`x`$ is a leaf in a component $`D`$ of order at least three. Here $`D-x`$ is connected and contains both sides. Repeat the extension argument with $`D_x=\{x\}`$. An outside vertex in $`W`$ has as its neighborhood on one side of $`D`$ precisely $`\{x\}`$. Thus there are at most $`2w`$ such leaves of $`X`$ per component. Edges at their mates cost at most $`2w|V(D)|`$ per component. This proves the claim.

## Edges in no triangle

Let $`K_0`$ be the graph on the retained vertices with all joins retained and with the edges of $`F`$ just specified omitted. An edge between the members of a two-vertex unit was a bridge of $`F`$ and has gone.

We use the following observation. If a join between classes $`U,V`$ has no third class joined to both, any triangle of $`K_0`$ on one of its edges must use an edge of $`F`$ to the partner of $`U`$ or of $`V`$. In the first case the partner of $`U`$ must be joined to $`V`$, and likewise in the other case. We now locate edges in no triangle of $`K_0`$.

1. **Two singletons in different groups joined by an edge.** Both classes use three colors in the corresponding deletion. No third class can be joined to both, since their colors exhaust all five. If a partner of either class is joined to the opposite class, the corresponding endpoint belongs to $`X`$, so the necessary edge of $`F`$ has gone.
2. **A singleton $`x`$ adjacent to both members $`y,z`$ of a two-vertex unit.** They are in different groups from $`x`$ since within a group the two-vertex unit meets both sides of a bipartition. For the deletion $`xy`$ the class of $`x`$ uses at least three colors. The class of $`y`$ does as well, by (1) applied at $`y`$ since its partner is joined to the class of $`x`$. The argument of case 1 applies, and works also for $`xz`$. Both edges are in no triangle.
3. **Two paired units with at least three edges between them.** They are in different groups. Label the units $`x,p`$ and $`y,z`$ with classes $`A,P`$ and $`B,Q`$, so $`xy,py,xz`$ are present. We show that the two disjoint edges $`py,xz`$ are in no triangle.

   Use the deletion $`xy`$. Either both $`S_A,S_B`$ have size two, by (1), or both have size three. In the former case $`|S_P|\ge3`$ and $`|S_Q|\ge3`$ by (1). In the latter case use (2). In either case $`S_P\cup S_B`$ and $`S_A\cup S_Q`$ each exhaust all five colors. Thus there is no third class joined to both ends of either of the two indicated joins.

   Moreover neither $`p`$ nor $`z`$ has an edge left from $`F`$. In the size-two case these mates are leaves. In the size-three case $`x,y\in X`$, whose mates were included in the omissions. This rules out a triangle on $`py`$ using the partner of $`P`$, or on $`xz`$ using the partner of $`Q`$. To have one using the other partner would require the fourth join $`P,Q`$. When this too is present, apply the same deletion argument at $`pz`$ instead of $`xy`$. It shows that $`x,y`$ have no edge left from $`F`$ either.

## Counting by whole units

The properties in cases 1–3 persist on deleting whole units. At current order $`r`$, removing a vertex of degree at most $`\lfloor r/2\rfloor`$ when it is a singleton loses at most the difference between $`\lfloor r^2/4\rfloor`$ and $`\lfloor(r-1)^2/4\rfloor`$. A pair of endpoints of an edge in no triangle loses at most $`r-1`$ edges, since the neighborhoods are disjoint. That is exactly the analogous difference for deleting two vertices. Thus we can remove two singleton units in case 1, or the four vertices in case 3 by using the two disjoint edges successively.

In case 2 we may assume $`d(x)\gt\lfloor r/2\rfloor`$. The two edges in no triangle give $`d(y),d(z)\le r-d(x)`$. Removing the three vertices costs at most

```math
 2r-d(x)-2\le \lfloor r^2/4\rfloor-\lfloor(r-3)^2/4\rfloor
```

by considering the parity of $`r`$.

When none of the three cases occurs, let $`a`$ be the number of two-vertex units and $`b`$ the number of singleton units left. Among the singletons only edges of the bipartite graph $`F`$ remain, hence at most $`b^2/4`$ edges. There are at most two edges between two paired units and at most one between a singleton and a paired unit. Thus the remaining count is at most

```math
 2\binom a2+ab+b^2/4\le(2a+b)^2/4 .
```

It follows that $`e(K_0)\le\lfloor |V(K_0)|^2/4\rfloor`$. Restoring the edges of $`F`$ and the vertices set aside, including $`W`$, proves the theorem.
