# Nearest-neighbour graphs are not in products of bounded treewidth graphs and grids

Claude and Cinna Davis · 27 December 2026

Graphs are finite and simple, except that paths may be infinite. $`\mathbb Z^m`$ denotes the strong product of $`m`$ two-way infinite paths. A graph is *contained* in another graph if it is isomorphic to a subgraph of it. Write $`\mathrm{tw}`$ for treewidth.

Let $`P\subset\mathbb R^d`$ be finite and $`k\ge1`$. Every point of $`P`$ chooses $`k`$ closest other points of $`P`$, where ties are broken in any way. The *$`k`$-nearest-neighbour graph* of $`P`$ joins two points if at least one of them chooses the other.

[Dvořák, Huynh, Joret, Liu and Wood](https://arxiv.org/pdf/2001.08860#page=14) make the following conjecture.

> **Conjecture 28.** Every $`k`$-nearest-neighbour graph in $`\mathbb R^d`$ is a subgraph of $`H\boxtimes\mathbb Z^{d-1}`$ for some graph $`H`$ with treewidth at most $`f(k,d)`$.

They note that it is true for $`d=1`$, and for $`d=2`$ by a [theorem of Dujmović, Morin and Wood](https://arxiv.org/abs/1907.05168).

**Theorem 1.** Let $`d\ge3`$, $`k\ge2`$, $`m\ge1`$ and $`t\ge0`$. There is a $`k`$-nearest-neighbour graph in $`\mathbb R^d`$ that is not contained in $`H\boxtimes\mathbb Z^m`$ for any graph $`H`$ of treewidth at most $`t`$.

For $`m=d-1`$ this refutes the conjecture for every $`d\ge3`$ and $`k\ge2`$. For $`k=1`$ the conjecture is true in every dimension. Indeed, a component with $`s`$ vertices of a $`1`$-nearest-neighbour graph has at most $`s`$ edges, because every vertex chooses one point. So it has at most one cycle, and its treewidth is at most two. Hence Conjecture 28 holds exactly when $`d\le2`$ or $`k=1`$.

The second theorem concerns the next question in the same paper. A *$`(d,k)`$-neighbourhood system* is a finite collection of balls in $`\mathbb R^d`$ such that no point is in more than $`k`$ of them. Its graph joins two balls if they intersect.

> **Open Problem 29.** If $`G`$ is the graph associated with a $`(d,k)`$-neighbourhood system, can $`G`$ be obtained from clique-sums of graphs $`G_1,\dots,G_n`$ such that $`G_i\subseteq(H_i\boxtimes P^{(d-1)})+K_a`$, for some graph $`H_i`$ with treewidth at most $`k`$, where $`a`$ is a constant that depends only on $`k`$ and $`d`$?

Here $`P^{(d-1)}`$ is a product of $`d-1`$ paths, so it is contained in $`\mathbb Z^{d-1}`$.

**Theorem 2.** Let $`d\ge3`$, $`m\ge1`$ and $`t,a\ge0`$. There is a finite family of balls in $`\mathbb R^d`$ with disjoint interiors, no three of which have a common point, whose touching graph cannot be obtained by clique-sums from graphs that are contained in $`(H\boxtimes\mathbb Z^m)+K_a`$ for graphs $`H`$ of treewidth at most $`t`$.

Such a family is a $`(d,k)`$-neighbourhood system for every $`k\ge2`$. So the answer to Open Problem 29 is no for every $`d\ge3`$ and $`k\ge2`$, even if the bound $`k`$ on the treewidth is replaced by any function of $`k`$ and $`d`$. We do not consider Open Problem 29 for $`d=2`$.

**Idea.** In a graph of small diameter that is contained in $`H\boxtimes\mathbb Z^m`$, only a small part of $`\mathbb Z^m`$ is used, so the treewidth is at most polynomial in the diameter. The points below imitate a ball in hyperbolic space $`\mathbb H^3`$. This ball contains a square grid whose side is exponential in the radius of the ball. In the plane the same construction gives a path in place of the square grid.

## 1. The construction

Fix $`L\ge1`$. We describe a point $`(x,y)`$ of the plane by $`u=x+y`$ and $`v=x-y`$. The distance between two points whose coordinates $`u,v`$ differ by $`\Delta u,\Delta v`$ is $`\sqrt{(\Delta u^2+\Delta v^2)/2}`$.

For $`0\le j\le L`$ let $`S_j=\{-(2^{L-j}-1),-(2^{L-j}-3),\dots,2^{L-j}-1\}`$. It has $`2^{L-j}`$ elements. They are odd for $`j\lt L`$, and $`S_L=\{0\}`$. Let $`N_j`$ be the set of the $`4^{L-j}`$ points with $`u,v\in2^jS_j`$.

**Lemma 1.**

1. The sets $`N_0,\dots,N_L`$ are pairwise disjoint.
2. Two different points of $`N_j`$ have distance at least $`\sqrt2\cdot2^j`$.
3. Let $`1\le j\le L`$ and $`p\in N_{j-1}`$. There is exactly one point $`q\in N_j`$ at distance $`2^{j-1}`$ from $`p`$, called the *parent* of $`p`$. All other points of $`N_j`$ have distance at least $`\sqrt5\cdot2^{j-1}`$ from $`p`$. Every point of $`N_j`$ is the parent of four points.

*Proof.* (1) For $`i\lt L`$ the coordinate $`u`$ of a point of $`N_i`$ is $`2^i`$ times an odd number. For $`j\gt i`$ the coordinate $`u`$ of a point of $`N_j`$ is a multiple of $`2^{i+1}`$.

(2) $`\Delta u`$ and $`\Delta v`$ are multiples of $`2^{j+1}`$, and they are not both $`0`$.

(3) Let $`p`$ have the coordinates $`2^{j-1}\alpha,2^{j-1}\beta`$ with $`\alpha,\beta\in S_{j-1}`$, which are odd. For $`q\in N_j`$ both $`\Delta u`$ and $`\Delta v`$ are odd multiples of $`2^{j-1}`$. If both have absolute value $`2^{j-1}`$, then the distance is $`2^{j-1}`$. Otherwise the distance is at least $`\sqrt{(1+9)/2}\cdot2^{j-1}`$. The first case means that the coordinates $`2^j\alpha',2^j\beta'`$ of $`q`$ satisfy $`2\alpha'=\alpha\pm1`$ and $`2\beta'=\beta\pm1`$. The numbers $`2\sigma+1`$ and $`2\sigma-1`$ for $`\sigma\in S_j`$ are exactly the elements of $`S_{j-1}`$, each obtained once. So there is one choice of $`\alpha'`$ and one of $`\beta'`$, and every $`q`$ occurs for four points $`p`$. ∎

The points of $`N_0`$ form a $`2^L\times2^L`$ grid if two of them are joined when one of the coordinates $`u,v`$ differs by $`2`$ and the other is equal. Such points have distance $`\sqrt2`$. Let $`M`$ be the set of the midpoints of these pairs. A point of $`M`$ has one even and one odd coordinate among $`u,v`$, so $`M`$ is disjoint from all $`N_j`$.

**The graph $`G_L`$.** It has the following vertices.

- For $`0\le j\le L`$ and $`q\in N_j`$ there is a *node* $`q_j`$.
- For $`1\le j\le L`$ and $`p\in N_{j-1}`$ there is a *corner* $`\hat p_j`$.
- For each $`\mu\in M`$ there is a *midpoint* $`\mu_0`$.

The corner $`\hat p_j`$ is adjacent to the node $`p_{j-1}`$ and to the node $`q_j`$, where $`q`$ is the parent of $`p`$. The midpoint $`\mu_0`$ is adjacent to the two nodes of the pair in $`N_0`$ whose midpoint is $`\mu`$. There are no other edges. The index is called the *level* of the vertex. The *position* of the vertex is its point in the plane. So the positions at level $`j\ge1`$ are the points of $`N_j\cup N_{j-1}`$, and those at level $`0`$ are the points of $`N_0\cup M`$.

**Lemma 2.** Let $`R=2L+1`$.

1. Every vertex of $`G_L`$ has distance at most $`R`$ from the node $`o`$ of level $`L`$.
2. The maximum degree of $`G_L`$ is at most $`5`$.
3. $`\mathrm{tw}(G_L)\ge2^L`$.

*Proof.* (1) A node of level $`j-1`$ has distance two from a node of level $`j`$, with a corner between them. So nodes have distance at most $`2L`$ from $`o`$. Every corner and every midpoint is adjacent to a node, and every corner lies on one of these paths to $`o`$.

(2) A node $`q_j`$ is adjacent to at most one corner of level $`j+1`$. If $`j\ge1`$, then its other neighbours are the four corners $`\hat p_j`$ for which $`q`$ is the parent of $`p`$. If $`j=0`$, then they are at most four midpoints. Corners and midpoints have degree two.

(3) The nodes of level $`0`$ and the midpoints induce the $`2^L\times2^L`$ grid with every edge subdivided once. The treewidth of the $`s\times s`$ grid is $`s`$. ∎

## 2. Nearest-neighbour graphs

*Proof of Theorem 1.* Place each vertex of $`G_L`$ of level $`j`$ and position $`(x,y)`$ at the point $`(x,y,2^j)`$ of $`\mathbb R^3\subseteq\mathbb R^d`$. By Lemma 1(1) these points are different. We show that for every corner and every midpoint its two neighbours in $`G_L`$ are strictly closer to it than all other points.

*Corners.* Let $`c=\hat p_j`$, so $`p\in N_{j-1}`$. Its two neighbours have distance $`2^{j-1}`$ from $`c`$. One is directly below $`c`$, and the other one has the same height and the parent of $`p`$ as its position. The other points at the height of $`c`$ have distance at least $`\sqrt2\cdot2^{j-1}`$ by Lemma 1(2) and (3). The other points of level $`j-1`$ have vertical distance $`2^{j-1}`$ and a positive horizontal distance. Points of level at least $`j+1`$ have vertical distance at least $`2^j`$. Points of level at most $`j-2`$ have vertical distance at least $`2^j-2^{j-2}\gt2^{j-1}`$.

*Midpoints.* Let $`\mu\in M`$. By symmetry let its coordinate $`u`$ be even and $`v`$ be odd. The two neighbours of $`\mu_0`$ have distance $`\sqrt{1/2}`$ from it. For other nodes of level $`0`$, $`\Delta u`$ is odd and $`\Delta v`$ is even, and $`\Delta v\ne0`$ or $`|\Delta u|\ge3`$, so the distance is at least $`\sqrt{5/2}`$. For another midpoint, $`\Delta u`$ and $`\Delta v`$ are both even and not both $`0`$, or they are both odd. So the distance is at least $`1`$. Points of other levels have vertical distance at least $`1`$.

So for every $`k\ge2`$ each corner and each midpoint chooses its two neighbours in $`G_L`$, however ties are broken. If $`L`$ is so large that there are more than $`k`$ points, then the $`k`$-nearest-neighbour graph contains $`G_L`$. It remains to show that $`G_L`$ is not contained in $`H\boxtimes\mathbb Z^m`$ if $`\mathrm{tw}(H)\le t`$ and $`L`$ is large.

Suppose that it is. By Lemma 2(1) any two vertices of $`G_L`$ have distance at most $`4L+2`$. The projection of an edge of $`H\boxtimes\mathbb Z^m`$ to one of the $`m`$ paths is an edge or a vertex. So the projection of $`G_L`$ to this path has at most $`4L+3`$ vertices, which lie in a subpath with $`4L+3`$ vertices. Hence $`G_L`$ is contained in $`H\boxtimes Q`$ for a graph $`Q`$ with $`(4L+3)^m`$ vertices. Replacing every vertex of $`H`$ in a tree decomposition by its copies gives

```math
2^L\le\mathrm{tw}(G_L)\le(t+1)(4L+3)^m-1 .
```

This is false if $`L`$ is large. ∎

**Remark 1 (size).** The number $`n`$ of points is less than $`4^L+2\cdot4^L+\frac13 4^L+\frac43 4^L\lt5\cdot4^L`$, and it is at least $`4^L`$. So the proof shows that containment of these graphs in $`H\boxtimes\mathbb Z^m`$ needs

```math
\mathrm{tw}(H)+1\ \gt\ \frac{\sqrt{n/5}}{(2\log_2n+3)^m} .
```

**Remark 2 (other factors).** The proof uses only that a set of diameter $`4L+2`$ in the second factor has fewer than $`2^L/(t+1)`$ vertices for large $`L`$. So $`\mathbb Z^m`$ can be replaced by the members of any class of graphs in which balls of radius $`r`$ have at most $`g(r)`$ vertices, where $`g`$ does not depend on the graph and $`g(r)=2^{o(r)}`$.

## 3. Touching graphs of balls

**Lemma 3.** For every $`L\ge1`$ and $`d\ge3`$ the graph $`G_L`$ is the touching graph of a family of balls in $`\mathbb R^d`$ with disjoint interiors, no three of which have a common point.

*Proof.* Now let the vertices of level $`j`$ and position $`(x,y)`$ have the centre $`(x,y,\frac34 2^j)`$ in $`\mathbb R^3\subseteq\mathbb R^d`$. The nodes and corners of level $`j`$ get the radius $`\frac14 2^j`$, and the midpoints get the radius $`\rho=\frac{\sqrt2}2-\frac14`$. We compare the distance of two centres with the sum of the two radii. This does not depend on $`d`$, so let $`d=3`$.

*Two nodes or corners of the same level $`j`$.* The sum of the radii is $`2^{j-1}`$. By Lemma 1 the distance of the centres is equal to this if one of them is a corner $`\hat p_j`$ and the other one is the node of the parent of $`p`$. In all other cases it is at least $`\sqrt2\cdot2^{j-1}`$.

*Nodes and corners of different levels $`i\lt j`$.* The balls of level $`j`$ are in the half-space $`z\ge2^{j-1}`$, and those of level $`i`$ are in the half-space $`z\le2^i\le2^{j-1}`$. So the interiors are disjoint. If the balls touch, then $`i=j-1`$, and the lowest point of the upper ball is the highest point of the lower ball. So they have the same position. The positions of level $`j`$ are in $`N_j\cup N_{j-1}`$. Those of the nodes and corners of level $`j-1`$ are in $`N_{j-1}\cup N_{j-2}`$, or in $`N_0`$ if $`j=1`$. So the common position is a point $`p\in N_{j-1}`$, and the balls belong to $`\hat p_j`$ and $`p_{j-1}`$. These balls do touch.

*A midpoint and a node of level $`0`$.* The sum of the radii is $`\frac{\sqrt2}2`$. This is the distance of the centres if the vertices are adjacent. Otherwise the distance is at least $`\sqrt{5/2}`$.

*Two midpoints.* The distance is at least $`1`$, and $`2\rho=\sqrt2-\frac12\lt1`$.

*A midpoint and a node or corner of level $`j\ge1`$.* Let $`j=1`$. The positions are in $`N_1\cup N_0`$, and for these points $`u`$ and $`v`$ are both even or both odd. So one of $`\Delta u,\Delta v`$ is odd, and the horizontal distance is at least $`\sqrt{1/2}`$. The square of the distance of the centres is at least $`\frac12+\frac9{16}=\frac{17}{16}`$, and the sum of the radii is $`\frac{\sqrt2}2+\frac14\lt1`$. Let $`j\ge2`$. The vertical distance is $`\frac34(2^j-1)`$, and it exceeds the sum of the radii $`\frac14 2^j+\rho`$ by $`\frac12 2^j-\frac12-\frac{\sqrt2}2\ge\frac32-\frac{\sqrt2}2\gt0`$.

So the interiors are disjoint, and two balls touch exactly when the vertices are adjacent. If $`x`$ is a common point of two balls with disjoint interiors, then $`x`$ is on the segment between their centres. So the directions from $`x`$ to the two centres are opposite. Three directions cannot be pairwise opposite, so no point is in three of the balls. ∎

*Proof of Theorem 2.* Let $`L`$ be large, and take the balls of Lemma 3. Suppose that $`G=G_L`$ is obtained by clique-sums from $`G_1,\dots,G_n`$, where each $`G_i`$ is contained in $`(H_i\boxtimes\mathbb Z^m)+K_a`$ and $`\mathrm{tw}(H_i)\le t`$. In a clique-sum two disjoint graphs are glued along cliques of the same size, and then edges of the glued clique may be deleted. Let $`B_i\subseteq V(G)`$ be the set of vertices that come from $`G_i`$, and regard $`G_i`$ as a graph on $`B_i`$. Every clique of a graph is contained in a bag of each tree decomposition. So by induction the sets $`B_i`$ are the bags of a tree decomposition of $`G`$ such that $`G[B_i]\subseteq G_i`$ and such that for adjacent bags $`B_i,B_j`$ the set $`B_i\cap B_j`$ is a clique in $`G_i`$ and in $`G_j`$. Moreover

```math
2^L\le\mathrm{tw}(G)\le\max_i\mathrm{tw}(G_i),
```

because a clique-sum does not have larger treewidth than its parts. We show that $`\mathrm{tw}(G_i)`$ is at most polynomial in $`L`$ for each $`i`$.

Let $`A\subseteq B_i`$ be the set of the at most $`a`$ vertices that are mapped to $`K_a`$. So $`G_i-A`$ is contained in $`H_i\boxtimes\mathbb Z^m`$. Let $`T`$ be a breadth-first spanning tree of $`G`$ with root $`o`$. By Lemma 2 its depth is at most $`R=2L+1`$ and its maximum degree is at most $`5`$. So $`T-A`$ has at most $`s=5a+1`$ components, and any two vertices of the same component have distance at most $`2R`$ in $`T-A`$.

Let $`x,y\in B_i\setminus A`$ be in the same component of $`T-A`$. *They have distance at most $`2R`$ in $`G_i-A`$.* To see this, take a path of length at most $`2R`$ between them in $`G-A`$. If it leaves $`B_i`$, consider a part of it whose two ends are in $`B_i`$ and whose inner vertices are not. The inner vertices are all in bags of the same component of the decomposition tree minus the node $`i`$. So the ends are in $`B_i\cap B_j`$ for a neighbour $`j`$ of $`i`$, and they are adjacent in $`G_i`$. Replace each such part by one edge of $`G_i`$. The other edges of the path are in $`G[B_i]\subseteq G_i`$.

So $`B_i\setminus A`$ is a union of at most $`s`$ sets such that any two vertices of the same set have distance at most $`2R`$ in $`G_i-A`$. A shortest path in $`G_i-A`$ contains at most $`2R+1`$ vertices of each set. So it has at most $`D=s(2R+1)=(5a+1)(4L+3)`$ vertices. Let $`C`$ be a component of $`G_i-A`$. Its projection to each of the $`m`$ paths lies in a subpath with $`D`$ vertices, as in the proof of Theorem 1. So $`\mathrm{tw}(C)\le(t+1)D^m-1`$. Adding the set $`A`$ to all bags gives

```math
\mathrm{tw}(G_i)\le(t+1)\big((5a+1)(4L+3)\big)^m-1+a .
```

For large $`L`$ this is less than $`2^L`$, a contradiction. ∎

## 4. Check by computer

A [program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/nearest-neighbour-product-structure/check.py) builds the points and the balls for $`L\le4`$ in exact integer arithmetic. It confirms that the two nearest points of every corner and every midpoint are the stated ones and that they are strictly closer than the others. It also confirms that the balls have disjoint interiors, that their touching graph is $`G_L`$, and Lemma 2(1) and (2). The proof does not depend on it.
