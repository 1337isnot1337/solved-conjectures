# A cancellation on five vertices

[The two lowest degree layers](README.md) · [Laplacian condition](RESOLVENT.md) · [Review and scope](AUDIT.md)

Use the hypotheses and notation of the [first layer argument](README.md#the-first-layer). A vertex in $L$ is low. Call a vertex of $T$ single if it has one low neighbor. Every vertex of $T$ has at least one low neighbor, and any edge in $T$ has at least one single endpoint by part 2 of the [second layer argument](README.md#an-edge-in-the-second-layer).

**Theorem.** Suppose $b,c$ are adjacent in $T$, with $b$ single and $c$ having at least two low neighbors. The low neighbor of $b$ must also be adjacent to $c$, and $c$ has exactly two low neighbors. Consequently if either second layer has an edge, **both types contain adjacent singles**, giving all twelve path orders with a fixed exterior.

## Reducing the number of attachments

First suppose the low neighbor of $b$ misses $c$. If $c$ has $s\ge3$ low neighbors, delete its edge to one of them, say $x$. The opposite type must join $x$, now of degree $d-1$, to a vertex other than $c$ of current degree $d+s-1$. In particular this vertex cannot be $b$. The low set stays fixed. In the other type $c$ still has $d$ nonlow neighbors and one fewer low neighbor. The same unshared configuration therefore occurs with $s=2$ after iteration.

## Five fixed positions

The five vertices consisting of $b,c$ and their three low neighbors induce a tree. The center has three neighbors in the tree, two leaves and a vertex of degree two. Each of the five vertices has $d-1$ neighbors outside, none low. In the rest of the proof use letters for positions in this tree, with **$`b`$ now denoting the center**. Freeze every edge except those within the five positions. For distinct $b,c,e$ among the five labels, let $F(b,c,e)$ be the [signed weight](README.md#the-signed-equation-on-paths) of the graph on adding

```math
 ab,\quad bz,\quad bc,\quad ce,
```

where $a,z$ are the remaining labels in either order. One such weight is nonzero.

We first have $F(b,c,e)=-F(b,e,c)$. Start with a supported graph and delete $bc$. Its endpoints now have degrees $d+1,d$. Since $ce$ survives, one of $c,e$ must be promoted to keep the low set independent. The center $b$ still has its two low neighbors $a,z$, so the first-layer bound requires $b$ to receive the added edge. Thus the only choices are $bc$ and $be$. The signed card equation proves the identity. This argument works from either nonzero term, so it also covers vanishing entries.

Instead delete $bz$. The deficient $z$ must join a vertex of current degree $d+1$. The internal possibilities are $b$ and $c$. For fixed $z$ the external candidates are independent of the order $abce$. Each nonzero external completion leaves $abce$ a path with both middle vertices single. Indeed $z$ returns to degree $d$ and its new partner was already nonlow. No exterior vertex adjacent to the four positions is low. All these assertions use just the frozen exterior and the prescribed degrees, so they hold even if the initial tree for a particular ordering has zero weight.

By the [path equation](README.md#the-signed-equation-on-paths), for each external candidate the signed completion weight alternates in the four path positions. If nonzero anywhere, it is nonzero with the prescribed sign at every permutation. The card equation, including the two internal choices, therefore gives constants $g_z$ with

```math
 F(b,c,e)+F(c,b,a)=\epsilon(a,b,c,e,z)g_z,
```

where $\epsilon$ is the sign relative to a fixed order of the five labels. The minus sign from moving the exterior sum to the right is absorbed into $g_z$.

Hold $b,c$ fixed. Exchange $a,e$ and add the equations. With $u_i=F(b,c,i)+F(c,b,i)$ this gives $u_a+u_e=0$ for every pair among the three remaining labels. Hence all three values are zero. The left side in the display is now $F(b,c,e)-F(b,c,a)$. Cycle $a,e,z$ and add. This keeps the permutation sign fixed, so $g_a+g_e+g_z=0$ on every triple. Two triples sharing two labels show that all five constants are equal, hence zero.

Thus $F(b,c,e)$ is independent of $e$ for fixed $b,c$. For fixed $b$ the values indexed by $c$ must then be negatives of each other on every pair, by the first signed equation. They all vanish, a contradiction.

## A shared low neighbor

Suppose instead $a$ is the low neighbor of the single vertex and also one of the $s\ge2$ low neighbors of the multiple vertex. Delete the edge between $a$ and the multiple vertex. The opposite completion joins $a$ to a different vertex of current degree $d+s-1$. It cannot be the single vertex since that edge already exists. The low set stays fixed and the multiple vertex retains its $d$ nonlow neighbors. When $s\ge3$ this gives exactly the unshared case just excluded. When $s=2$ it gives adjacent singles. By the path equation both types then contain adjacent singles. The case of an original edge with two single endpoints already gives the same conclusion.
