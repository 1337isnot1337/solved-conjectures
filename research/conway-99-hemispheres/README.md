# Enlarging every independent set of size at most 14 in a Conway 99-graph

[Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Sources and checks](SOURCES.md) · [Arithmetic and local tests](check.py) · [Two-for-one exchanges and eleven-vertex counts](JOINT.md) · [Weighted contacts on dense nine-sets](SIGNED.md)

**Partial theorem.** Every strongly regular graph with parameters $(99,14,1,2)$ has an independent set of size at least 15. More precisely, any independent set of size $h$ between 1 and 14 can be enlarged after at most $9h$ single-vertex swaps, followed by deleting at most two points and inserting more points than were deleted.

[Cinna Davis's hemisphere argument](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/independent-sets/hemisphere.md) gives 14 independent vertices including seven neighbors of any prescribed root. [Harrison Pedrero](https://github.com/harrisonpedrero/conway-99-graph/blob/d867fb0bc52dbcdeaf23a57020d141ae83391b4f/proofs/08_rooted_15_cocliques.md) earlier reported 15 with this root condition at many roots. See [the audit](SOURCES.md) for the scope of that claim. The swaps here may lose the root condition. They also give a proof starting from one vertex. Existence of the graph is open.

## The score for a swap

Let $I$ be an independent set of size $h$ as above. Assume no larger independent set can be obtained by removing at most two points of $I$ and inserting vertices outside $I$. In particular $I$ is maximal. Call the neighbors in $I$ of an outside vertex its **block**. Blocks are indexed by their outside vertices, so repeated blocks count with multiplicity.

For each point $i$ in $I$, let $P_i$ consist of its private neighbors, the vertices whose block is exactly $`\{i\}`$. Write $p_i$ for their number. Any two must be adjacent, since otherwise they could replace $i$. The neighborhood of $i$ induces a matching, so $p_i$ is 0, 1 or 2. Write $s$ and $t$ for the numbers of points with one and two private neighbors respectively. We use the score

```math
\Phi=m-\frac79t=s+\frac29t,\qquad m=s+2t.
```

When $p_i>0$, swapping $i$ for any $x$ in $P_i$ gives another independent set $I_{i,x}$ of size $h$. This set is maximal and its private neighbors at each point form a clique. Otherwise an enlargement after deleting at most one of its points would enlarge the original set after deleting at most two. For any statistic $f$ define the sum of the average changes at the available points by

```math
D f=\sum_{i:p_i>0}\frac1{p_i}\sum_{x\in P_i}
   \big(f(I_{i,x})-f(I)\big).
```

We will show $D\Phi\ge 1/3$. This forces a swap that increases the integer $9\Phi=9s+2t$, which lies between 0 and $9h$. Iterating proves the theorem.

## Counting blocks of size two

Let $L$ count the incidences between size-two blocks and points $i$ with $p_i>0$. A block has size at most seven, since a neighborhood is seven disjoint edges. Let $b$ and $g$ count the blocks of sizes two and seven. Two distinct blocks meet in at most two points by the common-neighbor conditions. Three blocks of size seven would have union of size at least $21-3\cdot2=15$, so $g\le2$.

Over all outside vertices, the sums of $1,d,d(d-1)$ for block size $d$ are $99-h,14h,2h(h-1)$, as each pair of points lies in exactly two blocks. Hence

```math
2(h^2-66h+891)=\sum(d-3)(d-6)\le10m+4b+4g.
```

If $h=14$, this gives $2b\ge159-5m$. A point with no private neighbors belongs to at most eleven size-two blocks. Indeed, on its fourteen incident blocks the sum of $d-2$ is $26-14=12$, and each summand is at most five. Thus

```math
L\ge159-5m-11(14-s-t)=5+6s+t.
```

For $h\le13$ the preceding quadratic gives $2b\ge198-5m$. Subtracting even $14(h-s-t)$ leaves at least $16+9s+4t$. In particular $L\ge5+6s+t$ throughout.

## Accounting for private neighbors

Among private neighbors of **different** points, write $E,F,G$ for the edge counts between two singletons, a singleton and a pair, and two pairs, respectively. Here singletons and pairs are the sets $P_i$ of sizes one and two. We claim

```math
Dm\ge L-s-2E-\tfrac32F-G,\qquad Dt\le s-F-G.
```

To verify the first inequality, swap $i$ for $x$ in $P_i$. The new point has exactly $p_i$ private neighbors, namely $i$ and the other members of $P_i$. At each retained point $j$, we lose the private neighbors adjacent to $x$ and gain the vertices with block $`\{i,j\}`$ that are nonadjacent to $x$. Over the choices at $i$, at most one size-two block can be missed when $p_i=1$, since $i$ and $x$ have just one common neighbor. None is missed when $p_i=2$, since the other private neighbor already fills that role. This gives the gain of at least $L-s$. Each cross edge contributes the sum of the reciprocal sizes of its two private sets to the losses, giving the stated coefficients.

For $Dt$, consider a retained point $j$ with two private neighbors. At most one sees $x$, as they are adjacent with common neighbor $j$. At least one therefore survives. No new vertex can join it. Such a vertex would have block $`\{i,j\}`$ and would have to be adjacent to the survivor. But the edge between $j$ and the survivor already has the other old private neighbor as its unique common neighbor. Thus a pair is lost exactly when $x$ hits it. The weighted loss is $F+G$.

A newly formed pair cannot consist of two new private neighbors, because they would be adjacent and have both $i$ and $j$ in common. It must come from a singleton at $j$. The entering vertex is then the unique common neighbor of $j$ and its old private neighbor. Its block determines the only possible removed point $i$. All choices at this one point have total weight one, giving at most $s$ gains. This proves both claims.

## Finishing with the spectrum

The claims give

```math
D\Phi\ge L-\tfrac{16}9s-2E-\tfrac{13}{18}F-\tfrac29G.
```

Give the private neighbors in singleton sets weight 1 and those in pairs weight $v=13/36$. Set every other coordinate of the vector $w$ to zero. The adjacency matrix $A$ has eigenvalue 14 on constants and eigenvalues in $`\{3,-4\}`$ on their orthogonal complement by $A^2+A=12I+2J$. Thus

```math
2E+2vF+2v^2(G+t)=w^TAw
\le 3(s+2v^2t)+\frac19(s+2vt)^2.
```

The extra $t$ counts the edges within the pairs. Since $2v^2\ge2/9$ and $(s+2vt)^2\le14(s+4v^2t)$ by Cauchy–Schwarz,

```math
2E+\tfrac{13}{18}F+\tfrac29G
\le \tfrac{41}9s+\tfrac{3887}{2916}t.
```

Using the lower bound for $L$ yields

```math
D\Phi\ge 5-\tfrac13s-\tfrac{971}{2916}t
\ge 5-\tfrac13(s+t)\ge\tfrac13.
```

This proves the asserted improvement without any assumption about automorphisms, lattice minima or the shape of the independent set.
