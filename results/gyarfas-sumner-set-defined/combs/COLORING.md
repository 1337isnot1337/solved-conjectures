# Coloring from differences of neighborhoods in both directions

[Applications to induced caterpillars](PROOF.md) · [Scope and checks](README.md)

Use an orientation of a finite triangle-free graph. Write $N^+(x)$ for successors and $N^-(x)$ for predecessors. Fix positive integers $k,a$. For each sign suppose we have a finite sequence of families of vertex sets. Call each member of a family a piece. The two sequences may have different lengths.

* Every family contains all singletons. At the last index each piece has size at most $k$.
* For any forward piece $Y$ at an earlier index and distinct $x,y_1,\ldots,y_k$ in $Y$, the set

```math
 N^+(x)\setminus\bigcup_{i=1}^k N^+(y_i)
```

is covered by at most $a$ forward pieces at the next index. Impose the reverse condition for the backward sequence.

**Lemma.** Let $X$ be a vertex subset. Suppose each $N^+(x)\cap X$ for $x\in X$ is covered by at most $b$ forward pieces at one common index and each $N^-(x)\cap X$ by at most $b$ backward pieces at another common index, where $b\ge1$. Then $\chi(G[X])$ is bounded in terms of $k,a,b$ and the remaining numbers of steps in the two sequences.

For $k=1$ the two directed differences control the symmetric difference of individual neighborhoods. For larger $k$ we compare unions over small groups. This allows a single vertex to have many different neighbors from another in the same piece.

## Induction and cover numbers

Induct on the sum of the remaining step counts, allowing arbitrary $b$. If either index is last then the outdegree or indegree in $X$ is at most $bk$. The average degree in each induced subgraph is at most $2bk$, giving $2bk+1$ colors by removing a vertex of low degree repeatedly and coloring in reverse order.

Otherwise write $D^\pm(x)=N^\pm(x)\cap X$ and use $D^\pm(A)$ for the union over $x\in A$. Let $\nu^+(Z)$ count the fewest **next** forward pieces covering $Z$, and define $\nu^-$ in reverse. These numbers are finite by the singleton assumption, monotone and subadditive. The families and their defining tests on full neighborhoods are unchanged throughout the induction.

Use the constants

```math
\begin{aligned}
 L&=bk+k,\qquad H=b(b+1)+k,\qquad M=\max(H,bL+k),
 \\ C&=aL\binom{L}{k},\qquad d=2aL,
 \\ K&=1+a2^M+M(d+C)+b .
\end{aligned}
```

On the set of vertices with $\nu^+(D^+(x))\le K$ use induction, advancing the forward index, with cover bound $K$. Among the rest do the same in reverse for vertices with $\nu^-(D^-(x))\le K$. Use distinct palettes. On the remaining set $U$ both cover numbers exceed $K$. We still measure them in $X$.

We use two consequences of the difference condition, stated in the forward direction. They apply also in reverse.

1. **Comparison.** Suppose $A,B$ are $L$-element groups, each contained in some current forward piece, and a single current forward piece contains at least $k$ members of each. Then
   $`\nu^+(D^+(A)\mathbin{\triangle}D^+(B))\le d`$.
   Indeed choose $k$ members from each group in the common piece. The chosen members of $A$ cover its forward union up to cost $a(L-k)$, by applying the condition to each remaining member in the piece containing all of $A$. Comparing the chosen members of $A$ against those of $B$ in the common piece costs at most $ak$ more. A member common to both selections costs zero. Thus the directed difference costs at most $aL$. Exchange $A,B$ for the other direction.
2. **Exceptions.** For such a group $A$, the set $E^+(A)$ of vertices in $D^+(A)$ reached by fewer than $L-k+1$ members of $A$ costs at most $C$ in forward cover number. For each possible choice of $k$ missing members, the part of the union they miss costs at most $a(L-k)$ by the same argument.

## Representatives

Consider all $L$-element subsets of $U$ contained in one current forward piece and also in one current backward piece. Choose a maximal collection $\mathcal S$ of these groups such that any two distinct groups $A,B$ satisfy

```math
 \nu^+(D^+(A)\mathbin{\triangle}D^+(B))>d
 \quad\text{or}\quad
 \nu^-(D^-(A)\mathbin{\triangle}D^-(B))>d.
```

Assign each $y\in U$ to any group $A\in\mathcal S$ satisfying

```math
 \nu^\pm(D^\pm(y)\setminus D^\pm(A))\le d
 \quad\text{for both signs}.
```

When no such group exists give $y$ its own singleton as representative. Write $A_y$ for the representative. Every member of any eligible $L$-element group has a nonsingleton representative by maximality, even if the eligible group was omitted. A member need not be assigned to a group that contains it.

## Bounding the number of representatives on a piece

Fix a current forward piece $Y$. We show that fewer than $bL+k$ singleton representatives and fewer than $H$ nonsingleton representatives occur on $Y\cap U$.

For the first claim, take $bL+k$ vertices with singleton representatives. Choose one of them, $u$. For each choice of $k$ of the vertices, the part of $D^+(u)$ missed by all $k$ costs at most $a$ by the piece property, or is empty if $u$ is among the $k$. Summing these costs gives at most $a2^M$. Some successor $t\in X$ of $u$ therefore receives arcs from all but at most $k-1$ of the chosen vertices. Its predecessors in $X$ are covered by $b$ current backward pieces. At least $L$ chosen vertices lie together in one of them. They form an eligible group, a contradiction.

For the second claim suppose $y_1,\ldots,y_H$ have different nonsingleton representatives $A_1,\ldots,A_H$ on the piece. As above, in $D^+(y_1)$ exclude the points missed by any $k$ of these vertices, at total cost at most $a2^M$. Also exclude, for each $i$,

```math
 (D^+(y_i)\setminus D^+(A_i))\ \cup\ E^+(A_i).
```

The added cost is at most $H(d+C)$. By the choice of $K$ a point $t$ remains. At least $H-k+1$ groups have at least $L-k+1$ members sending arcs to $t$. Among the $b$ backward pieces covering $D^-(t)$, each such group has at least $k$ members in some one piece, since $L-k+1\ge bk$. At least $b+1$ groups use the same piece. By the reverse comparison their backward unions have pairwise symmetric differences of backward cost at most $d$.

Choose any member $u$ of the first of these $b+1$ groups. In $D^-(u)$ discard the points outside the backward union of any of these groups, and also their $E^-$ exceptions. The cost is at most $(b+1)(d+C)$, less than $K$. A remaining point is a predecessor of at least $L-k+1$ members of each group. Its $b$ forward pieces now put at least $k$ members of each of two groups in one common forward piece. The forward comparison gives distance at most $d$ as well. This contradicts the separation of $\mathcal S$.

## Coloring the retained arcs

For an arc $x\to y$ of $U$, retain it if $y\in D^+(A_x)$. For each retained arc between different representatives draw an auxiliary arc from $A_x$ to $A_y$. For a fixed source representative $A$, all heads are represented on $D^+(A)\cap U$. This is covered by at most $Lb$ forward pieces. The preceding bounds give auxiliary outdegree at most

```math
 B=Lb(bL+k+H).
```

Color the auxiliary graph with $2B+1$ colors by the average degree argument, and give each vertex the color of its representative.

Within a single representative class for $A$, every head of a retained internal arc belongs to the union of at most $L$ successor sets of members of $A$. Each is independent by triangle-freeness. Color this union with at most $L$ colors using the first containing set, with an extra color for the rest. The combined coloring with $(2B+1)(L+1)$ colors separates all retained arcs.

In any resulting color class $Z$, for $x\in Z$ all successors there lie in $D^+(x)\setminus D^+(A_x)$, costing at most $d$ next forward pieces. This is automatic also for a singleton representative. The backward cover is inherited. Advance the forward index and apply induction on $Z$ with cover bound $\max(b,d)$. Using disjoint palettes completes the proof.
