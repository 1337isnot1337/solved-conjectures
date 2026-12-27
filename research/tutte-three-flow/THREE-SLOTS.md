# Three unused indegree slots

A partial result for Tutte's 3-flow conjecture, <https://github.com/1337isnot1337/solved-conjectures/issues/375>. All graphs here are finite, loopless and 5-regular on $2k$ vertices. In particular the orientation problem asks for indegree one or four at each vertex. Edges have multiplicity throughout.

Use $k-1$ positive vertices with one indegree slot each and $k+1$ negatives with four slots each. Write $b(v)$ for the number of slots. For a set $X$ put

```math
i(X)=\sum_{v\in X}b(v)-e(X),
```

where $e$ counts internal edges. We have $i(V)=3$. Call the choice **feasible** if $i$ is nonnegative on all sets. This is exactly the condition for assigning every edge to a slot at one of its endpoints, by the bipartite matching criterion. Orienting each edge towards its assigned slot leaves three unused slots. If all three can be left at one negative vertex, changing that vertex to positive gives the desired orientation.

Assume that there is a feasible choice. Such a choice exists, for example, if contracting any one edge gives a solution and the original graph has none. Lift a solution to the graph with the edge $uv$ deleted, restoring arbitrary directions on any parallel edges discarded as loops. The two endpoints must have indegree two there, since a nonzero divergence modulo three at either endpoint would allow the missing edge to correct both. Put the edge back with any direction, give both endpoints four slots, and give each other vertex its actual indegree as number of slots. Exactly three slots are unused, so the class sizes are as claimed.

## The saturated set

The function $i$ satisfies

```math
i(X)+i(Y)=i(X\cap Y)+i(X\cup Y)+e(X\setminus Y,Y\setminus X),
```

where the last term counts edges between the indicated sets. Thus there is a largest set $Z$ with $i(Z)=0$. In every assignment the internal edges of $Z$ use all its slots. Choose a feasible assignment of signs maximizing $|Z|$.

Write $W=V\setminus Z$. For $X\subseteq W$ put

```math
f(X)=i(X\cup Z)=\sum_{v\in X}\bigl(b(v)-e(v,Z)\bigr)-e(X).
```

Here $e(v,Z)$ counts all edges from $v$ to $Z$. The same identity holds for $f$. We have $f(W)=3$ and $f(X)\ge1$ for every nonempty $X\subseteq W$. In particular every positive in $W$ has no edge to $Z$. When changing signs only in $W$, it suffices to check nonnegativity of the modified $f$. Indeed adjoining $Z$ to a set cannot increase the modified slack, by the identity and nonnegativity on subsets of $Z$.

For $v\in W$ let $r(v)$ be the minimum of $f(X)$ over sets containing $v$. It is the maximum number of slots we can leave unused at $v$, by reducing its capacity and applying the matching criterion. A positive has $r(v)=1$. A negative with $r(v)=3$ gives a solution. We work with the remaining vertices, of values one and two.

For a vertex $q$ of value two call the smallest and largest sets containing it with $f=2$ its **core** $A_q$ and **closure** $L_q$. These sets exist by the identity. Two such vertices have the same closure precisely when some set of value two contains both. If their closures differ, every set containing both has value at least three.

## An exchange that preserves the saturated set

**Lemma.** For $q$ of value two and every positive $p\in A_q$, one has
```math
f(X)\ge4\quad(q\in X,\ p\notin X).
```
Exchanging the signs of $p,q$ preserves feasibility and the saturated set. In the new choice $p$ has value two, core $A_q$ and closure $L_q$.

Indeed every such $X$ has $f(X)\ge3$ by the smallest-set definition. The exchange subtracts three from $f$ on these sets, adds three on the opposite type, and does nothing elsewhere. Thus the new choice is feasible. Equality at three would enlarge the saturated set beyond $Z$, contrary to maximality. A new set of value two containing $p$ must also contain $q$, and all the original sets of value two through $q$ contained $p$. This proves the lemma.

## Separation of different closures

**Theorem.** If $q,r$ have value two and different closures, and their cores intersect, the graph admits a nowhere-zero 3-flow. In particular in a graph without such a flow the cores of vertices from different closures must be disjoint.

Write $A=A_q$, $B=A_r$ and suppose $S=A\cap B$ is nonempty. The identity forces

```math
f(S)=1,\qquad f(A\cup B)=3,\qquad
e(A\setminus S,B\setminus S)=0 .
```

There are at least two edges from $S$ to $A\setminus S$ since $f(A\setminus S)\ge3$ and $f(A)=2$. Choose the end $p\in S$ of one. This vertex is positive. Otherwise $p$ is a negative in $B$ distinct from $r$. From $f(B\setminus\{p\})\ge3$ it must have at least $5-e(p,Z)$ incident edges within $B$, which leaves no edge to $A\setminus S$.

Now make $q,r$ positive and $p$ negative. These changes balance the two class sizes. We verify that the modified slack is nonnegative. A set containing both $q,r$ and also $p$ has original value at least three. A set containing precisely one of $q,r$ and avoiding $p$ has value at least four by the lemma. All other cases are immediate except a set $X$ containing $q,r$ and avoiding $p$. We show that $f(X)\ge6$.

Intersecting $X$ with $A\cup B$ cannot increase its value, since $f(X\cup A\cup B)\ge3$. Put $T=X\cap S$, $I=X\cap A$ and $J=X\cap B$. There are no edges between $I\setminus T$ and $J\setminus T$. By the lemma and the identity applied to $I,S$ and to $J,S$,

```math
f(I),f(J)\ \ge\ \max(4,f(T)+1).
```

Consequently

```math
f(X)\ge f(I\cup J)=f(I)+f(J)-f(T)
\ge\max(8-f(T), f(T)+2).
```

This bound is at least six except possibly when $f(T)=3$. For a failure at three we would need $f(I)=f(J)=4$. Then the identity for $I,S$ forces $f(I\cup S)=2$ and no edges between $I\setminus S$ and $S\setminus I$. But $I\cup S\subseteq A$ contains $q$, so it is all of $A$. This excludes the chosen edge from $p$ to $A\setminus S$, a contradiction.

Thus the new assignment has no deficit. Its total slack is zero, so each vertex receives precisely the specified indegree. To obtain an integer 3-flow, let $D$ be the incidence matrix of this orientation. The equation $Dz=D\mathbf1/3$ is feasible in the unit cube and has an integral solution by network flow integrality. Then $\mathbf1-3z$ is an integer circulation with all values nonzero and of absolute value at most two.

## Remaining obstacle

The proof does not exclude maximal saturated sets whose residual cores are disjoint across different closures. It also does not force a vertex of value two to exist. For instance if every residual value is one, the maximal nonempty sets of value one partition $W$ into three components. Indeed intersecting such sets can be merged at value one. An edge between disjoint maximal sets would also allow a merge. Their values therefore sum to $f(W)=3$. In a 4-edge-connected graph each component has at least four edges to $Z$.
