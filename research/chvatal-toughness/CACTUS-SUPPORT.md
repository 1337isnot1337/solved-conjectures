# Chvátal's toughness conjecture: cactus support with no clique-size bound

Exact conditional theorem (all orders, not a resolution). In the [independent-cut model](INDEPENDENT-CUT-HYPERTREES.md), suppose the components are uniformly attached cliques, each separator vertex sees at most two components, and the simple support $F$ of its two-component labels is a cactus (each edge is in at most one simple cycle). Then $G$ is Hamiltonian if and only if it is 1-tough. The hypothesis puts no lower bound on the clique sizes. The graph $F$ is connected because $G$ is connected; for the reverse direction connectedness follows from 1-toughness. Assume $d\ge2$ as in the independent-cut model.

Necessity is the usual Hamilton cycle cut inequality. Assume 1-toughness. For each bridge of $F$, there are at least two labels for that edge: deleting its labels separates the components indexed by the two bridge sides. Choose two distinct labels for each bridge and one for each nonbridge edge to define a connected Euler multigraph $B$ on the components. Each simple cycle contributes degree two at its vertices, and each doubled bridge contributes degree two at its ends. Write $b_i$ for half the degree at $i$.

**Key identity.** For every nonempty connected set $U$ of vertices of $F$,
```math
\sum_{i\in U} b_i=e_B(U)+c(F-U).
```
For each component $K$ of $F-U$, its edges to $U$ form a bond in the connected subgraph on $K\cup U$. If there is a single crossing edge, then it is a bridge also in $F$: any path avoiding it must reach $U$ before visiting any other component of $F-U$. If there are two distinct crossing edges, paths inside the connected sets $U$ and $K$ combine the two into a simple cycle (one of the within-shore paths may have length zero). A third edge would put the first edge on two distinct cycles by the same construction, contradicting the cactus hypothesis. Exactly two selected edges of $B$ thus cross from $K$ to $U$, whether by doubling a bridge or by taking the two cycle edges once. Summing degrees over $U$ gives the identity, including $U=V(F)$.

First $b_i\le m_i$: on deleting the clique indexed by $i$, at least $c(F-i)$ components survive, and this number equals $b_i$ by the identity. If there are at least two, toughness pays for them. If there is only one, $m_i\ge1$ suffices.

Let $X$ be a nonempty set of unused labels; every such label will become a loop. Partition their neighborhood indices into the connected components $U$ of the induced support. Each label touches a single $U$ because it is a singleton or an edge of $F$. For each $U$ with a nonempty subset $X_U$ of these labels, delete all the original clique vertices indexed by $U$. At least $e_B(U)+|X_U|$ distinct separator vertices are now isolated, and the surviving outside cliques lie in at least $c(F-U)$ components, none containing the isolated vertices. There are at least two surviving components: for a proper $U$ this follows from $|X_U|>0$ and $c(F-U)\ge1$, and for $U=V(F)$ the connected Euler multigraph $B$ has at least two edges. Therefore 1-toughness and the identity give
```math
\sum_{i\in U}(m_i-b_i)\ge |X_U|.
```
The same inequality is immediate for empty $X_U$, because the capacities are nonnegative. Summing, then applying Hall with capacity copies, assigns each unused label a loop at an incident clique. Now the exact Euler quotient criterion yields a Hamilton cycle.

This extension spends real toughness cuts at entire clique neighborhoods instead of applying the earlier global bound on minimum clique order. It still needs the two-component support restriction, cactus structure and uniform attachments; it does not solve Chvátal's conjecture. The proof uses the classical Hall theorem and the preceding Euler lifting criterion. No priority claim or independent review. For a noncactus support a connected complement component may meet $U$ in three or more edges, destroying the key identity for the same backbone construction.

[Exact replay](check_cactus_support.py) compares literal vertex-deletion toughness against Hamiltonian subset search on small cactus-support examples.
