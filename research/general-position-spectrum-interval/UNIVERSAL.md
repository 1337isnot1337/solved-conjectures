# A universal vertex over traceable components

Write $`c(F)`$ for the maximum order of an induced subgraph of $`F`$ with a transitive orientation and $`g(D)`$ for the general position number of an orientation $`D`$. Let $`G`$ be a finite simple graph with a universal vertex $`z`$. Suppose each of the $`d`$ connected components $`C_i`$ of $`H=G-z`$ has a Hamilton path. This includes singleton components.

**Theorem.** If $`G`$ has at least two vertices, the spectrum is exactly
```math
\left[\max(2,d),\,1+\sum_{i=1}^d c(C_i)\right].
```
The isolated one-vertex graph has spectrum $`\{1\}`$. Below $`d\ge1`$.

The maximum is at most $`1+c(H)=1+\sum_i c(C_i)`$ because a general position set induces a transitive orientation. Two consecutive arcs between selected vertices without a forward shortcut would give a forbidden geodesic. The lower bound is immediate from taking any two vertices, or one vertex in each component. A simple path uses at most two components because it can pass through $`z`$ only once.

This written proof for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878) builds on the one-way join, transitive subgraph and Hamilton path arguments of [Chandran et al., Lemma 2.15, Theorem 4.4 and Lemma 4.9](https://arxiv.org/html/2604.15909v1).

## A transfer through the universal vertex

For any graph $`H`$ write $`G=K_1\vee H`$ with added vertex $`z`$. Take $`A\subseteq V(H)`$, put $`B=V(H)\setminus A`$ and fix an orientation $`D_A`$ of $`H[A]`$. Orient all available edges from $`A`$ to $`B`$ and all edges from $`A`$ into $`z`$ and from $`z`$ to $`B`$. The maximum general position number over choices of the remaining arcs in $`B`$ equals the maximum size of a set $`S`$ subject to the following two conditions.

1. $`S\cap A`$ is in general position in $`D_A`$.
2. The induced graph $`G[S]`$ admits a transitive orientation respecting all already directed edges.

Necessity follows from transitivity and the fact that no path leaves $`A`$ and returns. For sufficiency use the prescribed transitive orientation on $`S\cap B`$ and direct all edges within $`B`$ from $`S\cap B`$ to its complement in $`B`$. Orient any remaining edges arbitrarily. The selected vertices in $`B`$ are then in general position, and $`A`$ is unchanged. For a path whose selected endpoints are in different parts of $`(A,\{z\},B)`$, a finite distance has length at most two, by the arcs through $`z`$. A selected internal vertex on such a geodesic would contradict condition 2.

Denote this maximum by $`F(A,D_A)`$. Move a vertex $`v`$ from $`A`$ to $`B`$ and restrict $`D_A`$ to $`A\setminus\{v\}`$. Suppose the general position subsets of $`A\setminus\{v\}`$ are the same before and after this restriction, measured in the respective orientations. The two maxima differ by at most one. Indeed, dropping $`v`$ from any feasible set in either problem produces one feasible in the other, as the constraints in condition 2 within the remaining chosen set are unchanged. The fixed orientations on $`A\setminus\{v\}`$ and all its arcs to $`z`$ and $`B`$ agree, and there are no prescribed edges within $`B`$.

Consequently, if an orientation $`D`$ of $`H`$ can be reduced to the empty graph by such deletions, every value from $`1+g(D)`$ through $`1+c(H)`$ occurs for $`G`$. For the initial $`A=V(H)`$ the vertex $`z`$ is a sink adjacent to all, so it can be added to any maximum set in $`D`$. For $`A=\varnothing`$ an arbitrary maximum induced comparability set of $`H`$ together with the universal source $`z`$ is feasible. Every intermediate maximum itself occurs.

This transfer applies in particular to any acyclic orientation by deleting sources, since none can be internal to a directed path. It also applies to a disjoint union of graphs oriented along spanning geodesics. Direct each spanning path forward and all chords backward, so no arc advances more than one position. Delete path endpoints successively. The remaining path is still a spanning geodesic of its component, and general position still means choosing at most two vertices of each component. Thus in our setting every integer from $`1+L`$ up to the maximum occurs, where
```math
L=\sum_i\min(2,|V(C_i)|).
```

## From the minimum through L

For $`d=1`$ and $`|V(H)|\ge2`$, a Hamilton path of $`H`$ extends by $`z`$ and the geodesic orientation of that path gives the value two, which equals $`L`$. If $`|V(H)|=1`$ the whole graph is an edge and the only value is two. Assume henceforth $`d\ge2`$. Write $`h`$ for the number of components with at least two vertices, so $`L=d+h`$.

Choose any $`j`$ of the $`h`$ nontrivial components, with $`1\le j\le h`$. In each chosen component $`C_i`$ take a spanning path and prepend $`z`$. Orient this extended path forward and all other edges of $`G[V(C_i)\cup\{z\}]`$ backward. In every other component take a spanning geodesic orientation and direct all its edges to $`z`$. Every vertex outside $`z`$ now reaches $`z`$. Each vertex of an unchosen component sends a direct arc, and in a chosen component the first path vertex can reach the second, which sends an arc to $`z`$.

A general position set meeting at least two components uses at most one vertex of any chosen component. The extended path from $`z`$ through that component is geodesic, because a detour through another component would need two visits to $`z`$. A shortest path from a selected vertex of another component to $`z`$ can be prepended. The concatenation is still geodesic since any route between components must use $`z`$. Each unchosen component contributes at most two vertices by its own geodesic, or one if a singleton. If $`z`$ is selected, no chosen component can be represented along with another component, since $`z`$ is then internal on a shortest path between selected vertices. In that case the bound is $`1+L-2j\le L-j`$. Thus the maximum is at most $`L-j`$ for sets meeting at least two components, with or without $`z`$.

Sets confined to one component have size at most two without $`z`$. Together with $`z`$ a chosen component still gives at most two, and an unchosen nontrivial component gives at most three. In this last case $`h-j\ge1`$ and $`L-j=d+h-j\ge3`$. Thus the same bound holds in all cases.

For equality take one vertex of each chosen component, and a pair of vertices in each unchosen nontrivial component together with all singleton vertices. Only unchosen components supply two selected vertices, and no path can leave such a component and return. Between components the only possible extra selected vertex on a geodesic would be in an unchosen component containing the starting vertex, but from any vertex of such a component the distance to $`z`$ is one. This proves equality.

Finally obtain $`L`$ by taking a spanning geodesic orientation of each component and splitting the components into two nonempty groups. Direct the edges incident to $`z`$ into $`z`$ on the first group and out of $`z`$ on the second. Taking up to two vertices per component, with only one in a singleton, attains $`L`$ since any geodesic between components has only $`z`$ internally. No set can exceed $`L`$ without choosing $`z`$, and choosing $`z`$ forces omission of at least one whole group. This also works when all components are singletons.

## Finite checks

Run `python3 -I -B check_universal.py` from this directory. For the 1,099 labelled graphs $`H`$ of orders one through five, the [checker](check_universal.py) found 980 satisfying the component hypothesis. It tested 1,340 constructions for the low scores and 84,818 orientations for the transfer.
