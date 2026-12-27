# Two separated induced paths and a bounded-degree consequence

This partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878) uses the [ordered-subset argument](BRIDGE.md). Write $`c(H)`$ for the largest order of an induced comparability subgraph of a finite simple graph $`H`$. This is its maximum general position number over orientations.

**Theorem.** Let $`H`$ be any induced subgraph of $`G`$ whose complement in the vertex set is empty or admits a spanning path. If $`H`$ contains two induced three-vertex paths at graph distance at least three from each other, then $`G`$ has an orientation of score $`c(H)`$. Distances here are in $`H`$, allowing infinite distance.

**Corollary.** For every traceable graph $`G`$ of maximum degree $`\Delta\ge 2`$, the spectrum contains every integer in

```math
[3\Delta^3-4\Delta^2+4,\ c(G)].
```

Thus for each fixed degree bound, the number of missing scores is bounded independently of the order of the graph. The lower endpoint is a sufficient bound and is not claimed to be sharp.

## An order losing two vertices

Let $`P=(v,z,y)`$ be an induced path in $`H`$. The one-path argument requires only an initial block consisting of $`N[P]`$, the union of the closed neighbourhoods of its vertices. Within this block put $`v`$ first, then the common neighbours of $`v,y`$, then the exclusive neighbours of $`v`$, then $`y`$, then its exclusive neighbours, then the remaining vertices of $`N[P]`$. In each group give priority to neighbours of $`z`$. Any order on the rest of the graph is allowed.

For clarity, if edges point to later vertices and a subset $`S`$ is transitive in this order, it can be enlarged by one vertex of $`P`$, with changes to existing arcs restricted to edges inside $`N[P]`$.

* If $`v`$ is missing, add it as a sink. Its neighbours precede its non-neighbours, so every required two-edge shortcut exists.
* Otherwise the selected neighbours of $`v`$ have no edges to selected vertices outside $`N[v]`$. An edge of this kind would give a directed two-edge path from $`v`$ without a shortcut. If $`y`$ is missing, move $`v`$ to last place in its selected component. This preserves transitivity because $`v`$ is universal there. Within that component and elsewhere the neighbours of $`y`$ now come first, so add $`y`$ as a sink.
* If $`v,y`$ are both present, no common neighbour is selected, since it would lie on a directed two-edge path between them. The selected neighbours of $`y`$ have no edges to selected vertices in the remaining block or beyond, by the same shortcut argument. Thus the selected vertices split into three mutually nonadjacent groups, the selected parts of $`N[v]`$ and $`N[y]`$, and the rest. In each group the neighbours of $`z`$ come first. Add $`z`$ as a sink.

Now take two paths $`P,Q`$ as in the theorem. Put the above order for $`P`$ first and the reverse of the corresponding order for $`Q`$ last, with other vertices placed arbitrarily between them. The closed neighbourhoods $`N[P],N[Q]`$ are disjoint. The first extension adds a sink and the second adds a source. Any changes to old edges for one extension take place within its own closed neighbourhood, away from the other extension. A new directed two-edge path involving both added vertices would require a common neighbour, which is impossible. The two extensions therefore give a transitively orientable induced subgraph on $`|S|+2`$ vertices. In this order every transitive subset has size at most $`c(H)-2`$.

## Forcing the score

Put $`t=c(H)`$. Orient the spanning path on the remaining vertices forward and all its chords backward. Direct every edge across the cut into $`H`$. At most two vertices of the initial path can be selected because the path is geodesic. Within $`H`$ start with an orientation of score $`t`$. Such an orientation is obtained by orienting a largest induced comparability subgraph transitively with its boundary outward. This gives at least $`t`$ in the full graph, since paths starting in $`H`$ cannot leave it.

If $`t`$ were absent, some orientation of this cut would have score at least $`t+1`$. Among them maximize the total weight of forward arcs inside $`H`$ in the order just constructed, giving each edge with earlier endpoint $`i`$ weight $`(h+1)^{h-i}`$ for $`h=|V(H)|`$ and indices starting at one. Making a vertex of a current maximum set into a sink drops the score by at most one. Indeed no shortest path between the other selected vertices used that vertex, and every path between them after the move already existed. A move in $`H`$ therefore preserves the cut and the score threshold, since $`t`$ is absent. No selected vertex in $`H`$ can send an arc to an earlier vertex, as the weight gained by making it a sink would outweigh all losses on edges to later vertices. Thus the selected vertices of $`H`$ induce a transitive subset of this order. Its size is at least $`t-1`$, contradicting the upper bound $`t-2`$.

## Proof of the corollary

For a target $`t\le c(G)`$ choose a suffix of a Hamilton path inducing $`H`$ with $`c(H)=t`$. This is possible since adding a vertex changes the maximum order of an induced comparability subgraph by zero or one.

If $`H`$ is complete it has order at most $`\Delta+1`$. Otherwise, since it is connected, take an induced three-vertex path $`P`$ in $`H`$. Let $`B`$ consist of vertices at distance at most one from $`P`$ in $`H`$ and let $`X`$ be the vertices at distance exactly two. There are at most $`3\Delta-4`$ edges leaving the triple. Each neighbour outside it can supply at most $`\Delta-1`$ further vertices. Therefore

```math
|B|\le 3\Delta-1,\qquad |X|\le(3\Delta-4)(\Delta-1).
```

Suppose no second induced path of three vertices lies at distance at least three from $`P`$. Then every component of $`H-(B\cup X)`$ is a clique. Otherwise the start of a shortest path between nonadjacent vertices in that component supplies a second triple. Each of these cliques has at most $`\Delta`$ vertices since it has a neighbour in $`X`$.

Delete only $`X`$ from the Hamilton path of $`H`$. At most $`|X|+1`$ intervals remain. No interval can meet both $`B`$ and the distant cliques, and at least one meets $`B`$. Thus at most $`|X|`$ intervals cover the distant cliques. It follows that

```math
t\le |V(H)|\le |B|+(\Delta+1)|X|
\le 3\Delta-1+(\Delta+1)(3\Delta-4)(\Delta-1)
=3\Delta^3-4\Delta^2+3.
```

For every larger target the theorem applies. This leaves open the possibility of isolated missing scores outside the indicated range.

## Lean and finite checks

[GPWeightedOrder.lean](GPWeightedOrder.lean) proves `Rank.separated_order` and `Rank.separated_score`. [GPBounded.lean](GPBounded.lean) proves `Rank.bounded_degree`. It uses distances in the ambient graph for the neighbourhood bounds, which suffice for separation inside the induced subgraph. Run the [combined verification](INTERVAL.md#lean-verification).


Run [the simultaneous-extension checker](check_separated.py) with Python 3.10 or later.

```sh
python3 -I -B research/general-position-spectrum-interval/check_separated.py
```

With the two induced paths on six fixed labels it enumerates all 466 admissible graphs through order eight. It checks the two-vertex enlargement for all 77,089 ordered transitive subsets. This is a finite regression of the written argument.
