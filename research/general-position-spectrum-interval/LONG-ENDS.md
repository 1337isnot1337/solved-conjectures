# Separated ends of a Hamilton path

Write $`c(H)`$ for the largest order of an induced subgraph of $`H`$ admitting a transitive orientation. Write $`c(S)=c(G[S])`$ for a vertex set $`S`$. An orientation has score $`t`$ if $`t`$ is the maximum size of a set meeting every shortest directed path in at most two vertices. A transitive orientation has a forward shortcut for each pair of consecutive arcs.

**Theorem.** Let $`U,V`$ be disjoint noncomplete end segments of a Hamilton path of a finite simple graph $`G`$, with no edge between the two segments. Then all scores from $`2`$ through $`c(U)+c(V)`$ occur.

Write $`c(G)`$ for the capacity of the full vertex set. The two triples used in the proof need not occur at the first or last three positions. This strengthens the [lower range for anticomplete ends](ANTICOMPLETE.md) and is used in the [separating-pair theorem](TWO-CUT.md). These results concern [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25), tracked in [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878).

Consider a missing score $`t`$ in this interval. Since the ends are anticomplete, $`c(U)+c(V)=c(U\cup V)\le c(G)`$. Hence $`5\le t<c(G)`$ by the [first four scores](COMPARABILITY.md) and the [maximum score](BRIDGE.md).

## The lower interval

Call $`H`$ terminal if the remaining vertices span a path through all of them or there are none. We use the following existing results.

* The [comparability theorem](COMPARABILITY.md) gives all scores from $`2`$ through the order of a transitively orientable prefix or suffix. A clique with any two extra vertices admits a transitive orientation making either designated extra vertex a sink, by [GPPairClique.lean](GPPairClique.lean).
* The [terminal lemmas](DEGREE-TWO.md#orientation-lemmas-for-terminal-sets) apply without a degree hypothesis. If deleting $`v`$ from a proper terminal set $`H`$ leaves disjoint cliques, each wholly adjacent or wholly nonadjacent to $`v`$, and $`H`$ contains an induced three-vertex path, the score $`|H|+1`$ occurs. If instead $`v`$ meets a clique partially and has a neighbour in another clique, the score $`|H|`$ occurs.
* For a transitively orientable terminal set $`H`$, the score $`|H|`$ occurs if some order directs induced three-vertex paths with empty common intersection. It also occurs if $`H`$ is connected of order at least five, has no universal vertex and remains noncomplete after deleting any one vertex.

Read each segment from its outer end. Let $`C,R`$ be their respective longest initial cliques and $`a,b`$ their orders. Each has at least two vertices, and the next vertex has both a neighbour and a non-neighbour in the clique. In particular $`c(U)\ge a+1`$ and $`c(V)\ge b+1`$. For $`a+b+2\le t\le c(U)+c(V)`$, write $`t=i+j`$ with $`a+1\le i\le c(U)`$ and $`b+1\le j\le c(V)`$. Adding a vertex changes capacity by zero or one. Take prefixes of capacities $`i,j`$. Each contains an induced three-vertex path. These paths are in distinct components of the terminal union, so the [separated-path theorem](SEPARATED.md) gives score $`t`$.

The first fact above gives all scores through $`\max(a,b)+2`$, since the next two path vertices can be appended to either clique. Fix a remaining target

```math
\max(a,b)+3\le t\le a+b+1.
```

Let $`x,y`$ follow $`C`$ in path order. Then $`x\in U`$ and $`y\notin V`$, since $`x`$ and $`y`$ are adjacent. Let $`D`$ be the prefix of $`R`$ of order $`t-a-2`$, between $`1`$ and $`b-1`$. Write $`N=C\cap N(x)`$ and take $`z\in C\setminus N`$.

The following adapts the [last cases of the degree-two proof](DEGREE-TWO.md#the-remaining-two-ends). The extra possibility here is that $`y`$ has a neighbour in $`D`$.

1. If $`N=\{u\}`$, take $`H=C\cup\{x\}\cup D`$, a proper terminal set of size $`t-1`$. The triple $`x,u,z`$ is induced. Deleting $`u`$ leaves the cliques $`C-\{u\},\{x\},D`$, each wholly adjacent or wholly nonadjacent to $`u`$. Thus $`t`$ occurs.
2. Suppose $`|N|\ge2`$ and $`y`$ sees some $`h\in C-\{z\}`$. Choose $`u\in N-\{h\}`$. Start the path with $`x,u,z`$, finish $`C`$ ending at $`h`$, and continue with $`y`$ and the rest of the original path. The sets $`U,V`$ are unchanged. The new first clique has order two, with the next vertex having a unique neighbour in it. For $`t\ge b+4`$ use the capacity split on the new path. Otherwise apply case 1 with $`a=2`$.
3. We may now assume $`|N|\ge2`$ and $`y`$ sees at most $`z`$ in $`C`$. Put $`H=C\cup\{x,y\}\cup D`$, a terminal set of order $`t`$. Orient $`C\cup\{x,y\}`$ transitively with $`y`$ a sink, and linearly order $`D`$ with neighbours of $`y`$ first, directing all edges between $`D`$ and $`y`$ towards $`y`$. This is transitive since there are no other edges between the two parts. If $`y`$ sees $`D`$, then $`H`$ is connected. No vertex is universal, since $`y`$ misses $`N`$ and the two parts apart from $`y`$ are anticomplete. Deleting a vertex of $`D`$ leaves the nonedge $`xz`$. Deleting any other vertex leaves a nonedge between $`D`$ and $`C\cup\{x\}`$. Thus the [connected terminal criterion](GPConnectedTerminal.lean) gives $`t`$.
4. If $`y`$ misses $`D`$ and all of $`C`$, deleting $`x`$ leaves the disjoint cliques $`C,\{y\},D`$. Now $`x`$ meets $`C`$ partially and sees $`y`$, giving $`t`$. Finally suppose $`y`$ misses $`D`$ and sees precisely $`z`$ in $`C`$. For distinct $`u,v\in N`$, put $`y,x,v,z,u`$ first in an order of $`H`$. The induced paths $`y,x,v`$ and $`y,z,u`$ and $`x,v,z`$ point forward and have empty common intersection. This gives $`t`$ by the terminal ordering criterion.

## Distant endpoints

**Corollary.** A Hamilton path whose endpoints have distance at least seven in the original graph gives the full orientation spectrum $`[2,c(G)]\cap\mathbb Z`$. The distance here is the length of a shortest undirected path between the two specified endpoints.

From each end take the shortest noncomplete initial segment. Such segments exist since the endpoints are nonadjacent. Each consists of a clique and one more vertex, hence lies within two steps of the respective endpoint. Each contains an induced three-vertex path. No vertex lies in both closed neighbourhoods of these segments, since that would give a walk of length at most six between the endpoints. Thus they are disjoint and anticomplete. Write $`U,V`$ for these segments.

The preceding result covers the scores through $`c(U)+c(V)`$. For higher scores start at $`H=U\cup V`$, then enlarge $`H`$ one vertex at a time from one end of the intervening path. Each set is terminal, and the two induced paths still have disjoint closed neighbourhoods in $`G[H]`$. Hence $`c(H)`$ occurs by the [separated-path theorem](SEPARATED.md). Since the capacities start at $`c(U)+c(V)`$, end at $`c(G)`$ and increase by at most one per step, the full interval follows.

[GPLongEnds.lean](GPLongEnds.lean) proves `distant_endpoints_spectrum` and `distant_endpoints_interval` with the metric hypothesis expressed as absence of any walk of length at most six between the two endpoints.

## Lean verification

[GPEndSegments.lean](GPEndSegments.lean) proves `end_segments`, which rules out a missing score in the stated lower range. It uses [the case of contact with the opposite clique](GPLongContact.lean) and [the other terminal cases](GPLongCases.lean), generalizing two earlier [degree-two lemmas](GPDegreeFar.lean). Clear1nsight used OpenAI Codex for the proof and formalization. The [script](verify_interval.sh) checks the results and replays their modules.
