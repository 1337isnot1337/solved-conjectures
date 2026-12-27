# An ordering lemma and traceable graphs with a bridge

For a finite simple graph $`G`$, write $`c(G)`$ for the largest number of vertices inducing a graph that has a transitive orientation. An orientation is transitive if every two consecutive arcs have a forward shortcut. For an orientation $`D`$ write $`g(D)`$ for the largest size of a set in general position, meaning that it meets each shortest directed path in at most two vertices.

**Theorem.** If $`G`$ has a Hamilton path and a bridge, then its spectrum over all orientations is $`[2,c(G)]`$. In particular this applies to every traceable graph with a leaf. For any nonempty finite simple graph $`G`$, the score $`c(G)-1`$ occurs if and only if a vertex has two distinct neighbours. This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878).

The [solution of #903](https://github.com/1337isnot1337/solved-conjectures/tree/c21cf7ce7cc06a0e9d10d7583acd69936327ef9c/results/oriented-general-position-spectrum-nonconstancy) already characterizes the graphs having two different scores by the same degree condition. It includes an earlier Lean formalization and credits the submission by ichxorya. Our additional conclusion locates two **consecutive** scores at the top of every nonsingleton spectrum.

We use the endpoint results of [Chandran et al., Theorem 4.4 and Lemma 4.9](https://arxiv.org/html/2604.15909v1#S4). Orient a spanning path forward and all chords backward. No arc advances more than one place, so this path is geodesic and $`g=2`$. Every general position set induces a transitive orientation, since a directed two-edge path with no forward shortcut is geodesic. Conversely orient a largest induced comparability subgraph transitively and its boundary outward. Its vertices are in general position, attaining $`c(G)`$. We abbreviate $`c(G[S])`$ to $`c(S)`$, with $`c(\varnothing)=0`$. This number adds over components and changes by zero or one upon adding a vertex.

## An order excluding all maximum transitive sets

Suppose a graph $`H`$ contains an induced path $`v,z,y`$ on three vertices. There is a linear order of $`V(H)`$ in which no $`c(H)`$-element subset is transitive when each edge points to the later vertex.

Order the vertices in the following blocks, placing neighbours of $`z`$ first within each block.

1. $`v`$.
2. Common neighbours of $`v,y`$.
3. Neighbours of $`v`$ that are not adjacent to $`y`$.
4. $`y`$.
5. Neighbours of $`y`$ that are not adjacent to $`v`$.
6. All remaining vertices.

Suppose $`S`$ is a transitive subset in this order with $`|S|=c(H)`$. To contradict maximality we may reorient $`S`$ when adding another vertex. An omitted vertex can be added as a sink if all its neighbours precede all its non-neighbours within each selected component. Indeed there is then no arc from a non-neighbour to a neighbour.

First $`v\in S`$, since otherwise it could be added as a sink. Hence selected neighbours of $`v`$ have no edges to selected vertices outside $`N[v]`$ by transitivity. If $`y`$ were absent, make $`v`$ last within its selected component. This preserves transitivity because $`v`$ is universal there. The neighbours of $`y`$ in that component are now first, and the same holds elsewhere. Thus $`y`$ could be added as a sink.

So $`y\in S`$, and no common neighbour is selected, since $`v`$ and $`y`$ are nonadjacent. The selected neighbours of $`y`$ have no edges to the selected vertices of the final block, again by transitivity. The selected graph therefore splits into three mutually nonadjacent parts, namely $`v`$ with its selected neighbours, $`y`$ with its selected neighbours, and the selected vertices of the last block. Each has the neighbours of $`z`$ first, so we can add $`z`$ as a sink. This contradiction proves the lemma.

## Using a missing score

Let $`t`$ be a missing score. Partition the graph into a path on $`A`$ (possibly empty, with extra edges allowed) and a remainder $`B`$. Orient that path as a geodesic, direct all edges across the cut from $`A`$ into $`B`$, and allow any orientation within $`B`$. Suppose some such orientation has score at least $`t+1`$.

For **any** prescribed order of $`B`$ we can attain a score of at least $`t+1`$ with a maximum set whose vertices in $`B`$ induce a transitive orientation pointing forward in this order. To see this, give an edge in $`B`$ with earlier endpoint of rank $`i`$ weight $`(|B|+1)^{|B|-i}`$, with ranks starting at one. Among orientations of the given form scoring at least $`t+1`$, maximize the total weight of forward edges within $`B`$.

By the [selected-vertex observation](README.md#remaining-obstacle), making a selected vertex a sink decreases the score by at most one. No shortest path between other selected vertices used it, and after the change it cannot be internal to a path. Since $`t`$ is missing this move keeps the score at least $`t+1`$. Applied to a selected vertex in $`B`$, it preserves all prescribed arcs. If that vertex sends an arc to an earlier vertex of $`B`$, the gain from reversing it outweighs the loss on all arcs to later vertices. This proves the assertion.

Thus if $`B`$ has $`r`$ components containing an induced three-vertex path, apply the ordering lemma separately in each, concatenating the orders. A maximum set uses at most $`c(B)-r`$ vertices from $`B`$ in the resulting orientation. It also uses at most $`\min(2,|A|)`$ vertices of $`A`$, since the path is geodesic and no path leaves $`A`$ and returns. Therefore
$`t+1\le\min(2,|A|)+c(B)-r`$.

## One below the maximum

Taking $`A=\varnothing`$ handles any graph containing an induced three-vertex path. Indeed a missing $`t=c(G)-1`$ with $`r\ge1`$ would give $`c(G)\le c(G)-1`$, since the maximum $`c(G)`$ occurs.

If there is no induced three-vertex path, each component is a clique. Indeed a shortest path joining two nonadjacent vertices in a component would start with such a path. Thus $`c(G)=|V(G)|`$. If a vertex has two neighbours, its component contains a triangle. Orient that triangle cyclically, direct all its boundary edges outward and orient the remaining cliques transitively. Every shortest path of length two or more stays in the triangle, since the first triangle vertex points directly to any outside destination it can reach. Omitting one triangle vertex gives a general position set, and selecting all three fails. This attains $`c(G)-1`$. If every vertex has degree at most one, no directed two-edge path exists and every orientation has score $`|V(G)|`$.

## Proof for a bridge

Write a Hamilton path in the order $`U,u,v,V`$ where $`uv`$ is a bridge, and $`U,V`$ are the two possibly empty end segments. The bridge is the only edge from $`U\cup\{u\}`$ to $`\{v\}\cup V`$. The graph of order two is immediate. Otherwise it is connected and noncomplete, so it contains an induced three-vertex path. We have the minimum, the maximum and the score just below the maximum. Suppose
$`3\le t\le c(G)-2`$ were missing. Since deleting $`u,v`$ costs at most two, $`t\le c(U)+c(V)`$.

**One end segment.** First suppose $`t-1\le c(U)`$, interchanging the sides if needed. Take an initial segment $`B\subseteq U`$ with $`c(B)=t-1`$, possible by adding vertices successively. Use the preceding construction with the remaining path $`A`$ directed toward the $`V`$ end, so that $`u\to v`$. Attain $`c(B)`$ inside $`B`$. There is no directed path either way between $`v`$ and $`B`$ by the bridge and cut orientations. Thus $`v`$ can be added to a maximum set in $`B`$, giving score at least $`t`$, hence at least $`t+1`$. If $`B`$ is noncomplete it contains an induced three-vertex path by connectedness. The inequality above gives $`t+1\le 2+(t-1)-1=t`$, a contradiction.

If $`B`$ is a clique, move its last vertex $`p`$ into $`A`$ and orient the enlarged path and cut by the same rules. Orient the remaining clique transitively. Select $`p,v`$ and the entire remaining clique. The vertex $`p`$ points directly to every remaining clique vertex, while $`v`$ still has no path to or from that clique. These $`t`$ vertices are in general position, and the geodesic bounds the score by $`2+(|B|-1)=t`$.

**Two end segments.** Otherwise $`t-1>\max(c(U),c(V))`$. Take an initial segment $`C\subseteq U`$ and a terminal segment $`D\subseteq V`$ with $`c(C)+c(D)=t`$, again by unit increments. Both summands are at least two. Put $`B=C\cup D`$, so $`A`$ is the middle segment. Attaining the maximum $`c(B)=t`$ in $`B`$ gives score at least $`t`$ and hence at least $`t+1`$. If both segments are noncomplete then both components contain induced three-vertex paths, giving $`t+1\le 2+t-2=t`$, a contradiction.

Thus, interchanging sides if necessary, $`C`$ is complete. Move the two vertices of $`C`$ nearest the middle into $`A`$. Orient the enlarged geodesic toward $`C`$, so the bridge points $`v\to u`$, and direct the cut outward as before. Orient the remaining clique transitively and attain $`c(D)`$ on $`D`$. Select the two moved vertices, the remaining clique and a maximum set of $`D`$. Both moved vertices point directly to the remaining clique. Neither can reach $`D`$ because the bridge points the other way, and no path from $`D`$ enters the geodesic. Thus these $`t`$ vertices are in general position. At most two path vertices and at most $`|C|-2+c(D)`$ other vertices may be selected, proving equality. This final contradiction proves the theorem.

## Lean verification

[GPWeightedOrder.lean](GPWeightedOrder.lean) proves the ordering and sink arguments, [GPTop.lean](GPTop.lean) proves the exact criterion for one below the maximum and [GPBridges.lean](GPBridges.lean) proves the interval and its endpoints. A bridge is encoded by a cut with a unique crossing edge. The [verification script](INTERVAL.md#lean-verification) checks the statements for a bridge, a leaf and the degree criterion.

## Finite checks

From this directory run `python3 -I -B check_bridge.py`. The [checker](check_bridge.py) uses the directed-distance and general position routines in [check_universal.py](check_universal.py).

With a fixed induced path on three labels, it checks the transitive extensions of 183,215 subsets over all 4,233 labelled graphs of orders three through six with that path. For the bridge theorem, it fixes the Hamilton order and varies all possible bridge positions and optional chords through order seven. It also includes the middle bridge at order eight. Over these 2,448 graph and bridge choices it constructs orientations realizing all 9,225 intermediate targets, including the case where neither end segment is complete. The two searches are finite checks of the written proof.
