# What fails when a perfect matching is fixed

The [multipartite projection](RANDOM-TRANSVERSALS.md) chooses its labels after finding a cycle. It is tempting instead to fix one perfect matching of a dense incidence graph and use only alternating paths or cycles. Even in a minimal balanced Hall core with arbitrarily high degree on its label shore, one prescribed matching can fail on **every** alternating cycle. Passing to alternating paths and then invoking the [dense-path lemma](TRACEABLE.md) need not recover the loss.

## The balanced reduction

In a bipartite graph of minimum degree $d\ge2$, let $B$ be a shore at least as large as the other shore. Choose a nonempty set $X\subseteq B$ of minimum cardinality with $|N(X)|\le |X|$. Such a set exists, and it has size at least two. Set $Y=N(X)$. Deleting any one element of $X$ gives a nonempty set with at least $|X|$ neighbors, by minimality. Hence $|Y|=|X|$ and every proper nonempty subset of $X$ has strictly more neighbors than elements. Each $x\in X$ retains its full degree. Hall's theorem gives a perfect matching of $X$ to $Y$.

Index matched pairs by $i$, write the matched vertices as $x_i,y_i$, and put an arc from $i$ to $j$ whenever $i\ne j$ and $x_i y_j$ is an edge. This digraph is strongly connected: a nonempty proper set with no outgoing arc would have all its neighbors among its own matched partners, violating strict Hall. Its minimum out-degree is at least $d-1$.

A directed cycle on an index set $S$ lifts to an alternating cycle on $2|S|$ vertices. Writing $e_D(S)$ for the number of induced arcs, the lifted support has $|S|+e_D(S)$ edges and its cycle has $e_D(S)-|S|$ chords. The target would follow from $e_D(S)\ge3|S|$.

## A strongly connected obstruction

Fix any integer $b\ge2$. Orient the complete rooted $b$-ary tree of height $3b$ away from its root, taking the root to have depth zero. From each leaf add an arc to its ancestor at each depth from zero through $b-1$. The resulting digraph $D$ is strongly connected: every vertex can descend to a leaf and return to the root, and the root reaches every vertex. Every vertex has out-degree exactly $b$.

Every directed path on $p$ vertices in $D$ induces at most $2p-1$ arcs. Tree arcs inside any set of $p$ vertices number at most $p-1$. The other arcs start at leaves. With at most one leaf on the path, at most $p-1$ of these arcs have both ends on it. If there are $h\ge2$ leaves on the path, successive leaves are at least $2b+2$ arcs apart: after the return arc, the path must descend from depth at most $b-1$ to depth $3b$ before it sees another leaf. Thus $p\ge 1+(h-1)(2b+2)>bh$. The $h$ leaves send at most $bh$ arcs in total. This proves the bound.

Form a balanced bipartite graph with the pairs $x_i,y_i$, the matching $M$ of corresponding pairs, and one edge $x_i y_j$ per arc of $D$. Every label $x_i$ has degree $b+1$, and strong connectivity gives strict Hall expansion for all nonempty proper subsets of the label shore. This is itself a minimal set of the type above. If a host with minimum degree at least $b$ on both shores is desired, adjoin $b$ new label vertices adjacent to every $y_i$. The original labels still form an eligible minimal set, with exactly the same induced core and matching.

Each directed cycle is also the vertex support of a directed path obtained by omitting its closing arc. Hence every $M$-alternating cycle in the core has at most $|S|-1$ chords on $2|S|$ vertices. A path made up of $p$ whole matched pairs similarly spans at most $3p-1$ edges on $2p$ vertices. An arbitrary alternating path consists of such pairs with at most two extra end vertices. Each extra end vertex touches at most $p$ vertices among the pairs, and the two extra vertices give at most one more edge. For $p\ge1$ even the bound $5p$ is below the dense-path threshold; a path containing no matching edge has at most two vertices.

The original undirected graph contains an explicit target witness for every $b\ge4$. Take $b$ leaf labels below a common vertex at depth $b-1$ and the $b$ head vertices corresponding to their shared ancestors at depths zero through $b-1$. They span a complete bipartite graph with $b$ vertices per shore. Its Hamilton cycle has $b^2-2b\ge2b$ chords. The example eliminates the fixed-matching deduction, while leaving the full graph available for other choices of path or matching.

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1121)
