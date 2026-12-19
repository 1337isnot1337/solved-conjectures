# A sharp two-position bound for swaps and directed three-cycles

Reviewed partial result for [issue 2484](https://github.com/1337isnot1337/solved-conjectures/issues/2484), [ProofAtlas rank 270](https://www.proofatlas.ai/open-problems/#problem-cerny-conjecture-on-shortest-reset-words-of-synchronizing-automata). The general conjecture remains open.

## Statement

Write words in the order of application. Let $Q$ be a set of $n$ states, and let $B$ consist of permutations of $Q$, each a single transposition or a single three-cycle, fixing all remaining states. Join the states moved by each letter into a clique. Assume that the union of these cliques is connected. We do **not** require inverse letters.

**Two-position theorem.** Given an occupied set $X$ of at least two states, write $r=n-|X|$. Any two specified distinct positions can both be occupied in $Xw$ for some word $w$ over $B$ of length at most $2r$.

The bound on this routing problem is sharp. On a path with the edge transpositions, leave the first $r$ positions empty and target positions 1 and 2. The two tokens that finish there start at positions with sum at least $2r+3$. Each transposition decreases their sum by at most one.

**Consequence.** Any complete deterministic automaton containing these letters and at least one singular letter $c$ has a reset word of length at most $(n-1)^2$. Indeed, choose two distinct states identified by $c$. Starting with all states occupied, route to that pair and apply $c$. Each round strictly increases $r$ until one state remains. The cost is at most

```math
\sum_{r=0}^{n-2}(2r+1)=(n-1)^2.
```

There is no constraint on the rank of $c$ or on extra letters. This gives the conjectured bound for the stated class, without any claim of sharpness for its reset thresholds.

## Proof of the two-position theorem

Use the directed graph $D$ of nontrivial single-letter moves. It is strongly connected since each supporting clique comes from a directed cycle. We can stop immediately if both destinations are occupied. Otherwise $r\ge 1$. Name the destinations $p,q$ so that $p$ is at minimum directed distance $d$ from $X$ among the two. Then

```math
d\le r-1.
```

Indeed, for $d>0$ the $d$ vertices after the start on a shortest path to $p$ are initially empty, and $q$ is another empty vertex off that path. Move a token along this path in $d$ letters and call the resulting occupied set $Y$. We have $p\in Y$. Assume $q\notin Y$.

### Holding one position

Delete $p$ from the undirected clique graph. On the remaining vertices use the following directed moves, with the property that occupancy of $p$ and the tail ensures occupancy of $p$ and the head at the end of the move.

- Retain the arcs from letters fixing $p$ at cost one.
- For a cycle $`(x\,y\,p)`$ use $y\to x$ at cost one and $x\to y$ at cost two. The first uses the letter once and the second uses it twice.

If several moves give an arc, choose a cheapest one. The resulting digraph is strongly connected on each undirected component. The only surviving edges of cliques that involved $p$ are precisely the edges of the second rule.

Let $C$ be the component containing $q$. If $C$ contains no token of $Y$, write $s=|C|$. Take a path in $D$ from $p$ to $q$ inside $`C\cup\{p\}`$ of length at most $s$. This is possible because every letter meeting $C$ moves only vertices in this union, and the supporting cycles connect it. This path sends the token at $p$ to $q$. It leaves all tokens outside that union alone. At least one such token exists. A shortest path from any such token to $p$ in $D$, minimizing over the outside tokens, has length at most $r-s+1$. Indeed it cannot enter $C$ before $p$, and each internal vertex is one of at most $r-s$ outside holes. Its letters fix $q$. This gives total cost at most $d+r+1\le 2r$.

Otherwise take a path to $q$ of minimum **number of arcs** from a token in $Y\cap C$ in the digraph of moves holding $p$. Denote the number of arcs by $h$, and the number of cost-two arcs by $t$. The path is simple and every vertex after the start is a hole of $Y$, so $h\le r$. The resulting cost including the initial path is $d+h+t$. When $d=0$ this is already at most $2r$.

### The only possible excess

Suppose $d>0$. If $d=1$, simply use $t\le h\le r=r-d+1$. In this case a vertex pointing to $p$ may already be occupied in $X$.

For $d\ge 2$, every head of a cost-two arc points directly to $p$ in $D$. All vertices pointing to $p$ were empty in $X$, since otherwise $d$ would be at most one. Of the $d$ initial holes on the first shortest path, only its penultimate vertex can point to $p$. The remaining $d-1$ include $p$ itself. Thus at most $r-d+1$ vertices point to $p$. The cost-two arcs have distinct heads because the second path is simple. In both cases

```math
t\le r-d+1,\qquad d+h+t\le 2r+1.
```

If the budget fails then $h=r$ and $t=r-d+1\ge 2$. Two cost-two arcs which are not consecutive allow a shortcut. Write them in path order as $x\to y$ and $z\to u$, supplied by $`(x\,y\,p)`$ and $`(z\,u\,p)`$. The four vertices are distinct. Starting with $p,x$ occupied, use the second letter twice to move $p$ to $u$, then the first twice to move $x$ to $p$. The four letters replace a segment costing at least five. We may therefore assume exactly two cost-two arcs, consecutive, and

```math
d=r-1,\qquad h=r,\qquad t=2.
```

### Changing the first destination

A shortest path from $X$ to $p$ now uses every initial hole except $q$. Let $y$ be the predecessor of $p$ on this path if $d\ge 2$. Then $y$ and $q$ are the only possible heads of the two expensive arcs. If $d=1$, then $r=2$ and we define $y$ as the unique hole of $Y$ other than $q$. Here $y\in X$ because the two initial holes are $p,q$.

In either case $q$ is last on the path of moves holding $p$, so its last two arcs have heads $y,q$ in that order. In particular the last one uses a letter

```math
(y\,q\,p).
```

Instead fill $q$ first, following the initial path only up to $y$ and then applying this letter. For $d=1$ just start at $y$. This path has length $d$ and is shortest, by the original choice of $p$. Apply the same argument with the roles of $p,q$ reversed. If it too runs into the only possible excess, the penultimate head must again be $y$. For $d\ge 2$ this follows from the specified new shortest path. For $d=1$ the new first move takes the occupied $y$ and empty $p,q$ to occupied $q$ and empty $y,p$.

Thus the last expensive arc of this second attempt would require a letter $`(y\,p\,q)`$. But one application of this letter sends the occupied pair $y,p$ to $p,q$. This contradicts the original cost two for $y\to q$ while holding $p$. At least one of the routes therefore meets the $2r$ budget. This completes the proof.

## Why use forward images here?

For $n=2m$ take the path transpositions and the letter $c$ sending $i$ to $\lceil i/2\rceil$, with positions numbered from one. Enlarging the last $m$ states under the preimage of $cw$, with $w$ a permutation word, requires more than $m/2$ of the first $m$ positions to finish on the right. Moving $t$ across requires at least $t^2$ swaps, by counting inversions with the $t$ positions crossing the other way. Thus the forward bound above can work where a linear bound for this form of backward extension fails.

## Scope and checks

The theorem concerns the actual letters available at unit cost. Merely generating a transitive group, or even the symmetric group, does not supply this routing argument. A longer cycle through $p$ can break the two-cost rule. For example, rotations alone cannot change the cyclic separation of a pair. No reduction of the general conjecture to the hypotheses above is known here.

For the general question see [Volkov's survey](https://arxiv.org/html/2508.15655) and the [historical note](https://jalc.de/issues/2019/issue_24_2-4/pp-119-121.pdf). For the earlier pair-routing and synchronization theorem, see [Ruszil](https://doi.org/10.1007/978-3-031-33264-7_17) and the [detailed comparison](ROUTING-AUDIT.md#comparison-with-previous-results). Compare [Zhu's transitive-group theorem](https://doi.org/10.4230/LIPIcs.FSTTCS.2024.34) with a restriction on letter ranks, [Thompson's regular-cluster approach](https://hexagonmath.org/pdf/2611.01512v1) requiring a regular action on the cluster, and [the pair digraph problem](https://arxiv.org/abs/1704.04047). The bound here varies with the number of holes. The search in [issue 2484](https://github.com/1337isnot1337/solved-conjectures/issues/2484) and additional searches on small supports, swaps and three-cycles did not identify this statement. The search is bounded.

This is a written proof. The [publication review](ROUTING-AUDIT.md) includes a separate check of the two-hole case and a [finite replay](check_two_positions.py). No external refereeing. The [Lean formalization](FORMALIZATION.md) is complete.
