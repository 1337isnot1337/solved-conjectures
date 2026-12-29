# Score three across a split with a single contact

A set is in general position if every shortest directed path meets it at most twice. The **score** of an orientation is the maximum size of such a set. Write $`c(G)`$ for the largest order of an induced subgraph admitting a transitive orientation.

**Theorem.** Let $`G`$ be a finite simple graph partitioned into nonempty sets $`A,B`$, each inducing a graph with a Hamilton path. Let the crossing edges be exactly $`az`$ for $`a\in Z`$, with $`\varnothing\ne Z\subseteq A`$ and $`z\in B`$. If $`G`$ admits score two and has at least three vertices, it admits score three.

Together with [the low scores across a split](LOW-SPLIT.md), this gives **an interval of scores whenever either side has just one contact**. Indeed all scores from four through $`c(G)`$ occur, and every pair is in general position. The maximum score is $`c(G)`$ by [Chandran et al., Theorem 4.4](https://arxiv.org/html/2604.15909v1#S4).

This is a written partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878), [Chandran et al., Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25). We adapt the [endpoint change for a module](MODULE.md#obtaining-three) using shortest paths through the common vertex $`z`$. The neighbours of $`z`$ in $`A`$ can be arbitrary.

## Paths through one vertex

Assume score two occurs. In such an orientation every triple is collinear, meaning it lies on some shortest path. We can assume $`G`$ has no Hamilton path by the [Hamilton path theorem](HAMILTON.md), since every three-vertex graph admits a transitive orientation. We can also assume $`B\ne\{z\}`$ by the [one-vertex result](ONE-VERTEX.md).

There is no bridge. Otherwise, for a bridge directed $`x\to y`$, take any two vertices on the side of $`x`$ together with $`y`$. The pair lies on a shortest path ending at $`x`$, since passage through the bridge is possible in just one direction. Thus all vertices on this side have distinct finite distances to $`x`$, so a longest of these shortest paths spans the side. The singleton side is immediate. The same argument from $`y`$ on the other side gives a Hamilton path through the bridge.

Put $`A^+=A\cup\{z\}`$. Both $`A^+`$ and $`B`$ are bridgeless since no simple cycle uses both sides of $`z`$. In any orientation a path cannot leave either part and return, and shortest paths on opposite sides ending and starting at $`z`$ concatenate to shortest paths.

We make an order **geodesic** by directing the path forwards and all chords backwards. No arc advances more than one rank. On a bridgeless graph this orientation is strongly connected. Indeed every cut between consecutive ranks has a chord giving a way back across that path edge, using forward path segments at either end.

Likewise, in a geodesic Hamilton order on $`A`$, the vertices up to and including the first contact belong to one strong component, as do those from the last contact onwards. A cut before the first contact or after the last without a chord would give a bridge of $`A^+`$. In particular every vertex of $`A`$ reaches a contact.

If $`B`$ has a Hamilton order starting at $`z`$, make it geodesic, make the order on $`A`$ geodesic and direct all crossing edges to $`z`$. Any vertex of $`A`$ is collinear with any two of $`B`$, giving score at most three. The sink $`z`$ in $`A^+`$ precludes score two there by the [sink observation](LEAF.md#the-lower-endpoint), as a spanning path ending at $`z`$ could be continued through $`B`$. This gives three.

## Preparing the two sides

Suppose $`B`$ has no Hamilton order starting at $`z`$. We orient $`A^+`$ and $`B`$, naming them $`H,K`$ in one order or the other. Both orientations will be strongly connected.

* The score on $`K`$ is two. Every pair in $`K`$ lies on some shortest path starting or ending at $`z`$.
* In $`H`$ a geodesic $`P=(p_0=L,\ldots,p_m=R)`$ with backward chords covers everything except possibly $`z`$. For some $`0\lt q\le r\lt m`$, the unique shortest path from $`z`$ to $`R`$ follows $`p_q,\ldots,p_m`$, and the unique shortest path from $`L`$ to $`z`$ follows $`p_0,\ldots,p_r`$. Here $`p_q=p_r=z`$ when $`z`$ lies on $`P`$.
* The endpoints $`L,R`$ are nonadjacent. The only outgoing arc at $`L`$ is $`L\to p_1`$, and the only incoming arc at $`R`$ is $`p_{m-1}\to R`$.

If $`A`$ has a Hamilton order ending at a contact, take $`K=A^+`$ with a spanning geodesic ending at $`z`$, and $`H=B`$ with any spanning geodesic. Use the rank of $`z`$ on the latter for $`q=r`$. An edge $`LR`$ would close a spanning cycle of $`B`$, allowing $`z`$ as an endpoint.

Otherwise take $`K=B`$ with its restriction of the given score-two orientation. Every pair in $`K-\{z\}`$ lies on a shortest path starting or ending at $`z`$, by considering a triple with any vertex of $`A`$. Each $`b\in K-\{z\}`$ must both reach and be reached from $`z`$. Indeed a shortest path containing $`b`$ and two vertices of $`A`$ must have $`b`$ as an endpoint, after trimming to the triple. If only one direction of passage were possible, all pairs of $`A`$ would lie on shortest paths from $`z`$ in $`A^+`$, or all on shortest paths to $`z`$. Distinct finite distances in that direction would give a spanning geodesic with endpoint $`z`$, contrary to this case.

Take $`H=A^+`$ and make a Hamilton order $`P`$ of $`A`$ geodesic. Write $`q,r`$ for the first two contact ranks, which exist since there is no bridge. Send $`z\to p_q`$ and direct all other crossing edges to $`z`$. The order remains geodesic since every excursion through $`z`$ goes backwards in rank. The two stated shortest paths are unique by the sole exit at $`z`$, the first available entrance to $`z`$ and the forward rank bound. Strong connectivity follows from the initial and final strong components above. Both endpoints miss $`z`$, and $`LR`$ would close a spanning cycle on $`A`$.

Combine the orientations. At most two vertices of $`K`$ and two of $`P-\{z\}`$ can be selected in general position. Any pair in $`K`$ is collinear with any vertex of $`P-\{z\}`$ by strong access through $`z`$ and the pair property. Thus the score is at most three.

## Changing an endpoint

If the combined score is two, take $`b\in K-\{z\}`$. Collinearity of $`L,R,b`$ forces one of the orders

```math
\text{(I)}\quad z,R,L,\qquad
\text{(II)}\quad R,L,z
```

on a shortest path. Indeed $`b`$ cannot occur internally between vertices of $`H`$, and the two specified shortest paths rule out $`b,L,R`$ and $`L,R,b`$. Both alternatives cannot hold. We could use the same shortest segment from $`R`$ to $`L`$ in both, prefixing it by the specified path from $`z`$ and, separately, appending the specified path to $`z`$. The segment could have no internal vertex since those two paths cover $`H`$. This would give $`RL`$. By reversing all arcs and the order of $`P`$ if needed, assume (I). Reversing both replaces $`(q,r)`$ by $`(m-r,m-q)`$ and interchanges the two prescribed shortest paths. The rank inequalities and the pair condition in $`K`$ are unchanged.

No shortest path from $`p_i\ne L`$ to $`z`$ uses $`L`$. For $`i\le r`$ this follows from the unique specified path to $`z`$. For $`i\gt r`$ replace the segment from $`p_i`$ to $`L`$ by the shortest one via $`R`$ supplied by (I). This would give (II).

Reverse $`L\to p_1`$ to make $`L`$ a sink. Shortest paths avoiding $`L`$ remain shortest since no new path between other vertices can use the sink. By nontraceability and the sink observation the new score is at least three.

Two members of $`K`$ cannot be selected with two of $`P-\{z\}`$. If the pair in $`K`$ lies on a shortest path from $`z`$, one of the other vertices is different from $`L`$ and still reaches $`z`$. If the pair lies on a shortest path to $`z`$, then $`z`$ still reaches $`L`$ and all ranks from $`q`$ onwards. If both other vertices are earlier than $`q`$ and different from $`L`$, they lie together on the surviving forward route to $`z`$, hence are collinear with either member of $`K`$.

Thus four selections would require $`L`$, two further vertices $`p_i,p_j`$ of $`P-\{z\}`$ with $`0\lt i\lt j`$, and one $`b\in K`$, since $`P-L`$ remains geodesic. If $`j\le r`$ the surviving forward route to $`z`$ makes $`p_i,p_j,b`$ collinear. Hence $`j\gt r`$. If the path in (I) remains shortest, it contains $`p_j`$ and can be prefixed by a shortest path from $`b`$ to $`z`$, again excluding the selection.

Otherwise a shorter path from $`z`$ to $`L`$ must use the new last arc $`p_1\to L`$. Its prefix was already available. Thus no old shortest path could contain $`z,\ldots,L,p_1`$ in that order. Take an old shortest path witnessing collinearity of $`p_i,p_j,b`$, trimmed to the triple. It cannot use $`L`$ internally. If $`L`$ preceded $`b`$, there would be a shortest segment from a vertex of $`P-L`$ through $`L`$ to $`z`$, already excluded. If $`b`$ preceded $`L`$, the path would contain $`z,\ldots,L,p_1`$, also excluded. This includes $`b=z`$. The witness survives, excluding four and proving the theorem.

Clear1nsight used OpenAI Codex to develop and check this written argument.
