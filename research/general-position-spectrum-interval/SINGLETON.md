# Score three at a cut vertex

The **score** of an orientation is the largest size of a vertex set meeting every shortest directed path in at most two vertices. A triple is **collinear** if some shortest path contains it. By taking subpaths we may assume two members are the endpoints. Score two means every triple is collinear.

**Theorem.** Let a finite simple connected graph $`G`$ be the union of induced subgraphs $`H,K`$ intersecting in just one vertex $`z`$, with $`H-z`$ and $`K-z`$ both nonempty. Suppose $`H`$ has a Hamilton path. If $`G`$ admits score two, it admits score three.

**Corollary.** If $`G`$ is connected, splits into two traceable induced parts and has a cut vertex, then score two implies score three. No restriction on the edges between the parts is needed. To see this, let $`z`$ be a cut vertex in one part $`A`$. The other part lies in one component $`C`$ of $`G-z`$. Take $`H=G[V(G)\setminus C]`$ and $`K=G[C\cup\{z\}]`$. Deleting $`z`$ from a Hamilton order of $`A`$ leaves at most two path segments, each contained in one component of $`G-z`$. Discard the segments in $`C`$ and retain $`z`$. The resulting contiguous subpath spans $`H`$, and $`H-z`$ is nonempty. Apply the theorem.

In particular a [split between traceable parts](ALL-FOUR.md) gives an interval spectrum whenever the graph has a cut vertex. This includes the case where all crossing edges share an endpoint $`z`$ and the part containing $`z`$ has another vertex. If the entire part is $`\{z\}`$, apply the [one-vertex theorem](ONE-VERTEX.md). All scores from four through the maximum occur by the split theorem, and every pair is in general position.

This partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878), [Chandran et al., Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25), adapts the [endpoint change for a module](MODULE.md#obtaining-three). The theorem imposes no traceability condition on $`K`$.

## A directed cut

Take an orientation of score two. Assume $`G`$ has no Hamilton path, since otherwise the [Hamilton path theorem](HAMILTON.md) gives three.

The orientation must be strongly connected. Otherwise some nontrivial cut has all arcs directed from one part $`X`$ to the other $`Y`$. Choose a crossing arc $`x\to y`$. Any two vertices of $`X`$ lie on a shortest path ending at $`y`$, by collinearity with $`y`$. Their distances to $`y`$ are finite and distinct. In increasing order of distance the first vertex is $`x`$, and consecutive vertices are joined by a backward arc. Indeed they occur in reverse order on such a shortest path and the segment between them stays in $`X`$, leaving no room for an intermediate vertex. Thus $`X`$ has a Hamilton path ending at $`x`$. Dually $`Y`$ has one starting at $`y`$. Joining them gives a contradiction.

No simple path can leave $`H`$ or $`K`$ and return. Consequently both induced orientations are strongly connected and each part is bridgeless. Shortest paths on opposite sides ending and starting at $`z`$ concatenate to shortest paths. Keep the orientation on $`K`$. Every pair there lies on a shortest path starting or ending at $`z`$, by collinearity with any vertex of $`H-z`$.

## Orienting the traceable side

Direct a Hamilton order $`P=(p_0=L,\ldots,p_m=R)`$ of $`H`$ forward with all chords backward. The path is geodesic, and each forward segment is uniquely shortest since no arc advances more than one rank. This orientation is strongly connected. Every cut between consecutive ranks has a chord by bridgelessness, giving a way back across that path edge using forward segments at either end.

If possible take $`R=z`$. Otherwise write $`z=p_q`$ with $`0\lt q\lt m`$. Then $`L,R`$ are nonadjacent since a Hamilton cycle could be opened at $`z`$. With this new orientation on $`H`$ the combined score is at most three. Each side contributes at most two selected vertices, and any pair in $`K`$ is collinear with any vertex of $`H-z`$ by strong connectivity and the pair property.

Suppose the score is still two. When $`z`$ is internal, consider $`L,R,b`$ for $`b\in K-z`$. The vertex $`b`$ cannot be internal between two vertices of $`H`$. The unique forward segments from $`z`$ to $`R`$ and from $`L`$ to $`z`$ exclude $`b,L,R`$ and $`L,R,b`$. Thus some shortest path has one of the orders

```math
\text{(I)}\quad z,R,L,\qquad
\text{(II)}\quad R,L,z.
```

They cannot both occur. The same shortest segment from $`R`$ to $`L`$ could be used in both, preceded in (I) by the suffix from $`z`$ and followed in (II) by the prefix to $`z`$. Since these cover $`H`$, the segment would have no internal vertex, forcing the absent edge $`RL`$. Reversing all arcs and the order of $`P`$ if needed, assume (I).

## Making the first vertex a sink

No shortest path from any $`p_i\ne L`$ to $`z`$ uses $`L`$. This follows from the forward path when $`z=R`$ or $`i\le q`$. Otherwise replacing the segment from $`p_i`$ to $`L`$ by the shortest one through $`R`$ supplied by (I) would give (II).

Reverse $`L\to p_1`$ to make $`L`$ a sink. Shortest paths avoiding $`L`$ remain shortest since no new path between other vertices can use the sink. By the [sink observation](LEAF.md#the-lower-endpoint) and nontraceability, the new score is at least three.

Any simple path ending at $`L`$ avoids its old outgoing arc. In particular $`z`$ still reaches $`L`$. Two members of $`K`$ cannot be selected with two of $`H-z`$. If the pair in $`K`$ lies on a shortest path from $`z`$, one of the other vertices differs from $`L`$ and still reaches $`z`$. If the pair lies on a shortest path to $`z`$, then $`z`$ still reaches $`L`$ and every vertex after $`z`$ in the order. Any two vertices before $`z`$ other than $`L`$ lie together on the surviving forward path to $`z`$, hence are collinear with either member of $`K`$.

Thus four selections would require $`L`$, two further vertices $`p_i,p_j`$ of $`H-z`$ with $`0\lt i\lt j`$, and one $`b\in K`$, since $`P-L`$ remains geodesic. If $`p_j`$ precedes $`z`$, the surviving forward path to $`z`$ makes $`p_i,p_j,b`$ collinear. Hence $`z`$ is internal and $`j\gt q`$. If the path in (I) remains shortest, it contains $`p_j`$ and can be prefixed by a shortest path from $`b`$ to $`z`$, again excluding the selection.

Otherwise a shorter path from $`z`$ to $`L`$ must use the new final arc $`p_1\to L`$. Its prefix was already available. Thus no old shortest path could contain $`z,\ldots,L,p_1`$ in that order. Take an old shortest path witnessing collinearity of $`p_i,p_j,b`$, trimmed to the triple. It cannot use $`L`$ internally. If $`L`$ preceded $`b`$, there would be a shortest segment from a vertex of $`P-L`$ through $`L`$ to $`z`$, already excluded. If $`b`$ preceded $`L`$, the path would contain $`z,\ldots,L,p_1`$, also excluded. This includes $`b=z`$. The witness survives, excluding four and proving the theorem.

## Lean verification

[`directed_cut_path`](GPCutStrong.lean) gives a spanning directed path through any specified crossing arc when the orientation has score at most two and the cut is directed. The [cut argument](GPCutThree.lean) proves `GPInterval.Rank.cut_vertex_three` with a Hamilton path required only on the first side of the separation through $`z`$. The [partition corollary](GPCutParts.lean) needs no restriction on the crossing edges. [`cut_split_interval`](GPCutInterval.lean) combines this with the [range from four](GPFour.lean). See the [replay instructions](INTERVAL.md#lean-verification).

Clear1nsight used OpenAI Codex for the proof, formalization and checks.
