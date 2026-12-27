# General position spectra of graphs with a Hamilton path

For an orientation $`D`$ of a finite simple graph $`G`$, a set is in **general position** if every shortest directed path meets it in at most two vertices. Equivalently, no shortest path between two members contains a third, since subpaths of shortest paths are shortest. Write $`g(D)`$ for the largest size of such a set, called the **score**. The spectrum of $`G`$ consists of the scores of all its orientations.

An orientation is **transitive** if every directed two-edge path has a forward shortcut. A graph admitting such an orientation is a comparability graph. Identify a vertex set $`X`$ with its induced subgraph, and let $`c(X)`$ be the largest size of a subset of $`X`$ inducing a comparability graph. Write $`c(G)=c(V(G))`$.

**Theorem.** If $`G`$ has a Hamilton path and at least two vertices, its spectrum is exactly

```math
\{t\in\mathbb Z\mid 2\le t\le c(G)\}.
```

The one-vertex graph has spectrum $`\{1\}`$. This proves the traceable case of [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25). The general question in [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878) includes graphs without a Hamilton path.

The endpoints follow from [Theorem 4.4 and Lemma 4.9 of the same paper](https://arxiv.org/html/2604.15909v1#S4). Any pair is in general position. Directing the Hamilton path forward and every chord backward makes it a geodesic, since no arc advances more than one position. This attains two. Every general position set induces a transitive orientation, since a directed two-edge path without a forward shortcut is shortest. Conversely, orient a set of size $`c(G)`$ transitively and direct all its boundary edges outwards. A path between its vertices cannot leave and return, so these vertices are in general position.

## Approach and prior work

The [comparability suffix theorem](COMPARABILITY.md) realizes score $`t\ge2`$ when the final $`t`$ vertices of a Hamilton path admit a transitive orientation. Earlier results include the [separating-pair theorem](TWO-CUT.md) in [#3085](https://github.com/1337isnot1337/solved-conjectures/pull/3085) and the [terminal cut theorem](TERMINAL-CUT.md) in [#3146](https://github.com/1337isnot1337/solved-conjectures/pull/3146). Cinna Davis studied the spectrum for [unbalanced complete bipartite graphs](BIPARTITE.md) and [the score two in complete bipartite graphs](BIPARTITE-TWO.md).

We use the [order excluding maximum transitive sets](BRIDGE.md#an-order-excluding-all-maximum-transitive-sets) and the [source theorem](SOURCE-FORCE.md#proof-of-the-source-theorem). The main step is to partition a suffix by adjacency to the neighbours of its first vertex. If a neighbour is omitted from a maximum general position set, we can restore the first such neighbour while controlling distances from the exterior path. If all neighbours are selected, a single prescribed arc will suffice.

## The two paths

Suppose an integer $`t`$ between two and $`c(G)`$ is missing. Fix a Hamilton path and take its shortest suffix $`H`$ with $`c(H)=t`$. Such a suffix exists because adding a vertex increases $`c`$ by at most one. Let $`e`$ be its first vertex. Write

```math
J=H-\{e\},\qquad P=V(G)\setminus H,\qquad B=P\cup\{e\}.
```

Then $`c(J)=t-1`$. If $`|J|=t-1`$, the whole suffix $`H`$ admits a transitive orientation and the [comparability suffix theorem](COMPARABILITY.md) gives score $`t`$. Hence $`|J|\ge t`$. In particular $`J`$ is connected by its spanning path and is not complete. A shortest path in $`J`$ between nonadjacent vertices starts with an induced three-vertex path.

We use the path on $`P`$ to find a large transitive subset of $`J`$, and the longer path on $`B`$ to derive a contradiction. Call an orientation **high** if $`g(D)\ge t`$. In a high orientation let $`S`$ be a maximum general position set and call its vertices selected. Since $`t`$ is missing, $`|S|\ge t+1`$.

Making a selected vertex a sink preserves high score. Indeed, old shortest paths between the other selected vertices avoid it and survive. After the move any path between those vertices avoids the sink, so it already existed. Thus the other selected vertices remain in general position.

Fix a linear order on $`J`$. In a nonempty family of high orientations closed under these moves at selected vertices of $`J`$, we can ensure that **each selected vertex of $`J`$ receives its edges from all earlier vertices of $`J`$**, including omitted vertices. Maximize the counts of forward arcs within $`J`$ lexicographically by the position of the tail, earliest first. A selected vertex sending an arc backwards could be made a sink, gaining a forward arc at an earlier tail and losing none before that tail. The same proof works if moves at the very first vertex are disallowed.

**No high orientation makes a spanning path of $`B`$ geodesic in the full graph.** Otherwise keep that path geodesic and apply the preceding argument. A sink move in $`J`$ preserves the path and cannot give it a shortcut. Since $`J`$ contains an induced three-vertex path, the [excluding order](BRIDGE.md#an-order-excluding-all-maximum-transitive-sets) on $`J`$ bounds any forward transitive subset by $`c(J)-1=t-2`$. This bounds $`|S\cap J|`$. At most two more selected vertices lie on the geodesic in $`B`$, a contradiction.

## Entry distances

Put $`N=N_G(e)\cap J`$ and $`R=J\setminus N`$. The next vertex after $`e`$ on the Hamilton path belongs to $`N`$. List $`B`$ in reverse Hamilton order as $`b_0=e,b_1,\ldots,b_k`$. For $`x\in J`$ define

```math
\lambda(x)=1+\min\{j:b_jx\in E(G)\},
```

with $`\min\varnothing=\infty`$. The value is one on $`N`$ and at least two on $`R`$.

Suppose $`W\subseteq J`$ has size $`t-1`$ and $`U\subseteq N\setminus W`$. For $`x\in W`$ put

```math
L(x)=
\begin{cases}
\min\{\lambda(x),2\} & \text{if }x\text{ has a neighbour in }U,
\\ \lambda(x) & \text{otherwise}.
\end{cases}
```

**Entry rule.** It is impossible to orient $`W`$ transitively with $`L(x)\ge L(y)`$ on every arc $`x\to y`$.

Indeed, orient the path $`b_0,\ldots,b_k`$ forward and its chords backward. Direct all edges between the following blocks from earlier to later, leaving the orientation inside $`U`$ and the last block arbitrary.

```math
 B,\qquad U,\qquad W,\qquad J\setminus(U\cup W).
```

The path on $`B`$ is geodesic, with $`b_j`$ at distance $`j`$ from $`e`$. The shortest length from $`e`$ to $`x`$ with first entry into $`W`$ at $`x`$ is exactly $`L(x)`$. A direct entry from $`B`$ costs $`\lambda(x)`$. Entering via $`U`$ costs at least two, attained whenever possible since $`e`$ points to every vertex of $`U`$.

A path from $`e`$ to $`y\in W`$ first entering $`W`$ elsewhere at $`x`$ stays in $`W`$ thereafter and has length at least $`L(x)+1>L(y)`$ by monotonicity. Here $`L(x)`$ is finite whenever that entry occurs. Paths between vertices of $`W`$ stay there, and no path goes from $`W`$ to $`e`$. Thus $`W\cup\{e\}`$ is in general position. This gives a high orientation with $`B`$ geodesic, a contradiction.

In particular $`N\ne J`$, since otherwise a maximum transitive subset of $`J`$ with $`U=\varnothing`$ would have all labels one. By connectedness of $`J`$ some edge joins $`N`$ and $`R`$.

## Obtaining a source in the suffix

Now orient the path on $`P`$ forward in the order $`b_1,\ldots,b_k`$, with chords backward and all edges from $`P`$ to $`H`$ pointing into $`H`$. The path on $`P`$ is geodesic if nonempty. Its induced orientation has score at most two, also when $`P`$ is empty. In $`H`$ orient a subset of size $`t`$ transitively and direct its boundary edges within $`H`$ outwards. This gives a high orientation because a path between vertices of that subset cannot leave and return.

By the [source theorem](SOURCE-FORCE.md#proof-of-the-source-theorem) some high orientation fixes every edge touching $`P`$ and makes $`e`$ a source within $`H`$. Let $`\mathcal F`$ be the nonempty family of all such high orientations. Every edge between $`B`$ and $`J`$ points into $`J`$, and the only out-neighbours of $`e`$ are the vertices of $`N`$. Sink moves at selected vertices of $`J`$ preserve this family.

For a maximum general position set $`S`$ in any member of $`\mathcal F`$, write $`T=S\cap J`$. Since at most two selected vertices lie on $`P`$ and $`T`$ induces a transitive orientation, we have

```math
t-2\le |T|\le c(J)=t-1.
```

When $`|T|=t-2`$, the vertex $`e`$ is selected.

## An arc from the neighbourhood

We first show that if $`N`$ induces a disjoint union of cliques, **some** member of $`\mathcal F`$ has an arc $`i\to v`$ with $`i\in N`$ and $`v\in R`$.

Suppose instead that every edge of this cut points into $`N`$ in every member. Let $`Z`$ consist of the vertices of $`R`$ with no neighbour in $`N`$. Every vertex of $`R\setminus Z`$ is omitted from every maximum set, since making it a sink would give a forbidden arc. Thus $`T\subseteq N\cup Z`$.

Choose $`v\in R\setminus Z`$ and let $`Q`$ be its nonempty set of neighbours in $`N`$. Maximize the outdegree of $`v`$ in $`J`$ over $`\mathcal F`$. At any optimum every selected neighbour of $`v`$ in $`J`$ receives its edge from $`v`$, since making it a sink would otherwise increase the count. As $`v`$ is omitted, every selected vertex of $`J`$ can now be made a sink preserving this maximum.

Apply the [shortest-path potential](SOURCE-FORCE.md#a-shortest-path-potential) from the [terminal cut argument](TERMINAL-CUT.md) to break ties. In $`J`$ let $`A_k`$ be the set reachable from $`v`$ within $`k`$ steps. Minimize the sizes of

```math
\{(a,b)\in J\times J\mid a\in A_k,\ (b\in A_k\text{ or }a\to b)\}
```

in descending order of $`k`$ from $`|J|`$ to zero. Then no member of $`T`$ is internal to a shortest path from $`v`$ in $`J`$. Indeed, if $`x\in T`$ is internal at distance $`m`$ on such a path, making it a sink cannot enlarge any $`A_k`$ for $`k\ge m`$. Only $`x`$ could be newly reached within that radius, and it was already present. All new arcs enter $`x`$, so none of these pair sets grows. At radius $`m`$ the pair from $`x`$ to its successor disappears, contradicting the choice.

**No vertex of $`Q`$ is selected at this optimum.** Otherwise take $`i\in T\cap Q`$ and reverse just $`v\to i`$. We show that $`S\setminus\{i\}`$ stays in general position. Old shortest paths between retained vertices avoid $`i`$ and survive. Consequently any new shortest path between retained vertices violating general position must use $`i\to v`$.

Its prefix up to $`i`$ was shortest before the reversal. A shorter old route avoiding $`v\to i`$ would survive. A shorter old path using that arc would reach $`v`$ earlier along unchanged arcs, again giving a shortcut. Deleting cycles from the resulting walk can only shorten it. Since $`i`$ was selected, no retained vertex is internal to the prefix.

The suffix from $`v`$ stays in $`J`$ and avoids $`i`$. It too was shortest in the old $`J`$. Otherwise a shorter old shortest path would have to use $`v\to i`$, placing $`i\in T`$ internally on a shortest path from $`v`$, contrary to the potential. The same potential excludes every retained vertex from the interior of the suffix. Since $`v`$ is omitted, the claimed violation is impossible. The reversal therefore gives score at least $`t`$ while preserving every edge touching $`B`$. This contradicts the assumed directions in $`\mathcal F`$.

Finally adjoin $`v`$ as a source to the old transitive orientation on $`T\cap Z`$. If $`x\to y`$ is an arc there and $`vx`$ is present, then $`v\to x`$ and $`v\to y`$ must both be present, the latter because otherwise $`v\to x\to y`$ would be shortest with a selected internal vertex. Thus the extension is transitive. In each clique of $`N`$ order the neighbours of $`v`$ last and orient edges forward. This also allows $`v`$ as a source. The constructions combine transitively because no edge joins $`N`$ to $`Z`$ and the common vertex $`v`$ is a source. Since $`Q\ne\varnothing`$ and $`Q\cap T=\varnothing`$, we obtain

```math
c(J)\ge |T\cap Z|+1+|N|\ge |T|+2\ge t,
```

a contradiction. This proves the required existence of an arc.

## Ordering the vertices of the suffix

We construct a linear order of $`J`$ by processing the vertices of $`N`$ one at a time. Call these vertices pivots. Their processing order and their positions in the final order of $`J`$ can differ.

* If $`N`$ contains an induced three-vertex path $`a,b,c`$, process $`a,b`$ first, in that order. Use the whole family $`\mathcal F`$.
* Otherwise $`N`$ is a disjoint union of cliques. Indeed a shortest path between nonadjacent vertices in a component would start with an induced three-vertex path. Choose $`i\to v`$ as proved above and restrict $`\mathcal F`$ to members containing this arc. Process $`i`$ first.

In either case process the remaining pivots in any fixed order.

Start with a single cell containing $`J`$. At each stage the ordered list consists of fixed individual pivots and cells of unprocessed vertices. Each cell has a common adjacency pattern to the processed pivots. Call it positive if its vertices see at least one processed pivot, and negative otherwise.

For the next pivot $`u`$, use the signs **before** this step. Take $`u`$ out of its cell, fixing it at the front of that cell if negative and at the end if positive. Split the remaining part of **every** cell in place according to adjacency to $`u`$, deleting empty parts.

* In a negative cell put neighbours first, then non-neighbours.
* In a positive cell put non-neighbours first, then neighbours.

After the final pivot, order the vertices within each remaining cell of $`R`$ by nonincreasing $`\lambda`$, breaking ties arbitrarily.

We record two consequences.

1. The first pivot is first in the final order. The unique negative cell, when present, is always last, by induction on the splits. Hence for any $`x\in R`$ seeing a pivot, its first neighbour in the processing order precedes $`x`$ in the final order. Until this step $`x`$ is in the negative cell, and the pivot is either placed first there or belongs to an earlier cell. Vertices of $`R`$ missing all of $`N`$ form the last cell if any such vertices exist.
2. Write $`M(x)=N_G(x)\cap N`$. Suppose $`x,y\in R`$ have the same first neighbour in the processing order, and $`x`$ precedes $`y`$ in the final order. If $`M(y)\subseteq M(x)`$, then $`M(y)=M(x)`$ and $`\lambda(x)\ge\lambda(y)`$. Indeed after that first neighbour their common cell is positive. Strict containment would make the first later pivot distinguishing them put $`y`$ first. Equality leaves them in the same final cell.

Impose this order using the sink moves above and take a maximum set $`S`$ in the resulting orientation. In the second case only a sink move at $`i`$ could destroy $`i\to v`$, and $`i`$ is first. Thus every selected vertex of $`J`$ receives its edges from all earlier vertices of $`J`$ in either case. In the first case $`a`$ precedes $`b`$ and $`b`$ precedes $`c`$ by the split at $`a`$. Consequently **if all pivots are selected, the second case holds**, since $`a\to b\to c`$ would be a selected path without its shortcut.

## Separating cells and restoring pivots

After processing any initial sequence of pivots all belonging to $`T`$, the selected portions of distinct remaining cells are anticomplete, meaning there are no edges between them. We prove this by induction. Just before a selected pivot $`u`$ is processed, every selected vertex in another cell misses $`u`$ by induction. So the split at $`u`$ does not separate selected vertices in any such cell. Within its own cell the relative order is either

```math
u,\quad\text{neighbours},\quad\text{non-neighbours}
\qquad\text{or}\qquad
\text{non-neighbours},\quad\text{neighbours},\quad u.
```

An edge between selected vertices of the two parts would give a forward two-edge path on selected vertices requiring the absent edge between $`u`$ and a non-neighbour. This proves the assertion.

In particular, among the selected vertices remaining immediately after removing any such pivot $`u`$, no edge joins a neighbour of $`u`$ to a non-neighbour. This is a statement about the underlying graph. Thus after giving those vertices any transitive orientation, we may restore $`u`$ either as a source or as a sink. For instance, if $`u`$ is a source, every $`u\to x\to y`$ has the shortcut $`u\to y`$. Restoring pivots in reverse processing order uses exactly this property at each step.

We also need a version with one extra vertex $`w`$ already adjoined as a sink. Keep $`w`$ a sink throughout. At the step restoring $`u`$, the vertices present are precisely those still selected just after removing $`u`$, together with $`w`$. Restore each pivot $`u`$ as a source if adjacent to $`w`$, and as a sink otherwise. In the former case the only additional two-edge path to check has form $`u\to x\to w`$ and its shortcut is present. In the latter case $`u,w`$ are both sinks. Reversing these directions gives the rule for an extra source. No separation hypothesis on the extra vertex is needed.

## When a pivot is omitted

Let $`w`$ be the first omitted pivot and consider the cells immediately before processing it. On the selected vertices remaining in these cells, keep the old orientation in the negative cell and reverse it in each positive cell. Each piece is transitive, and the pieces are anticomplete by separation. The split at $`w`$ now places its neighbours first in the forward order of each piece. Hence $`w`$ can be added as a sink, since every arc into a neighbour of $`w`$ comes from a neighbour. Restore the earlier pivots in reverse processing order with this extra sink. This gives a transitive orientation on $`W=T\cup\{w\}`$.

If $`|T|=t-1`$, this contradicts $`c(J)=t-1`$. So $`|T|=t-2`$ and $`e`$ was selected. We use the entry rule with this $`W`$ and $`U=N\setminus W`$.

For every selected $`x\in R`$ with $`M(x)\ne\varnothing`$, its first neighbour $`n`$ in the processing order was omitted. Indeed $`n`$ precedes $`x`$ in the final order, so $`n\to x`$ even if $`n`$ is omitted. If selected, $`n`$ would lie on the geodesic $`e\to n\to x`$ between selected vertices. Thus all selected vertices of $`R`$ are in the negative cell just before processing $`w`$. They miss all earlier pivots.

Every vertex of $`W\cap N`$ has label one. Each positive cell contains only vertices of $`N`$ among its selected vertices. In the negative cell no old selected arc points from $`N`$ into $`R`$, again by the geodesic of length two from $`e`$. Restored pivots miss the selected part of $`R`$, and $`w`$ is a sink. We need only check $`L(x)\ge L(y)`$ on arcs $`x\to y`$ between selected vertices of $`R`$, which retain their old directions.

* The selected vertices of $`R`$ missing $`N`$ lie in the last cell, ordered by nonincreasing $`\lambda`$, and keep these labels. There is no edge from any selected $`x\in R`$ seeing $`N`$ to any such selected $`y`$. An edge would point $`x\to y`$ by the order. Taking $`n`$ to be the first neighbour of $`x`$ in $`N`$ gives a geodesic $`e\to n\to x\to y`$ with $`e,x,y`$ selected. It is shortest because every arc out of $`e`$ goes into $`N`$ and $`y`$ misses $`N`$.
* Among the remaining selected vertices of $`R`$, those seeing $`w`$ precede those missing $`w`$ by the negative-cell split. Those missing $`w`$ have label two, since their first neighbour is omitted and different from $`w`$, hence in $`U`$. This is the least possible label on $`R`$.
* Consider an arc $`x\to y`$ with both vertices seeing $`w`$. They have the same first neighbour $`w`$. If $`y`$ sees $`U`$ then $`L(y)=2\le L(x)`$. Otherwise each $`n\in M(y)\setminus\{w\}`$ is selected. The old direction must be $`y\to n`$, since $`e\to n\to y`$ would be a selected geodesic. Transitivity on $`x,y,n`$ gives $`xn`$. Including the common neighbour $`w`$ we have $`M(y)\subseteq M(x)`$. Property 2 of the order gives equality and $`\lambda(x)\ge\lambda(y)`$. Neither vertex sees $`U`$, so their labels keep this inequality. This also covers $`M(y)=\{w\}`$.

The entry rule now gives a contradiction.

## When all pivots are selected

Here the orientation contains the prescribed arc $`i\to v`$ with $`i\in N`$ and $`v\in R`$. If $`|T|=t-1`$, keep the selected portions of the final cells of $`R`$ in their old orientations. They are anticomplete and ordered within each cell by nonincreasing $`\lambda`$. Restore each pivot as a sink when it is added. The resulting transitive orientation still has nonincreasing labels, since the pivots have label one. Apply the entry rule with $`W=T`$ and $`U=\varnothing`$.

It remains that $`|T|=t-2`$ and $`e`$ is selected. By the first-neighbour argument, every selected vertex of $`R`$ misses $`N`$. In particular $`v`$ is omitted and precedes every selected vertex of $`R`$. If $`v`$ saw any such $`y`$, the order would give $`v\to y`$. Then $`e\to i\to v\to y`$ would be a geodesic containing $`e,i,y`$, since $`y`$ misses every out-neighbour of $`e`$.

Thus $`v`$ has no edge to the remaining selected part of $`R`$. Keep that part in its final cell order and adjoin $`v`$ as a source. Restore the pivots in reverse processing order, making each a sink if adjacent to $`v`$ and a source otherwise. The restoration rule gives transitivity. The selected part of $`R`$ misses all pivots, and every edge at $`v`$ points to a pivot with label one. Consequently labels are nonincreasing. Applying the entry rule with $`W=T\cup\{v\}`$ and $`U=\varnothing`$ gives the final contradiction. This proves the theorem.

## Lean verification

The exact statement is [`GPInterval.Rank.traceable_spectrum`](GPHamilton.lean). Its inputs are a finite vertex type, a symmetric loopless adjacency relation, a [Hamilton path](GPPaths.lean), an order of at least two and a natural number $`t`$. The conclusion is an equivalence.

**Lean excerpt**

```lean
(∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ
```

Here [`score`](GPProfiles.lean) is the maximum size of a general position set. The companion theorem `GPInterval.Rank.traceable_interval` proves the interval assertion without the size bound. Neither theorem requires a specified orientation of the path.

* [The suffix reduction](GPHamSuffix.lean) supplies the two exterior paths. [Source forcing](GPSourceForce.lean) and [selection in a fixed order](GPHamChoose.lean) permit a prescribed first pivot. [The entry lemma](GPTopEntry.lean) handles ties and unreachable entries with a finite bound in place of infinity.
* [The crossing proof](GPHamCross.lean) combines [the potential](GPHamPotential.lean), [the reversal](GPHamFlip.lean) and [a transitive extension](GPHamCluster.lean).
* [The pivot order](GPPivotOrder.lean) uses lexicographic keys for the cell splits. [Separation](GPPivotSplit.lean) and [restoration](GPPivotRestore.lean) give the two cases of [an omitted pivot](GPPivotOmit.lean) and [all pivots selected](GPPivotAll.lean).
* [`pivot_components`](GPHamilton.lean) combines the cases. Under the missing-score assumption, $`N`$ induces a union of cliques and no edge joins it to $`R`$. The last step of `traceable_spectrum` contradicts this using the spanning path in $`J`$.

See the [reproduction instructions](INTERVAL.md#lean-verification). Clear1nsight used OpenAI Codex to develop, formalize and review the arguments.
