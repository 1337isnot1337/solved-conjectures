# High scores across a split

Write $`g(D)`$ for the maximum size of a set in general position in the orientation $`D`$, and $`c(X)`$ for the largest size of a transitively orientable induced subgraph on a subset of $`X`$. Recall that every general position set inherits a transitive orientation. A two-edge directed path with no forward shortcut is shortest. Conversely, a transitively oriented subset with its boundary directed outwards is in general position. In particular the maximum of $`g(D)`$ is $`c(V)`$ by [Chandran et al., Theorem 4.4](https://arxiv.org/html/2604.15909v1#S4).

**Theorem.** Let $`G`$ be a finite simple graph with its vertices partitioned into two nonempty sets $`A,B`$. Let $`G[A]`$ have a Hamilton path. Suppose the crossing edges form a complete bipartite graph between $`Z\subseteq A`$ and $`C\subseteq B`$. Then every integer in $`[c(B)+2,c(V)]`$ is the score of an orientation of $`G`$.

Here $`B`$ need not be connected. There is no hypothesis on either $`G[Z]`$ or $`G[C]`$. If both sides admit Hamilton paths, applying the theorem in both directions gives all scores from $`\min(c(A),c(B))+2`$ through the maximum. The lower threshold cannot be reduced uniformly in this theorem. For example, take $`A`$ to be a three-vertex path, $`B`$ independent and adjacent only to the middle vertex. Every leaf of the resulting star may be selected in every orientation.

This extension of the module argument concerns [Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25), [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878). Cinna Davis studied [unbalanced complete bipartite graphs](BIPARTITE.md), where the two parts are independent. Here both parts may have internal edges. We use the [Hamilton path theorem](HAMILTON.md) from [#3182](https://github.com/1337isnot1337/solved-conjectures/pull/3182), both assertions of the [path complement theorem](PATH-TOUCH.md) from [#3831](https://github.com/1337isnot1337/solved-conjectures/pull/3831), and the following consequence of the [module argument](MODULE.md).

**Selected sink lemma.** Suppose $`A`$ is traceable and $`Z\subseteq A`$ is nonempty. Add a vertex $`z`$ adjacent to exactly $`Z`$ in $`A`$. Let $`2\le d\le |A|`$. Suppose in every Hamilton order of $`A`$, the first $`d-1`$ vertices form a clique disjoint from $`Z`$. Then $`A+z`$ has an orientation of score $`d+1`$ in which $`z`$ is a sink belonging to a maximum general position set.

This is the prescribed sink result `apex_selected_sink` in [GPAlmost.lean](GPAlmost.lean) with $`s=d+1`$. In particular the orientation restricted to $`A`$ has score at most $`d+1`$, since walks between vertices of $`A`$ cannot use the sink.

## The boundary condition on B

Put $`b=c(B)`$ and $`\gamma=c(B\setminus C)`$. Define $`\alpha`$ to be the largest order of a subset $`T\subseteq B`$ admitting a transitive orientation with no arc from $`T\cap C`$ into $`T\setminus C`$. Thus

```math
\gamma\le\alpha\le b.
```

Orienting every edge between $`B\setminus C`$ and $`C`$ into $`C`$ bounds the score on $`B`$ by $`\alpha`$, since every selection in general position acquires a transitive orientation satisfying the boundary condition. Equality is possible with any witnessing $`T`$ selected. Keep its prescribed orientation, direct the boundary of $`T\setminus C`$ within $`B\setminus C`$ **into** $`T\setminus C`$, and direct the boundary of $`T\cap C`$ within $`C`$ **out of** $`T\cap C`$. Complete the remaining arcs arbitrarily, respecting $`B\setminus C\to C`$. A path leaving $`T`$ can only enter $`C\setminus T`$ and cannot return. This proves the claim. When $`\gamma=\alpha`$ the witness $`T`$ may be taken disjoint from $`C`$.

We record a useful composition. Suppose $`d\le c(A)`$, $`d\ge2`$ and $`t=\alpha+d`$.

* If $`\gamma=\alpha`$, give $`A`$ score $`d`$ by the Hamilton path theorem, orient $`B`$ as above with $`T\cap C=\varnothing`$ and direct all crossings into $`B`$. Selections on the two sides contribute at most $`d+\alpha`$. No selected vertex of $`A`$ can reach $`T`$, so the bound is attained.
* If $`\gamma\lt\alpha`$, suppose also that the selected sink lemma applies to $`d`$. Use the orientation of $`A`$ provided by that lemma and again use the orientation of $`B`$ just constructed, with all crossings into $`B`$. Selections involving any member of $`C`$ contain at most $`d`$ vertices of $`A`$, since every shortest route from $`A`$ to a target in $`C`$ enters $`B`$ directly at the target. Indeed the last vertex of $`A`$ has a direct arc to that target. Thus every such path is the corresponding shortest path to $`z`$, with the target substituted. Selections avoiding $`C`$ have size at most $`d+1+\gamma\le t`$. Finally, replace $`z`$ in the maximum set supplied by the lemma by all of $`T`$. No member of $`T\setminus C`$ is reachable from $`A`$. The same shortest-route description proves this new set is in general position, attaining $`t`$.

## End cliques

Suppose $`b+2\le t\le c(V)`$ is missing, and put $`k=t-b-1`$. Capacity is subadditive on a partition, so $`1\le k\lt |A|`$. We may assume $`Z,C`$ are nonempty. Otherwise orient $`B`$ optimally and give $`A`$ score $`t-b`$. We may also assume $`G`$ has no Hamilton path.

In every Hamilton order of $`A`$, its first $`k`$ vertices $`X`$ form a clique missing $`Z`$. Indeed the remaining path touches the component containing $`X`$ in $`X\cup B`$, a set of capacity at most $`k+b=t-1`$. If the component were noncomplete the path complement theorem would give score $`t`$. Thus it is complete. If $`X`$ meets $`Z`$, then the component contains $`C`$ and cannot contain any vertex of $`B\setminus C`$ because such a vertex misses $`X`$. It follows that $`C`$ is a clique complete to $`X`$ and anticomplete to $`B\setminus C`$. Thus $`A\cup C`$ has a Hamilton path, by putting $`C`$ first. There are no edges to the rest, where we take a maximum score. The remaining target $`t-\gamma`$ lies between two and $`c(A\cup C)`$ by subadditivity and $`\gamma\le b`$. This again gives score $`t`$.

If $`\alpha=b`$, take $`d=k+1=t-\alpha`$. The end cliques give the required hypothesis of the selected sink lemma. Also $`d\le c(A)`$ by subadditivity. The composition above yields score $`t`$, a contradiction.

Suppose now $`\alpha\lt b`$. Then $`B`$ contains an induced three-vertex path. Otherwise it is a union of complete components and ordering $`C`$ last in each component gives $`\alpha=b`$. We prove that the first **$`k+1`$** vertices always form a clique disjoint from $`Z`$. There are at least $`k+2`$ vertices in $`A`$, since the first and last $`k`$ avoid $`Z`$ and it is nonempty. Write $`e`$ for the vertex after $`X`$, $`J=X\cup B`$ and $`H=J\cup\{e\}`$. Now $`c(J)=b+k=t-1`$ by additivity on the two anticomplete parts.

If the component of $`e`$ in $`H`$ is noncomplete, two cases arise. When $`c(H)=t`$, the one-step assertion of [PATH-TOUCH](PATH-TOUCH.md#one-increase-in-capacity) applies with exterior the remaining path starting at $`e`$, since $`J`$ contains the induced three-vertex path in $`B`$. When $`c(H)\lt t`$, the next vertex after $`e`$ sees that noncomplete component and the interval assertion applies. These exhaust the possibilities as adding $`e`$ raises capacity by at most one. Hence that component is complete. Since it contains $`X`$ which is anticomplete to $`B`$, the vertex $`e`$ misses $`C`$ and $`X\cup\{e\}`$ is the desired clique.

If $`\alpha=b-1`$, use $`d=k+2=t-\alpha`$. The enlarged end cliques give the selected sink hypothesis. We also have $`d\le c(A)`$, since the initial $`k+1`$ clique together with any further vertex admits a transitive orientation. Put the further vertex first, then its non-neighbours and then its neighbours, ordering the clique linearly. Composition gives score $`t`$.

## Two or more lost vertices

We are left with $`\alpha\le b-2`$. Choose a Hamilton order of $`A`$. Split it as a prefix $`P`$ through its last contact in $`Z`$ and the remaining suffix $`K`$. By reversal, the last $`k+1`$ vertices are a clique disjoint from $`Z`$, so $`c(K)\ge k+1`$. Give $`K`$ score $`k+1`$ using the Hamilton path theorem. Give $`B`$ score $`b`$ without imposing any boundary condition within $`B`$. Direct the path $`P`$ forwards, its chords backwards, and all edges from $`P`$ to $`K\cup B`$ outwards.

The two anticomplete sides $`K,B`$ give score at least $`k+1+b=t`$. Each contributes at most its own score to any selection. The prefix is geodesic, so it contributes at most two. If any $`p\in P`$ is selected, the contribution from $`B`$ is at most $`\alpha`$. To see this, $`p`$ has finite distance $`j`$ along directed paths to the nearest contact in $`Z`$, since it reaches the final contact by following $`P`$. If two selected vertices $`c\in C`$ and $`y\in B\setminus C`$ had an arc $`c\to y`$, there would be a route of length $`j+2`$ from $`p`$ to $`y`$ via a nearest contact and $`c`$. Every route to $`y`$ must enter $`B`$ through $`C`$ after reaching a contact, so this route is shortest. This excludes the arc. Consequently the selected part of $`B`$ has the required transitive orientation and its order is at most $`\alpha`$. Thus the total is at most

```math
2+(k+1)+\alpha\le k+1+b=t.
```

This contradiction proves the theorem.

## A sharp example with traceable parts

Join a central vertex $`w`$ to each of three disjoint cliques $`K_6,K_2,K_2`$ by a single edge to one distinguished vertex in that clique. Take one of the edges $`K_2`$ as $`B`$ and the remaining vertices as $`A`$. Both sides are traceable and both contact sets are proper. At least two incident edges at $`w`$ agree in direction relative to $`w`$ in every orientation. Taking two vertices in each of those two arms yields a general position set, since there is no directed route between the arms and a path cannot leave an arm and return. On the other hand the graph has full capacity. Put $`w`$ first, and in each clique use a linear order ending at the distinguished vertex. This gives a transitive orientation. Since $`c(B)=2`$, the theorem proves that the spectrum is exactly $`[4,11]`$.

Every path omits at least two vertices, because it meets at most two arms. No nonempty proper module has a traceable complement. A module missing $`w`$ that meets two arms must contain each such arm in full, since no omitted vertex of one arm is adjacent to a member of the other. But $`w`$ is adjacent to some and not all of their vertices. A module in a single arm cannot contain that whole arm, again by adjacency at $`w`$. Its complement still has three arms at $`w`$. Finally, if a module contains $`w`$ and a vertex of one arm, both other distinguished vertices must belong to it, as must each of their neighbours. The first arm follows in the same way. The singleton module $`\{w\}`$ also has disconnected complement.

## Verification and scope

[GPSplitHigh.lean](GPSplitHigh.lean) proves `split_upper_band`. The proof uses the [projection formula](GPSplitScore.lean), [capacity comparison](GPSplitCapacity.lean) and [last contact](GPSplitTail.lean). The example is a written argument. See the [low scores](LOW-SPLIT.md) for two traceable parts and the [verification instructions](INTERVAL.md#lean-verification). Clear1nsight used OpenAI Codex for the proof, formalization and checks.
