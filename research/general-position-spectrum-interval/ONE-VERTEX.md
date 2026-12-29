# A path missing one vertex

Let $`G`$ be a finite simple graph. A vertex set is in **general position** in an orientation if every shortest directed path meets it in at most two vertices. Equivalently, a shortest path between two members cannot contain a third, since subpaths of shortest paths are shortest. The **score** of an orientation is its largest size of a general position set. The **spectrum** is the set of scores over all orientations.

Write $`c(H)`$ for the maximum number of vertices of $`H`$ inducing a comparability graph, one admitting an orientation in which every directed two-edge path has a forward shortcut. We identify a vertex set with its induced graph. A graph with a Hamilton path is called traceable.

**Theorem.** If $`G-z`$ has a Hamilton path and $`z`$ has at least two neighbours in $`G`$, every integer from three through $`c(G)`$ is a score of $`G`$.

**Corollary.** If a path covers all but one vertex of $`G`$, its spectrum is an interval. Every integer from three through $`c(G)`$ occurs.

This extends the [Hamilton path result](HAMILTON.md) for [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25), [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878). The maximum score $`c(G)`$ and the geodesic orientation of a Hamilton path are [Theorem 4.4 and Lemma 4.9 of the same paper](https://arxiv.org/html/2604.15909v1#S4). We use the [path complement theorem](PATH-TOUCH.md) and adapt the two opposite cuts in the [leaf case](LEAF.md). For connected graphs of order $`n\ge3`$ containing a path of length at least $`n-2`$, their [Corollary 4.10](https://arxiv.org/pdf/2604.15909v1#page=19) shows that the minimum and maximum differ. The argument here realizes every intervening score and builds on [#3182](https://github.com/1337isnot1337/solved-conjectures/pull/3182). Our interval theorem leaves open which graphs in this class attain two in general.

## The reduction to a clique

Write $`A=G-z`$. Orient a Hamilton path of $`A`$ forwards, all its chords backwards and all edges at $`z`$ towards $`z`$. The path is geodesic since no arc advances more than one position and no path can leave $`A`$ and return. At most two vertices of $`A`$ can be selected. We can select $`z`$ and two of its neighbours. Both neighbours point directly to $`z`$, and $`z`$ is a sink. This proves the theorem for three.

Suppose some $`4\le t\le c(G)`$ is missing. Put $`k=t-2\ge2`$. The [Hamilton path result](HAMILTON.md) implies $`G`$ is not traceable. Thus $`z`$ misses both endpoints of every Hamilton order of $`A`$. For any such order let $`X`$ be its last $`k`$ vertices and $`P`$ its nonempty preceding path. The complement of $`P`$ has only $`t-1`$ vertices, hence capacity less than $`t`$. The last vertex of $`P`$ meets the component of this complement containing $`X`$. If that component were noncomplete, the [path complement theorem](PATH-TOUCH.md) would give score $`t`$. Thus $`X`$ is a clique, and it misses $`z`$ since the last vertex misses $`z`$.

Write $`P=(p_0,\ldots,p_m=e)`$, choose any $`x\in X`$ adjacent to $`e`$, and put $`Y=X\setminus\{x\}`$. Let $`Q`$ be $`P`$ followed by $`x`$, with $`N=m+1`$ the index of $`x`$. Put

```math
Z=\{i:p_i z\in E(G)\},\qquad q=\min Z,\qquad r=\max Z .
```

All neighbours of $`z`$ occur on $`P`$, so $`1\le q\lt r\le m`$.

On either $`P`$ or $`Q`$ direct the path forwards, all chords backwards. Call a cut **outward** when every boundary edge points from the path to its complement, and **inward** for the opposite direction. In both cases the path is geodesic. All forward subpaths are the unique shortest paths between their ends in that direction, since only path edges advance one position. The complement consists of a clique and the isolated vertex $`z`$. We direct the edges of the clique from earlier to later in a linear order.

## Full selection before extending the path

For either cut on $`P`$ and every prescribed order on $`X`$, the score is exactly $`t+1`$. Every maximum general position set selects $`X,z`$ and two vertices of $`P`$.

Indeed the score is at most $`|X|+1+2=t+1`$. For the outward cut, fix a vertex $`b`$ of $`P`$ and order $`X`$ by nonincreasing first-entry distance from $`b`$. This is the minimum length of a directed path from $`b`$ first entering $`X`$ at the specified vertex, with infinity allowed. Any route to a vertex of $`X`$ first entering the clique elsewhere is strictly longer than a direct entry, since it moves forward in the order and uses at least one further edge. Thus $`X,z,b`$ are in general position. This gives score at least $`t`$ and so exactly $`t+1`$. For the inward cut use the same argument with all directions reversed, reversing the orientation of the path as well for this construction and then reversing back.

From score $`t+1`$ make any vertex of $`X`$ a sink in the outward cut. That vertex was selected. Old shortest paths between retained vertices of the selection avoided it and survive. Every new path between retained vertices avoids the sink and was present before. Thus at least $`t`$ vertices remain in general position, and the score must again be $`t+1`$. Moving the vertices to the end in the desired order gives any prescribed order. For the inward cut use the dual move making each vertex a source.

## Distances forced by the outward cut

Distances $`d`$ in this section are measured just on the oriented path $`Q`$ including its backward chords. Allow infinity for unreachable vertices. Put

```math
d_i=d(x,p_i),\qquad f_i=\min_{j\in Z} d(p_i,p_j),\qquad D=\min_{j\in Z} d_j .
```

We shall show

```math
r\lt m,\qquad d_i+f_i=D\lt\infty\quad(0\le i\le r),\qquad
\text{every }y\in Y\text{ sees some }p_l\text{ with }r\lt l\le m. \tag{1}
```

In particular $`d_j=D`$ for every $`j\in Z`$.

Begin with full selection on $`P`$ in the outward cut, putting $`x`$ first in $`X`$. For each selected $`p_i`$ and each $`y\in Y`$ the forward route from $`p_i`$ through $`e,x`$ to $`y`$ has length $`N-i+1`$ and cannot be shortest since $`x`$ is selected. Thus $`p_i`$ reaches $`y`$ in at most $`N-i`$ steps with all preceding vertices in $`P`$, since every other clique vertex is also selected.

Change to the outward cut on $`Q`$, keeping the order on $`Y`$. Only arcs incident to $`x`$ can change. The score is now at most $`|Y|+1+2=t`$. As $`t`$ is missing, the old selection with $`x`$ removed fails general position. A violating shortest path must use $`x`$ internally. Otherwise the path was present before and was already shortest, since the old shortest paths between retained vertices avoided $`x`$ and survive.

This violating path starts at a selected path vertex, say $`p_v`$, since $`Y`$ and $`z`$ cannot be left. It cannot end in $`P`$ since then it stays in $`Q`$ which has just two retained vertices. Its length is at least $`N-v+1`$. It cannot end in $`Y`$ since each vertex there has a route from $`p_v`$ of length at most $`N-v`$, surviving from the old cut. Thus it ends at $`z`$. Necessarily $`r\lt v\le m`$ since otherwise the route via $`p_r`$ is shorter. Its prefix up to $`x`$ follows $`Q`$. Consequently $`D`$ is finite and in the new cut the distance from $`p_v`$ to $`z`$ is

```math
N-v+D+1. \tag{2}
```

Now fix any $`i\le r`$. Routes through $`p_v`$ into $`Y`$ and through $`p_r`$ to $`z`$ all have length at most $`N-i`$, so a shortest path to any of these vertices from $`p_i`$ avoids $`x`$. Order $`Y`$ by nonincreasing first-entry distance from $`p_i`$ in the outward cut on $`Q`$. Consider the $`t`$ vertices $`Y,z,p_i,x`$. No shortest path from $`p_i`$ to $`Y`$ uses another member of $`Y`$, by the order. The vertex $`x`$ points directly to all of $`Y`$. Thus the only possible violation is a shortest path from $`x`$ through $`p_i`$ to $`z`$. Such a path must exist, since the score is at most $`t`$ and $`t`$ is missing. This gives $`d_i+f_i=D`$.

Finally the old short route from $`p_v`$ into each $`y\in Y`$ enters from a neighbour $`p_l`$. If $`l\le r`$, we could follow that route up to $`p_l`$ in at most $`N-v-1`$ steps and then reach $`z`$ in $`f_l+1\le D+1`$ steps, contradicting (2). This proves (1).

## Distances forced by the inward cut

Now direct the boundary of $`Q`$ from $`Y`$ and $`z`$ into $`Q`$. Write $`d_{\mathrm{in}}`$ for distances in this orientation. No directed path from $`z`$ can reach $`Y`$, so its distances into $`Q`$ are independent of the order on $`Y`$. Say $`i\lt r`$ is **accessible** if each $`y\in Y`$ can reach $`p_i`$ in at most $`d_i`$ steps with all vertices after $`y`$ in $`P`$. Every accessible $`i`$ satisfies

```math
d_{\mathrm{in}}(z,p_i)=1+N-r+d_i. \tag{3}
```

Indeed order $`Y`$ by nondecreasing shortest lengths of these routes to $`p_i`$. No shortest route from $`Y`$ to $`p_i`$ uses another member of $`Y`$ or $`x`$. To see this, leaving $`Y`$ at a vertex $`y`$ and going via $`x`$ costs at least $`1+d_i`$ from $`y`$, while the specified route costs at most $`d_i`$. Visiting earlier clique vertices before $`y`$ only increases the length compared with the available route from the starting vertex. Every vertex of $`Y`$ points directly to $`x`$. The shortest path from $`z`$ to $`x`$ goes through $`p_r,\ldots,p_m`$, avoiding $`p_i`$. Therefore the sole possible obstruction to selecting $`Y,z,p_i,x`$ is a shortest path from $`z`$ to $`p_i`$ through $`x`$. Such a path must exist, proving (3). In particular **no contact strictly before** $`r`$ **is accessible**, since it receives an edge from $`z`$.

**Some index $`a\lt r`$ is accessible.** Use full selection on $`P`$ with the inward cut and $`x`$ last in $`X`$. Reverse only $`x\to e`$ to obtain the inward cut on $`Q`$. Again the old selection minus $`x`$ fails general position by the new upper bound $`t`$. A violating shortest path between retained vertices must use $`e\to x`$, since old shortest paths between these vertices avoided $`x`$ and survived.

It cannot start in $`Y`$, whose vertices already point to $`x`$. It cannot start in $`Q`$, which it cannot leave and which contains only two retained vertices. Hence it starts at $`z`$ and follows $`p_r,\ldots,p_m,x`$, since that is the unique shortest route to $`x`$. Its endpoint is some $`p_a`$ with $`a\lt r`$, as a shortest path cannot repeat a vertex. For any $`y\in Y`$, the route $`y,x,\ldots,p_a`$ using the suffix of this shortest path existed before the flip and had length $`1+d_a`$. It could not have been shortest, since $`x`$ was selected. An old shortest route therefore has length at most $`d_a`$ and avoids every other selected vertex. In particular all vertices after $`y`$ on that route are in $`P`$. This proves accessibility.

**The nearest contact from $`p_a`$ is $`p_r`$.** To see this, let $`l\in Z`$ attain $`f_a`$. A shortest route from $`p_a`$ to $`p_l`$ in $`Q`$ avoids $`x`$, since going via $`x`$ would cost strictly more than $`D\ge f_a`$. Append that route to each of the routes witnessing accessibility of $`a`$, erasing any closed subwalks. All vertices of $`Y`$ can reach $`p_l`$ through $`P`$ in at most $`d_a+f_a=D=d_l`$ steps, by (1). If $`l\lt r`$ this gives an accessible contact before $`r`$, contradicting (3). Thus $`l=r`$ and

```math
d_a+r-a=D. \tag{4}
```

## A restriction on chords at the last contact

Set $`h=r+1-D`$. We claim

* each $`y\in Y`$ has a neighbour $`p_j`$ with $`h\le j\lt r`$, and
* no $`p_l`$ with $`r\lt l\le m`$ has a neighbour $`p_j`$ with $`h\le j\lt r`$.

By (4), $`d_a=1+a-h`$, so $`h\le a`$. We have $`q\le a`$, since otherwise $`p_q`$ would be closer to $`p_a`$ along the forward path than $`p_r`$ is. By (3), the route from $`z`$ through $`p_q`$ to $`p_a`$ gives $`1+N-r+d_a\le 1+a-q`$. Thus $`h\gt q`$.

For $`a\le i\lt r`$ the forward path from $`p_a`$ to $`p_r`$ and (4) give

```math
D\le d_i+r-i\le d_a+r-a=D.
```

Hence $`d_i=d_a+i-a`$. Extending the witnessing routes for $`a`$ along this forward path gives accessibility of every such $`i`$. For $`h\le i\le a`$, any route from $`z`$ to $`p_i`$ can continue to $`p_a`$ in $`a-i`$ steps. Applying (3) in the two ranges yields

```math
d_{\mathrm{in}}(z,p_i)\ge 1+N-r+1+i-h\qquad(h\le i\lt r). \tag{5}
```

A chord from $`p_l`$ with $`r\lt l\le m`$ to such a $`p_i`$ would give a route from $`z`$ through $`p_r,\ldots,p_l`$ of length $`1+l-r+1`$, strictly shorter than (5). This proves the second claim.

For the first, take the route from $`y`$ witnessing accessibility of $`a`$ and let its first step be to $`p_j`$. At most $`d_a-1=a-h`$ steps remain, so $`j\ge h`$ by the forward rank bound. If $`j\ge r`$, we can go from $`z`$ through $`p_r,\ldots,p_j`$ and follow the same suffix to $`p_a`$ in at most $`1+j-r+d_a-1`$ steps. This contradicts (3) at $`a`$. Thus $`j\lt r`$.

## Rotating the path

Keep the prefix $`p_0,\ldots,p_r`$ fixed. Among all Hamilton orders of $`A`$ continuing that prefix, and all choices of $`x`$ adjacent to the corresponding $`e`$ in the last clique, choose one maximizing $`D`$. This minimizes $`h=r+1-D`$, since the prefix contains every contact of $`z`$.

By (1), each $`y\in Y`$ sees some $`p_l`$ with $`r\lt l\le m`$. If $`l\lt m`$, the following is another Hamilton order continuing the same prefix.

```math
p_0,\ldots,p_l,\quad y,\ldots,x,\quad p_m,p_{m-1},\ldots,p_{l+1}
```

Here the middle part traverses all of $`X`$, with distinct ends $`y,x`$. The new last vertex $`p_{l+1}`$ belongs to the new last clique. It may be taken as a member of the new $`Y`$, by choosing the first vertex of the new last clique as the new $`x`$, since $`k\ge2`$. The first claim above gives a neighbour of $`p_{l+1}`$ at a rank in $`[h',r-1]`$ for the new $`h'`$. This interval lies in $`[h,r-1]`$ by minimality, and the vertices there have not moved. The second claim for the original order forbids that edge.

Thus every $`y\in Y`$ is adjacent to $`e`$. Keeping the maximizing order fixed, we can use each $`y`$ in place of $`x`$. By (1) for this choice the distance from $`y`$ to $`p_q`$ on $`P`$ followed by $`y`$ is $`D_y\le D=d_q`$, by maximality. A shortest route never revisits $`y`$, so all vertices after $`y`$ belong to $`P`$. The route is available in the inward cut on the original $`Q`$, since $`y`$ points into $`P`$ and the directions within $`P`$ are unchanged. This proves accessibility of $`q`$. Since $`q\lt r`$ is a contact, we have our final contradiction.

## The corollary

If the omitted vertex has degree one, the [leaf theorem](LEAF.md) gives the same range. If it is isolated, every orientation score on $`A`$ increases by exactly one on adding $`z`$. Indeed no path between components exists, so a maximum set on $`A`$ can always include $`z`$. The capacity increases by one as well. The [Hamilton path result](HAMILTON.md) now gives the claim, including the case when $`A`$ has just one vertex. Finally every pair is in general position and no score exceeds $`c(G)`$. The only additional possible score is two, so there is no gap in the spectrum.

## Lean verification

[GPAlmost.lean](GPAlmost.lean) proves `Rank.omitted_vertex_band` and `Rank.omitted_vertex_interval` for any vertex whose deletion leaves a graph with a Hamilton path. It combines the [isolated case](GPAlmostIsolated.lean), the [leaf case](GPApexLeaf.lean) and the [maximum distance argument](GPAlmostFinish.lean).

The [common extension](GPAlmostCore.lean), [failure of the old selection](GPAlmostFailure.lean) and [first-entry argument](GPAlmostEntry.lean) apply to both directions by reversing all arcs for the inward cut. The [outward](GPAlmostOut.lean) and [inward](GPAlmostIn.lean) conclusions give the [chord restriction](GPAlmostAlgebra.lean) needed for the [rotation](GPAlmostRotate.lean). The formal proof also permits $`t=3`$ in this argument. If $`Y`$ is empty, accessibility of $`q`$ is automatic and the rotation is unnecessary.

Run the [combined verification](INTERVAL.md#lean-verification). Clear1nsight used OpenAI Codex to develop and review the proof and its formalization.
