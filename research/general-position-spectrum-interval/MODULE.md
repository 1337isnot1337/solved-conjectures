# A traceable graph outside a module

A **module** $`B`$ of a finite simple graph $`G`$ is a set whose vertices have identical neighbourhoods outside $`B`$. Thus, writing $`A=V(G)\setminus B`$, the edges between the parts are exactly those of a complete bipartite graph between $`B`$ and some set $`Z\subseteq A`$. Call the vertices of $`Z`$ **contacts**. We identify a vertex set with its induced graph. A graph is **traceable** if it has a Hamilton path.

A set is in **general position** in an orientation if each shortest directed path meets the set in at most two vertices. Equivalently, no shortest path between two members contains a third. Write $`g(D)`$ for the largest size of such a set in the orientation $`D`$, called its score. The spectrum is the set of scores over all orientations. Write $`c(H)`$ for the largest size of a set inducing a comparability graph in $`H`$. A comparability graph admits an orientation in which every directed two-edge path has a forward shortcut.

**Theorem.** Let $`A,B`$ be nonempty, let $`B`$ be a module, and suppose $`A`$ is traceable.

1. Every integer in $`[c(B)+2,c(G)]`$ occurs as a score of $`G`$.
2. If $`B`$ is also traceable, the spectrum of $`G`$ is an interval. For connected $`G`$, every integer in $`[3,c(G)]`$ occurs. For disconnected $`G`$ the spectrum is the sum of the two component spectra.

The first conclusion allows $`B`$ to be disconnected and imposes no condition on its own spectrum. The second conclusion does not characterize which connected nontraceable graphs also admit score two.

This is a partial result on [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25), [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878). We use their [maximum score theorem and path orientation](https://arxiv.org/html/2604.15909v1#S4), the [Hamilton path theorem](HAMILTON.md), and the [path complement theorem](PATH-TOUCH.md). The proof of the upper interval adapts the two cuts in the [one-vertex argument](ONE-VERTEX.md). The lower endpoint uses the [source observation](LEAF.md#the-lower-endpoint).

We recall that $`c(G)`$ is the maximum score. Any general position set induces a transitive orientation, since a directed two-edge path without a forward shortcut is shortest. Conversely a maximum transitively orientable subset can be directed transitively with all boundary edges pointing outwards. The subset is then in general position. By the Hamilton path theorem a traceable graph on at least two vertices has spectrum $`[2,c(G)]`$. A singleton has spectrum $`\{1\}`$.

If $`Z=\varnothing`$, scores and capacities add over the two parts. For the first assertion use score $`c(B)`$ in $`B`$ and every score from two through $`c(A)`$ in $`A`$. For the second use both component spectra. If $`G`$ is traceable use the Hamilton path theorem. We assume henceforth that $`Z\ne\varnothing`$ and $`G`$ is nontraceable.

## Projecting a uniformly directed cut

Form $`H`$ from $`A`$ by adding one new vertex $`z`$ with neighbours $`Z`$. For an orientation $`F`$ of $`H`$ let $`g_z(F)`$ denote the largest size of a general position set containing $`z`$. When $`z`$ is a source or sink, replace it by an orientation $`E`$ of $`B`$, directing each boundary edge as at $`z`$, to obtain an orientation $`D`$ of $`G`$. Then

```math
g(D)=\max\{g(F[A]),\ g_z(F)+g(E)-1\}. \tag{1}
```

Indeed a path cannot leave either part and return. If the boundary points into $`B`$, a shortest path from $`A`$ to a vertex of $`B`$ enters at the target itself, since the last vertex in $`A`$ points directly to the target. Such paths are exactly the shortest paths to $`z`$ with their last vertex replaced. The reverse statement holds when the boundary points into $`A`$. Thus a set meeting $`B`$ is in general position precisely when its part in $`B`$ is in general position in $`E`$ and its projection replacing that part by $`z`$ is in general position in $`F`$. This proves (1). For $`Z=A`$ this specializes to the [one-way join formula of Chandran et al., Lemma 2.15](https://arxiv.org/pdf/2604.15909v1#page=7).

## The upper interval

Suppose $`c(B)+2\le t\le c(G)`$ is missing. Put

```math
k=t-c(B)-1,\qquad s=k+2=t-c(B)+1.
```

Since $`c(G)\le |A|+c(B)`$, we have $`1\le k\lt |A|`$. In every Hamilton order of $`A`$ its last $`k`$ vertices $`X`$ form a clique disjoint from $`Z`$. To see this, let $`P`$ be the preceding path. Its complement has capacity at most $`|X|+c(B)=t-1`$. The last vertex of $`P`$ sees the component of the complement containing $`X`$. If this component were noncomplete, the [path complement theorem](PATH-TOUCH.md) would give score $`t`$. Thus it is complete. If $`X`$ met $`Z`$ the component would contain all of $`B`$, so $`B`$ would be complete and the Hamilton order would extend through $`B`$, a contradiction. The same conclusion at the beginning of the order follows by reversal.

The following consequence of (1) is the only missing-score hypothesis we shall use on $`H`$. For an orientation $`F`$ in which $`z`$ is a source or sink,

```math
g(F[A])\le s \quad\Longrightarrow\quad g_z(F)\ne s. \tag{2}
```

Indeed $`s\le t`$, and using $`g(E)=c(B)`$ in (1) would otherwise give score $`t`$. We do not assume that $`s`$ is absent from the ordinary spectrum of $`H`$.

### The two cuts in the projected graph

Use the notation of the [one-vertex proof](ONE-VERTEX.md). Write $`P=(p_0,\ldots,p_m=e)`$, choose any $`x\in X`$ adjacent to $`e`$ and set $`Y=X\setminus\{x\}`$. Let $`Q`$ be $`P`$ followed by $`x`$, whose index is $`N=m+1`$. Let $`q,r`$ be the first and last indices with $`p_i\in Z`$, allowing $`q=r`$. Thus $`1\le q\le r\le m`$.

Orient the path $`P`$ or $`Q`$ forwards, its chords backwards and every boundary edge in one direction, either out of the path or into it. The path is geodesic since each arc advances at most one position, and paths cannot leave and return. Orient the remaining clique by a linear order. In these cuts $`z`$ is always a sink or source.

* In a cut on $`P`$ we have $`g(F[A])\le k+2=s`$. Choose a vertex of $`P`$. In the outward cut order $`X`$ by nonincreasing first-entry distance from that vertex, with infinity allowed. A route entering $`X`$ elsewhere before reaching its target costs at least one extra step. Thus we may select our vertex, $`X`$ and $`z`$, giving $`s`$ selections. For the inward cut apply the construction in the reversed path order and then reverse all arcs, as in the [full selection argument](ONE-VERTEX.md#full-selection-before-extending-the-path). By (2), $`g_z(F)=s+1`$, using all $`X`$ and two vertices of $`P`$. Making a selected clique vertex a sink in the outward cut retains the other selections, including $`z`$. Indeed the old shortest paths between those selections avoided the changed vertex and survive, while any new path between them already existed. Thus (2) gives full selection again. The dual move works for the inward cut, so we can prescribe any clique order.
* In a cut on $`Q`$ we have $`g(F[A])\le |Y|+2=s-1`$. Hence by (2) every candidate set of size $`s`$ containing $`z`$ must fail general position.

These are exactly the two facts used in the distance arguments in [the outward cut](ONE-VERTEX.md#distances-forced-by-the-outward-cut) and [the inward cut](ONE-VERTEX.md#distances-forced-by-the-inward-cut). We detail their use to include both $`k=1`$ and the possibility of just one contact.

On $`Q`$ write $`d_i`$ for distance from $`x`$ to $`p_i`$, $`f_i`$ for distance from $`p_i`$ to the nearest contact, and $`D`$ for distance from $`x`$ to the nearest contact. Distances can initially be infinite.

In the outward cut on $`P`$ put $`x`$ first in $`X`$. From any selected $`p_v`$ each $`y\in Y`$ has a route of length at most $`N-v`$ entering the clique directly at $`y`$. Otherwise the route via $`e,x`$ would be shortest, or a shortest route would use another selected clique vertex. Change to the outward cut on $`Q`$ keeping the order on $`Y`$. After dropping $`x`$ the remaining $`s`$ selections must fail. A violating shortest path uses $`x`$, since all old shortest paths between retained vertices avoided it and survive, and only arcs at $`x`$ changed. It starts at a selected $`p_v`$ and ends at $`z`$. Indeed it cannot end at $`Y`$ by the short routes just proved, and only two retained vertices are on $`Q`$. Thus $`v\gt r`$, since otherwise the route via $`p_r`$ is shorter. The shortest distance from $`p_v`$ to $`z`$ is $`N-v+D+1`$.

For any $`i\le r`$ the routes via $`p_v`$ to $`Y`$ and via $`p_r`$ to $`z`$ avoid $`x`$ and cost at most $`N-i`$. Order $`Y`$ by nonincreasing first-entry distance from $`p_i`$. No shortest path from $`p_i`$ to $`Y`$ enters the clique at a different vertex from its target, and $`x`$ points to every member of $`Y`$. So selection of $`Y,z,p_i,x`$ can fail only on a shortest path from $`x`$ through $`p_i`$ to $`z`$. This gives

```math
d_i+f_i=D\lt\infty\qquad(0\le i\le r). \tag{3}
```

Furthermore every $`y\in Y`$ has a neighbour $`p_l`$ with $`l\gt r`$. If the short route from $`p_v`$ to $`y`$ entered from $`p_l`$ with $`l\le r`$, it could turn there towards $`z`$ in $`f_l+1\le D+1`$ more steps, beating $`N-v+D+1`$.

Call $`i\lt r`$ accessible if every $`y\in Y`$ can reach $`p_i`$ in at most $`d_i`$ steps in the inward cut on $`Q`$, staying on $`P`$ after leaving $`y`$. Write $`d_{\rm in}`$ for distances in this cut. For any accessible $`i`$,

```math
d_{\rm in}(z,p_i)=1+N-r+d_i . \tag{4}
```

Indeed order $`Y`$ by nondecreasing shortest lengths of the specified routes. Moving within $`Y`$ before taking such a route costs an extra step. A route through $`x`$ costs at least $`1+d_i`$. Consequently no shortest path from $`Y`$ to $`p_i`$ uses another member of $`Y`$ or $`x`$. Each vertex of $`Y`$ points directly to $`x`$, and the shortest route from $`z`$ to $`x`$ starts with $`p_r`$ and proceeds forwards. Thus selection of $`Y,z,p_i,x`$ must fail on a shortest path from $`z`$ via $`x`$ to $`p_i`$, proving (4). In particular no contact before $`r`$ is accessible.

Some $`a\lt r`$ is accessible. Start with the inward cut on $`P`$ with $`x`$ last in $`X`$. Reverse only $`x\to e`$ to give the inward cut on $`Q`$. Again the old full selection minus $`x`$ must fail, on a shortest path using $`e\to x`$. It cannot start in $`Y`$, which points directly to $`x`$, or in $`Q`$, which it cannot leave. Thus it starts at $`z`$, follows $`p_r,\ldots,p_m,x`$ and ends at a selected $`p_a`$ with $`a\lt r`$, since a shortest path cannot repeat a vertex. For each $`y\in Y`$ the route $`y,x,\ldots,p_a`$ using this suffix existed before the flip. Its length $`1+d_a`$ cannot have been shortest since $`x`$ was selected. Old shortest routes avoid all other selected vertices, proving accessibility.

### Excluding chords and rotating the path

A nearest contact from $`p_a`$ must be $`p_r`$. Indeed a shortest route of length $`f_a`$ to such a contact avoids $`x`$ by (3). Prepending the routes witnessing accessibility gives each $`y`$ access through $`P`$ to that contact in at most $`d_a+f_a=D`$ steps. By (3) every contact lies at distance $`D`$ from $`x`$. Hence a contact before $`r`$ would be accessible, contrary to (4). This proves $`d_a+r-a=D`$.

Put $`h=r+1-D`$, so $`d_a=1+a-h`$ and $`h\le a`$. If $`q\lt r`$ then $`q\le a`$ by the nearest contact property. The route from $`z`$ via $`p_q`$ to $`p_a`$ and (4) give $`1+a-q\ge1+N-r+d_a`$, whence $`h\gt q`$. If $`q=r`$ then (3) gives $`d_i=d_0+i`$ up to $`r`$. The first step after $`x`$ on the inward violating path goes to some $`p_j`$ with $`j\lt r`$, so $`1=d_j=d_0+j`$. Hence $`j=0`$, $`xp_0`$ is an edge and $`h=0`$.

Each $`y\in Y`$ sees a $`p_j`$ with $`h\le j\lt r`$. Indeed the first step of its route witnessing accessibility of $`a`$ must land at $`j\ge h`$ since only $`a-h`$ steps remain. If $`j\ge r`$, the route from $`z`$ via $`p_r,\ldots,p_j`$ could follow the same suffix to beat (4).

No $`p_l`$ with $`l\gt r`$ sees any $`p_j`$ with $`h\le j\lt r`$. For $`a\le j\lt r`$ we have $`D\le d_j+r-j\le d_a+r-a=D`$. Thus accessibility extends forwards and (4) gives $`d_{\rm in}(z,p_j)=1+N-r+1+j-h`$. For $`h\le j\lt a`$ the same expression is a lower bound, by continuing to $`p_a`$. A backward chord from $`p_l`$ would give a shorter path via $`p_r,\ldots,p_l`$.

Fix the prefix through $`p_r`$ and maximize $`D`$ over all continuations to a Hamilton order of $`A`$ and choices of $`x`$. This minimizes $`h`$. Every $`y\in Y`$ has a neighbour $`p_l`$ with $`l\gt r`$. If $`l\lt m`$, rotate to the Hamilton order

```math
p_0,\ldots,p_l,\quad y,\ldots,x,\quad p_m,\ldots,p_{l+1},
```

traversing all of $`X`$ in the middle. The new terminal clique has size $`k\ge2`$ since $`y\ne x`$. Take its first vertex as the new distinguished vertex. Then $`p_{l+1}`$ lies in the new $`Y`$ and must see a rank in $`[h',r-1]\subseteq[h,r-1]`$ by minimality of $`h`$. The prefix has not moved, contradicting the exclusion of those chords.

Consequently all of $`Y`$ sees $`e`$. If $`q\lt r`$, take each $`y\in Y`$ in turn as the distinguished vertex. By (3) the distance from $`y`$ to $`p_q`$ on $`P`$ followed by $`y`$ is $`D_y\le D=d_q`$. A shortest route does not revisit $`y`$, so it is available in the original inward cut, staying on $`P`$ after the first step. Thus $`q`$ is accessible, impossible. This includes the vacuous accessibility when $`Y`$ is empty.

If $`q=r`$ then $`p_0,\ldots,e,Y,x,p_0`$ in any order of $`Y`$ gives a spanning cycle of $`A`$ by $`xp_0`$ and adjacency at $`e`$. Opening the cycle at $`p_r`$ gives a Hamilton order of $`A`$ with a contact as endpoint, contradicting the disjointness of all end cliques from $`Z`$. This completes the upper interval.

## Joining the two traceable parts

Now let $`B`$ be traceable as well. For a singleton $`B`$ use the [one-vertex theorem](ONE-VERTEX.md). Otherwise choose Hamilton orders

```math
A=(a_0,\ldots,a_m),\qquad B=(b_0,\ldots,b_n),\qquad n\ge1.
```

No endpoint of any Hamilton order of $`A`$ can lie in $`Z`$, since it could then be joined to a Hamilton path on $`B`$. Let $`a_q`$ be the first contact, so $`0\lt q\lt m`$.

For any $`2\le u\le c(B)`$, orient $`B`$ with score $`u`$ by the Hamilton path theorem. Orient $`A`$ forwards with all chords backwards and direct the cut into $`B`$. The score is at most $`u+2`$. To attain equality, two contacts can be selected with a maximum set in $`B`$ since both have direct arcs to all of $`B`$.

If there is only one contact $`a_q`$, choose two other vertices of $`A`$ neither of which lies on a shortest path from the other to $`a_q`$. If some vertex cannot reach $`a_q`$, use it and $`a_{q-1}`$. Otherwise two vertices have equal distances to $`a_q`$, since all distances distinct would force a shortest path of length $`m`$ ending there, contrary to nontraceability of $`G`$. The chosen pair works with any maximum set in $`B`$ since every path from $`A`$ into $`B`$ crosses at $`a_q`$, and a shortest one enters at its target. This proves the range from four to $`c(B)+2`$.

## Obtaining three

We use the fact that, on at least three vertices, a score-two orientation with a source or sink forces a Hamilton path, as in the [leaf argument](LEAF.md#the-lower-endpoint). Indeed with a source, every triple containing it must lie on a shortest path starting there. All other vertices are reachable and have distinct distances from it. A farthest shortest path therefore spans the graph. The sink case follows by reversal.

Direct both orders forwards and their chords backwards. Point all boundary edges from $`A`$ into $`B`$ except

```math
b_n\to a_q .
```

Call this orientation $`D`$. Any excursion from $`A`$ through $`B`$ returns at $`a_q`$ after leaving at a contact of index at least $`q`$. Thus each forward subpath in $`A`$ is still uniquely shortest in its direction. Each forward subpath in $`B`$ also has this property, since leaving $`B`$ first requires reaching its final vertex $`b_n`$. We record two useful consequences.

* From any $`b_s`$, a path into $`A`$ starts along $`B`$ to $`b_n`$ and crosses to $`a_q`$ if it is shortest. In particular the shortest path to any $`a_j`$ with $`j\ge q`$ then proceeds forwards to $`a_j`$.
* For $`i\le q`$ a shortest route from $`a_i`$ to any $`b\in B`$ follows $`A`$ to $`a_q`$, then goes directly to $`b`$ if $`b\ne b_n`$, or via $`b_{n-1}`$ if $`b=b_n`$. The latter route costs two steps from $`a_q`$, and a later contact cannot do better.

It follows that $`g(D)\le3`$. Each side contributes at most two vertices. If two members of $`B`$ are selected, no $`a_j`$ with $`j\ge q`$ can be selected by the first observation. But two earlier vertices lie on a shortest path to either selected member of $`B`$ by the second observation.

Suppose $`g(D)=2`$, so every triple is collinear, meaning that some shortest path contains it. We shall turn an endpoint of $`A`$ into a source or sink while retaining the upper bound three. The preceding source argument then gives equality.

### Which endpoint to change

For brevity put $`L=a_0`$, $`R=a_m`$ and $`w=a_q`$. Write $`u\leadsto v\leadsto y`$ to mean some shortest path from $`u`$ to $`y`$ goes through $`v`$. Consider the alternatives

```math
\text{(I)}\quad w\leadsto R\leadsto L,
\qquad
\text{(II)}\quad R\leadsto L\leadsto b\quad\text{for every }b\in B .
```

At least one holds. For each $`b`$ consider the collinear triple $`L,R,b`$. Its possible orders are $`b,R,L`$, $`R,L,b`$ and $`R,b,L`$. The other orders are excluded by the two observations and the forward geodesic on $`A`$. The first order gives (I) since the path from $`b`$ leaves $`B`$ at $`w`$. The last order is impossible for $`b=b_0`$. A route passing through $`B`$ between vertices of $`A`$ exits via $`b_n\to w`$. Entering from $`w`$ repeats it, while any other contact can enter directly at $`b_n`$, bypassing $`b_0`$. So in the absence of (I) we have $`R\leadsto L\leadsto b_0`$. In particular $`d(R,L)\lt d(R,b_0)`$ in $`D`$. Every contact points to $`b_0`$, so first entry into $`B`$ shows $`d(R,b_0)\le d(R,b)`$ for every $`b`$. Hence $`R,b,L`$ is impossible for all $`b`$, yielding (II).

In case (I), no route $`R\leadsto L\leadsto b`$ is possible. Otherwise choose a shortest $`R`$ to $`L`$ segment and use the same one in both paths. The prefix from $`w`$ through $`R`$ uses all ranks from $`q`$ to $`m`$. The suffix from $`L`$ towards $`b`$ can be chosen through all ranks from zero to $`q`$ by the second observation. A shortest walk cannot repeat a vertex. Thus the segment from $`R`$ to $`L`$ has no internal vertex in $`A`$, nor can it pass through $`B`$ since it would return through $`w`$. The edge $`RL`$ would close a spanning cycle of $`A`$, which could be opened at $`w`$ and joined to $`B`$. This contradicts nontraceability. In fact in case (I) no shortest path from any vertex of $`A`$ to $`B`$ uses $`L`$ internally. For a starting index $`i\lt q`$ this follows from the forward route to the first contact. For $`i\ge q`$ the part from $`a_i`$ to $`L`$ could be replaced by the shortest route via $`R`$ supplied by (I), giving the excluded order $`R,L,b`$.

Dually, in the absence of (I), no shortest path from $`B`$ to any vertex of $`A`$ uses $`R`$ internally. The only possible target would be an $`a_i`$ with $`i\lt q`$. But (II) supplies a shortest segment from $`R`$ through $`L`$ to $`a_i`$ by using the forward route from $`L`$ to $`w`$ after $`R\leadsto L`$. Substitution into the path from $`B`$ would give (I).

### The endpoint move

In case (I) reverse $`L\to a_1`$ to make $`L`$ a sink. Otherwise reverse $`a_{m-1}\to R`$ to make $`R`$ a source. These are the only arcs that must be changed since the endpoints miss $`Z`$ and all chords point backwards. Write $`v`$ for the changed endpoint. Paths avoiding $`v`$ are unchanged, and shortest paths avoiding $`v`$ stay shortest because no new path between other vertices uses a source or sink.

The orientation on deleting $`v`$ has the same two forward orders and the same exceptional crossing arc, so the upper bound three still holds there. Consequently a general position set of four would contain $`v`$. It cannot contain three members of either remaining path. Nor can it contain two vertices of $`B`$.

* When $`L`$ is made a sink, $`w`$ still reaches $`L`$ by (I). A shortest path from the earlier selected vertex of $`B`$ through $`b_n,w`$ to $`L`$ contains both selected vertices of $`B`$.
* When $`R`$ is made a source, consider the triple formed by the two members of $`B`$ and the remaining selected vertex $`a_i\ne R`$. It was collinear in $`D`$. A shortest path between members of $`B`$ avoids $`R`$. Indeed any excursion from $`B`$ uses $`b_n\to w`$ and then goes directly from $`w`$ to its target, since a return to $`b_n`$ would repeat a vertex. A shortest path from $`B`$ to $`a_i`$ also avoids $`R`$ as just proved. If $`i\lt q`$ a shortest path from $`a_i`$ into $`B`$ containing both members of $`B`$ also avoids $`R`$, since it must travel forwards to $`w`$ and has at most two steps left after $`w`$, and $`R`$ misses $`B`$. For $`i\ge q`$ the forward route from the earlier member of $`B`$ to $`a_i`$ suffices. Thus the triple remains collinear.

We are left with $`v,b,a_i,a_j`$, where $`b\in B`$ and $`a_i,a_j`$ are distinct from $`v`$. Necessarily $`i\lt q\lt j`$ after relabelling, since two ranks at most $`q`$ lie on a shortest path to $`b`$ and two ranks at least $`q`$ lie on a shortest path from $`b`$. Those witnesses avoid $`v`$ and survive. The triple $`b,a_i,a_j`$ was collinear in $`D`$. Take an old shortest path with two of these vertices as endpoints and the third internal. It must have passed through $`v`$ internally, since a witness avoiding $`v`$ survives the change.

Suppose $`v=L`$. If the old shortest route $`w\leadsto R\leadsto L`$ is still shortest, prefix it by the shortest route from $`b`$ to $`w`$. This gives a shortest path through $`b,a_j,L`$. Otherwise a shorter route from $`w`$ to $`L`$ must use the new final arc $`a_1\to L`$. Its prefix was present before the change. Hence no old shortest path could pass through $`w,\ldots,L,a_1`$ in that order. On the old witnessing path for $`b,a_i,a_j`$, the vertex $`b`$ therefore cannot precede $`L`$, since that would require leaving $`B`$ via $`w`$ and leaving $`L`$ via $`a_1`$. Nor can $`b`$ follow $`L`$ by the exclusion of shortest paths from $`A`$ to $`B`$ using $`L`$ internally in case (I).

Suppose $`v=R`$. If the old shortest route $`R\leadsto L\leadsto b`$ via $`w`$ is still shortest, it contains $`R,a_i,b`$. Otherwise a shorter route from $`R`$ to $`b`$ must use the new first arc $`R\to a_{m-1}`$. Its suffix was present before the change. Hence no old shortest path could pass through $`a_{m-1},R,\ldots,b`$. On the old witnessing path, $`b`$ therefore cannot follow $`R`$, since $`R`$ had only one incoming arc. Nor can $`b`$ precede $`R`$ by the exclusion of shortest paths from $`B`$ into $`A`$ using $`R`$ internally in the absence of (I).

This excludes four in both cases. The changed orientation has score three, proving the interval theorem.

## Scope and examples

**Paths beyond the one-vertex case.** Take three disjoint paths of at least two vertices each and a further vertex $`w`$. Join $`w`$ to one endpoint of each of the first two paths and to every vertex of the third. The third path is a module and the vertices outside it form a path. A path in the graph can use at most two of the three components left by deleting $`w`$, so every path omits at least two vertices. Orient the first two paths together with $`w`$ as a bipartite graph with $`w`$ a sink. Orient the third path bipartitely and direct all its edges to $`w`$. The only directed two-edge paths end at $`w`$ from within the third path and have their shortcuts. Hence the graph has full capacity. It has a leaf, so the source observation excludes score two. Its spectrum is exactly the integers from three to its order.

**Sharp threshold for arbitrary modules.** Take $`A`$ to be a three-vertex path with centre $`w`$, and $`B`$ an independent set of $`h\ge1`$ vertices adjacent only to $`w`$. The result is a star with $`h+2`$ leaves. All leaves are in general position in every orientation, since none can be internal on a path. Orient one leaf towards $`w`$ and the others away from it. The whole graph is now excluded by a shortest two-edge path. Thus the minimum score is exactly $`h+2=c(B)+2`$. These stars also fall under the [caterpillar theorem of Chandran et al., Theorem 4.24](https://arxiv.org/pdf/2604.15909v1#page=22).

**When the endpoint move is needed.** Let $`A`$ be the path $`0,1,2,3,4,5`$ with chords $`02,25`$. Let $`B`$ be an edge and take $`Z=\{4\}`$. No Hamilton path of $`A`$ can end at $`4`$, since it would have to traverse the four-cycle $`2,3,4,5`$ from $`2`$ to its opposite vertex $`4`$. The sole contact therefore makes $`G`$ nontraceable. In the orientation $`D`$ used for score three, the graph consists of a directed triangle at $`2`$, a directed four-cycle through $`2,4`$ and a directed triangle at $`4`$. Every triple lies on a shortest path. Within any one cycle the vertices occur on a shortest directed arc. From an outer triangle to another cycle, use the articulation vertex and continue along the directed cycle, covering any two prescribed vertices of that cycle. Two prescribed vertices of an outer triangle can likewise be covered on the way to its articulation vertex. For one vertex in each cycle, choose the direction between the outer vertices so that the intervening arc between $`2`$ and $`4`$ contains the prescribed vertex of the four-cycle. All these paths are shortest, since a detour off a cycle can only return through the same articulation vertex. Thus $`D`$ has score two. Here $`4\leadsto5\leadsto0`$ gives (I). Reversing the order of $`A`$ gives (II) instead.

The proof uses the module hypothesis on the crossing edges. It does not settle the interval question for two arbitrary disjoint paths covering the vertices.

## Lean verification

[GPModule.lean](GPModule.lean) proves `module_upper_band`, `traceable_module_band` and `traceable_module_interval`. [GPModuleGlue.lean](GPModuleGlue.lean) checks the projection formula. The [one-vertex lemma](GPAlmost.lean) `apex_selected_sink` keeps the omitted vertex as a sink in a maximum set under the initial clique hypothesis. This allows the cut to lift to the whole module while controlling the score.

For the low scores, the [proof in Lean](GPModuleMiddle.lean) uses the following observation. Compress the module to a sink and orient the traceable exterior with score two. If no two exterior vertices can join the sink, the resulting orientation has score at most two. Since the sink has a neighbour, a spanning path must end there. Deleting the sink gives a Hamilton path ending at a contact. Appending any Hamilton order of the module contradicts nontraceability. Thus a compatible pair exists.

The [seven-vertex example](GPModuleExample.lean) takes the path $`0,1,2,3,4`$ and adds the edge $`56`$, with $`2`$ the only exterior neighbour of either new vertex. Lean proves the path bound of five and the exact spectrum $`[3,7]\cap\mathbb Z`$. The other examples above are written arguments.

See the [replay instructions](INTERVAL.md#lean-verification). Clear1nsight used OpenAI Codex for the proof, formalization and checks.
