# A clique after deleting two vertices

**Theorem.** Let $`G`$ be finite, simple and traceable. Suppose there are distinct vertices $`p,q`$ and a nonempty clique $`X`$ disjoint from them, with no edges from $`X`$ to $`V(G)\setminus(X\cup\{p,q\})`$. Then its orientation general position spectrum is exactly $`[2,c(G)]\cap\mathbb Z`$.

Each vertex of $`X`$ may meet either, both or neither of $`p,q`$. We do not prescribe the edge $`pq`$. This extends the [case of two common outside neighbours](CLIQUE-EAR.md) in [#3056](https://github.com/1337isnot1337/solved-conjectures/pull/3056). Together with the [path case](PATH-COMPONENT.md), it also covers every separated set of order at most three. These are special cases of [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878), [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25).

As in the [degree-two proof](DEGREE-TWO.md), $`c(R)`$ is the largest order of a transitively orientable subset of $`R`$. A general position set induces a transitive orientation. We use the selected-sink [argument](BRIDGE.md). Starting with score at least a missing target $`t`$, making any vertex of a maximum set a sink preserves a score above $`t`$. We may therefore impose any order on the selected edges of a designated set by maximizing the order weight, provided such moves inside the set preserve the required constraints. For a set containing an induced three-vertex path, some order excludes every forward transitive subset of maximum capacity.

## The Hamilton path

Assume a score $`t`$ is missing. Then $`5\le t<c(G)`$. By [the small component theorem](GPTwinSmall.lean) we may take $`m=|X|\ge3`$. Put

```math
U=V(G)\setminus X,\qquad W=U\setminus\{p,q\},\qquad u=c(U),\qquad w=c(W).
```

If $`W`$ is empty, the [clique-plus-two](GPPairClique.lean) and [comparability](COMPARABILITY.md) theorems finish. Otherwise deleting $`p,q`$ disconnects the graph. We may assume that $`G`$ has no [cut vertex](CUT-VERTEX.md), and neither $`p`$ nor $`q`$ can be a [Hamilton path endpoint](ENDPOINT-CUT.md).

Each of $`p,q`$ meets $`X`$, since otherwise deleting the other separates $`X`$ from $`W`$. They have distinct representatives in $`X`$, since a unique common representative as their only neighbour there would be a cut vertex. Hence $`p,q`$ can be joined by a path with interior exactly $`X`$. By the [separated segment theorem](SEPARATED-MIDDLE.md), there is a Hamilton order $`L,X,R`$ with $`p`$ last on $`L`$ and $`q`$ first on $`R`$, and $`t>u`$.

Both exterior parts have at least two vertices. The [exterior argument](PATH-COMPONENT.md#the-exterior) gives an induced three-vertex path in $`U`$. In particular $`t\le c(G)-2`$ by the [penultimate score theorem](BRIDGE.md#one-below-the-maximum).

## A tournament prescribing a loss

Let $`D,N`$ be a partition of an $`m`$-clique into two nonempty sets. For $`3\le s\le m`$, there is a tournament of score $`s`$ on this clique such that **every largest general position set contains a forward arc from $`D`$ to $`N`$**.

For $`s\ge4`$ take $`d\in D`$ as a source and $`a\in N`$ as a sink. Orient the remaining clique to have score $`s-2`$ by the [complete graph theorem](GPJoins.lean). A largest set contains both extreme vertices since either can always be added.

For $`s=3`$ and $`m=3`$ order $`D`$ before $`N`$. For $`m=4`$, if $`|D|\le2`$ take $`d\in D`$ as a source and use a directed cycle on the other three vertices. Every largest set contains $`d`$ and two cycle vertices, at least one in $`N`$. If $`|D|=3`$ use the sole vertex of $`N`$ as a sink instead.

For $`s=3`$ and $`m\ge5`$ order the vertices $`1,\ldots,m`$ with $`1\in D`$, $`2\in N`$. Direct consecutive edges forward, direct $`1\to3`$ and direct every other edge backward. Both

```math
1,3,4,\ldots,m\qquad\text{and}\qquad 2,3,4,\ldots,m
```

are geodesics. Give vertices $`1,2`$ rank zero and vertex $`i\ge3`$ rank $`i-2`$. Every arc increases rank by at most one. Thus a general position set has size at most three, and equality requires both $`1,2`$. The triple $`1,2,5`$ works. The distances from $`1,2`$ to $`5`$ are both three, the distance from $`2`$ to $`1`$ is three, and the remaining three distances are one. There is no equality of one distance with the sum via the third vertex.

In particular if a new vertex $`p`$ is adjacent precisely to $`N`$ within the clique and all those edges point into $`p`$, selecting $`p`$ forces the loss of at least one clique vertex from any maximum of this size. Indeed $`d\to a\to p`$ is geodesic whenever $`d\in D`$, $`a\in N`$, $`d\to a`$. We use this when no path can leave the clique and return, so any general position set restricts to one in the clique.

## Scores above the exterior capacity

We have $`w\le u\le w+2`$ and $`c(G)\le u+m`$. We will start with all edges from $`W`$ and $`X`$ into $`\{p,q\}`$, directing $`pq`$ arbitrarily if present. The sets $`W`$ and $`X`$ have no edges between them. Their internal scores add to a lower bound on the total, since a path starting in either cannot leave and return or reach the other.

**If $`w\ge u-1`$**, use score $`w`$ on $`W`$ and score $`s=t-u+1`$ on $`X`$. Here $`2\le s\le m`$, by $`t\le c(G)-2\le u+m-2`$, and $`w+s\ge t`$. Force on $`U`$ an order excluding all forward transitive subsets of size $`u`$. The orientation of $`X`$ is preserved. All its boundary edges already point outward, so making any outside vertex a sink leaves them unchanged. Consequently a maximum set has at most $`u-1`$ vertices in $`U`$ and at most $`s`$ in $`X`$, contradicting a score above $`t`$.

**Suppose $`w=u-2`$.** Now $`s=t-w`$ lies between three and $`m`$. At least one of $`p,q`$, say $`p`$, meets $`X`$ without being complete to it, by the [earlier clique theorem](CLIQUE-EAR.md) and the contacts above. Use score $`w`$ on $`W`$ and the preceding tournament on $`X`$ for the partition into non-neighbours and neighbours of $`p`$. This gives initial score at least $`t`$.

If $`W`$ contains an induced three-vertex path, force an order on $`W`$ excluding all its maximum transitive subsets. Again the tournament on $`X`$ and its outward boundary are preserved. A maximum set uses at most $`s+1`$ vertices of $`X+p+q`$, since selecting $`p`$ costs at least one vertex in $`X`$ by the tournament construction. Thus after forcing the score is at most $`(w-1)+(s+1)=t`$, impossible.

**If $`W`$ has no induced three-vertex path**, it consists of the two anticomplete cliques $`L-p`$ and $`R-q`$. Indeed both are connected, and if they belonged to a single complete component then the Hamilton path endpoints would be adjacent. There are exactly three clique components after deleting $`p,q`$. Each attachment meets each component by the cut-vertex theorem. Each component has at least one attachment missing a vertex there, or the earlier clique theorem applies to that component.

If one attachment, say $`p`$, sees every vertex of all three components, $`G`$ is comparability. In each clique order the neighbours of $`q`$ first, and make $`q`$ a sink. If $`pq`$ is present make $`p`$ a source, and if absent make it a sink. In both cases this is transitive, settling the spectrum.

Otherwise we can choose two distinct components $`K_p,K_q`$ on which $`p,q`$ respectively have both a neighbour and a non-neighbour. Indeed each has a nonempty set of choices and their union contains all three components. Choose the orientations anew. On $`L-p`$ and $`R-q`$ use transitive tournaments, placing a non-neighbour before a neighbour of the designated attachment if any. On $`X`$ use a score-$`s`$ tournament, applying the prescribed-loss construction for its designated attachment if any. Again direct every component into $`\{p,q\}`$. The three component scores sum to $`w+s=t`$ and are simultaneously attainable. Selecting either attachment costs at least one vertex in its designated component. These costs add when both are selected. This gives score exactly $`t`$.

## Three vertices

The clique and [path](PATH-COMPONENT.md) results imply the full spectrum for any nonempty $`X`$ of order at most three whose edges to the rest of the graph end at $`p,q`$. The [smaller orders](GPTwinSmall.lean) are known. If a vertex is isolated in $`G[X]`$, apply the singleton case to it. Otherwise a three-vertex graph is either complete or an induced path.

## Lean verification

[GPComponentClique.lean](GPComponentClique.lean) proves `traceable_clique_component_spectrum` and `traceable_clique_component_interval`. It uses [placement of the clique](GPComponentCliquePath.lean), [tournaments](GPComponentTournament.lean) including the [score-three case](GPComponentThree.lean), and [forcing outside](GPComponentForce.lean). The [decomposition](GPComponentSplit.lean) and [orientation of the three cliques](GPComponentTriple.lean) give the last case.

[GPComponentSmall.lean](GPComponentSmall.lean) proves `traceable_three_cut_spectrum` and `traceable_three_cut_interval`. It allows disconnected $`G[X]`$. Clear1nsight used OpenAI Codex for the proofs and formalization. The [verification script](verify_interval.sh) checks these statements and replays all modules.
