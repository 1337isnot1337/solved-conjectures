# A cut vertex after deleting a Hamilton path endpoint

**Theorem.** Let $`G`$ be a finite simple graph having a Hamilton path with endpoint $`q`$. If $`G-q`$ has a cut vertex $`p`$, then the general position spectrum over orientations of $`G`$ is the integer interval $`[2,c(G)]`$. The vertices $`p,q`$ may be nonadjacent.

**Corollary.** Every Hamiltonian graph with a separating pair has this spectrum. Break a Hamilton cycle at an edge incident to one member $`q`$ of the pair, making $`q`$ an endpoint of a Hamilton path. The other member becomes a cut vertex on deleting $`q`$.

In particular this applies to every Hamiltonian graph with a vertex of degree two. At order at least four, deleting its two neighbours leaves that vertex isolated and at least one other vertex. A triangle is covered by the [comparability theorem](COMPARABILITY.md). A [separate argument](DEGREE-TWO.md) proves the same conclusion for a vertex of degree two with a Hamilton path alone.

This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878). As in [Chandran et al., Theorem 4.4 and Lemma 4.9](https://arxiv.org/html/2604.15909v1#S4), a Hamilton path gives score two and the maximum score is the maximum induced comparability order $`c(G)`$. Write $`c(S)=c(G[S])`$. We use the [transfer lemma](CONSECUTIVE-PAIR.md#a-transfer-from-one-side) and its notation for general position sets, scores and extensions.

## The two remaining path segments

Read the Hamilton path in the order $`q,L,p,W`$. The segments $`L,W`$ must both be nonempty, and an edge between them would reconnect $`G-\{p,q\}`$. If $`q`$ has no neighbour in $`W`$, then $`p`$ is a [cut vertex](CUT-VERTEX.md) of $`G`$. Hence we may suppose that both $`p`$ and $`q`$ have neighbours in both segments. In particular the transfer lemma applies with the path $`L,p`$, since $`q`$ meets the first vertex of $`L`$. It also applies with $`W`$ read in reverse toward $`p`$.

Since $`c(G)\le c(L)+c(W)+2`$ and the [top two scores](BRIDGE.md#one-below-the-maximum) occur, it suffices to attain every score through $`c(L)+c(W)`$.

**One side is a clique.** If $`W`$ is a clique of order $`k`$, the terminal segment $`p,W`$ is a clique plus one vertex. The [comparability suffix theorem](COMPARABILITY.md) gives scores through $`k+1`$, and the clique case of the transfer gives all scores from $`k+2`$ through $`k+c(L)`$. If $`L`$ is a clique, use the initial segment $`q,L`$ for the low scores and the transfer with the sides interchanged.

**Neither side is a clique.** Let $`a`$ be the order of the shortest noncomplete initial segment of $`L`$. Let $`K`$ be the longest terminal clique of $`W`$, of order $`k`$. Then $`a\ge3`$ and $`k\ge2`$. The initial segment of order $`a`$ and the terminal segment of order $`k+1`$ are cliques plus one vertex. Each has capacity equal to its order and contains an induced three-vertex path.

## Upper scores

We show that every score from $`a+k+2`$ through $`c(L)+c(W)`$ occurs. To adapt the [anticomplete ends argument](ANTICOMPLETE.md#splitting-the-target-between-the-ends), we must account for $`q`$, which can see both ends. We count it on just one side.

Take an initial segment $`A`$ of $`L`$ of order at least $`a`$ and a terminal segment $`B`$ of $`W`$ of order at least $`k+1`$. Write $`R=A\cup B\cup\{q\}`$. Recall that $`d(R,q)`$ is the largest size of a subset of $`R`$ admitting a transitive orientation with $`q`$ a sink if selected.

After possibly interchanging the names $`A`$ and $`B`$, we have

```math
d(A\cup\{q\},q)+c(B)\le d(R,q).
```

Indeed, if adjoining $`q`$ as a sink does not increase the capacity on one side, call that side $`A`$. Omitting $`q`$ gives $`d(R,q)\ge c(A)+c(B)`$. Otherwise each side admits a maximum transitive subset with $`q`$ adjoined as a sink. Combine them, counting $`q`$ just once. No two-edge path can pass through the common sink, and there are no edges between $`A`$ and $`B`$. Thus the combined orientation is transitive, proving the inequality.

Orient the intervening path through $`p`$ as a geodesic, possibly just the vertex $`p`$, and direct the cut into $`R`$. Within $`R`$ we can attain $`c(R)\ge d(R,q)`$ by orienting a maximum transitive subset with its boundary outward. If the score $`d(R,q)`$ were missing, [force an order](BRIDGE.md#using-a-missing-score) on $`R`$ combining the [prescribed-first order](CONSECUTIVE-PAIR.md#an-ordering-lemma-with-a-prescribed-first-vertex) on $`A\cup\{q\}`$ with the [ordinary order](BRIDGE.md#an-order-excluding-all-maximum-transitive-sets) on $`B`$. The two parts each contain an induced three-vertex path. A maximum set would have size above $`d(R,q)`$ but at most

```math
2+\bigl(d(A\cup\{q\},q)-1\bigr)+\bigl(c(B)-1\bigr)\le d(R,q).
```

Thus $`d(R,q)`$ occurs. Starting with the indicated shortest noncomplete segments, grow first one end and then the other until both are full. The value of $`d(R,q)`$ starts at most $`a+k+2`$, increases by zero or one at each step and ends at least $`c(L)+c(W)`$, as required.

## Lower scores

The [clique-plus-two construction](CONSECUTIVE-PAIR.md#the-low-scores) gives all scores through $`k+2`$. We first obtain $`k+3`$, then fill the remaining range through $`a+k+1`$.

**The score $`k+3`$.** For $`k\ge3`$ the [side orientation](CONSECUTIVE-PAIR.md#orienting-one-side) on $`W`$ has score $`s`$ equal to $`k`$ or $`k+1`$ and satisfies the strict form of the transfer hypothesis. As $`c(L)\ge a\ge3`$, its transfer range $`[s+2,s+c(L)]`$ contains $`k+3`$.

For $`k=2`$, direct the path on $`W`$ forward with chords backward. It has score $`s=2`$, and the adjoined source $`p`$ reaches every vertex since it meets the first vertex. Thus the only set avoiding all reachable vertices is empty. It satisfies $`0+2\le s+e`$, where $`e`$ records whether a maximum set extends by the sink $`q`$. Equality is possible only when $`e=0`$. In that case any singleton in $`W`$ has size $`s+e-1`$ and extends separately by $`p`$ and by $`q`$, since every pair is in general position. The transfer gives score five.

**The remaining scores.** Write $`W=M,K`$ with $`M`$ nonempty. The first vertex $`z`$ of $`K`$ has a neighbour in $`M`$. If it is the only vertex of $`K`$ with a neighbour in $`M\cup\{p\}`$, deleting $`q,z`$ separates the nonempty clique $`K\setminus\{z\}`$ from the rest of the path. The clique case above applies with $`z`$ in place of $`p`$, or $`z`$ itself is a cut vertex if $`q`$ misses that clique.

Hence suppose at least two distinct vertices of $`K`$ have neighbours in $`M\cup\{p\}`$. Orient $`M`$ forward with chords backward and all crossing edges from $`M`$ to $`K`$. For each $`x\in K`$, let $`f(x)`$ be the minimum length of a path from the first vertex of $`M`$ entering $`K`$ for the first time at $`x`$, with infinity allowed. Use the [first-entry ordering](COMPARABILITY.md#using-a-suffix-of-order-t-1) on $`K`$, directing its edges by nonincreasing $`f`$ and breaking ties by a fixed order.

The first vertex of $`M`$ and all of $`K`$ are in general position. A route to $`x`$ entering $`K`$ at a different vertex $`u`$ has length at least $`f(u)+1>f(x)`$, so it cannot be shortest. The geodesic on $`M`$ supplies an upper bound of two selected vertices there. The resulting score $`s`$ on $`W`$ therefore satisfies

```math
k+1\le s\le k+2.
```

The adjoined source $`p`$ reaches all of $`M`$ and at least two vertices of $`K`$. This leaves at most $`k-2\le s-3`$ unreachable vertices. By the transfer lemma every score from $`s+2`$ through $`s+c(L)`$ occurs. Since $`s+2\le k+4`$ and $`s+c(L)\ge k+1+a`$, this completes the interval.

## Lean proof

[`endpoint_cut_spectrum` and `endpoint_cut_interval`](GPEndpointCut.lean) prove the assertion for a Hamilton path starting at $`q`$. The proof uses [`endpoint_upper`](GPEndpointUpper.lean) for the assignment of $`q`$, [`endpoint_single`](GPEndpointSingle.lean) for the score $`k+3`$, and [`entry_side`](GPEndpointLower.lean) for the clique with two points of entry. The [clique case](GPEndpointClique.lean) also covers the reduction at $`z`$.

[`hamiltonian_cut_spectrum` and `hamiltonian_degree_two_spectrum`](GPHamiltonianCut.lean) give the cycle corollaries. The [replay script](verify_interval.sh) checks these results and their interval forms.
