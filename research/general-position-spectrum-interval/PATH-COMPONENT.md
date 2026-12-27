# An induced path after deleting two vertices

**Theorem.** Let $`G`$ be a finite simple graph with a Hamilton path. Suppose that after deleting two distinct vertices $`p,q`$, some component $`X`$ is a path of any positive order. Edges from $`X`$ to $`p,q`$ are unrestricted. Then the general position scores of orientations of $`G`$ are exactly the integers from two through $`c(G)`$, where $`c(H)`$ is the largest order of a transitively orientable induced subgraph of $`G[H]`$.

This is a special case of [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878), [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25). We combine the [degree-two proof in #3051](https://github.com/1337isnot1337/solved-conjectures/pull/3051), the [small components in #3056](https://github.com/1337isnot1337/solved-conjectures/pull/3056) and the [lower bound for separated segments](SEPARATED-MIDDLE.md).

## The exterior

Suppose a score $`t`$ is missing. The [known scores](SEPARATED-MIDDLE.md#orders-and-missing-scores) give $`5\le t<c(G)`$. We may take $`|X|\ge3`$ by the [result for components of order one or two](GPTwinSmall.lean). Both ends of the path meet both $`p`$ and $`q`$. Otherwise one end has degree at most two and the [bridge](BRIDGE.md) or [degree-two theorem](DEGREE-TWO.md) suffices.

Let $`U=V(G)\setminus X`$. The endpoints allow a [Hamilton order](SEPARATED-MIDDLE.md#placing-the-segment) with the path $`X`$ between $`p`$ and $`q`$, in the order $`p,X,q`$. Thus $`t>c(U)`$.

When $`|U|\ge3`$, the pair $`p,q`$ separates $`X`$ from other vertices. In this case $`G[U]`$ must contain an induced three-vertex path. Indeed, otherwise it is a union of disjoint cliques. A vertex in $`U\setminus\{p,q\}`$ outside the clique of $`q`$ would be disconnected from $`q`$ after deleting $`p`$, giving the [cut-vertex case](CUT-VERTEX.md). If $`p`$ begins the Hamilton order the [endpoint result](ENDPOINT-CUT.md) applies. Otherwise both ends lie in the clique of $`q`$, closing the order into a cycle, and the [Hamiltonian separating-pair result](GPHamiltonianCut.lean) applies.

## High scores

Add successive vertices of $`X`$ to $`U`$ starting at one end. Stop the first time the capacity reaches $`t`$. It increases by at most one per step, so the resulting set $`H=B\cup\{x\}`$ has $`c(H)=t`$ and $`c(B)=t-1`$, with $`x`$ the last vertex added. The remaining path $`A`$ is nonempty since $`t<c(G)`$. Within $`A`$, the only neighbour of $`x`$ is its first vertex.

If $`B`$ contains an induced three-vertex path, use the [degree-two argument](GPDegreeGate.lean). Orient the path $`A`$ forward with its boundary into $`H`$ and attain $`t`$ inside $`H`$. Selected sink moves can impose on $`B`$ an order excluding forward transitive subsets of size $`t-1`$. The resulting maximum set has more than $`t`$ vertices since no move can skip a missing score. It has at most two on the geodesic $`A`$ and at most $`t-2`$ in $`B`$, so $`x`$ is selected. Make it a source. Now $`x,A`$ is a geodesic with boundary into $`B`$. Imposing the order on $`B`$ again gives at most $`2+(t-2)=t`$, a contradiction.

Otherwise $`U=\{p,q\}`$ by the exterior argument. Since $`|B|\ge t-1\ge4`$, $`B`$ contains at least the first two path vertices. Its first path vertex meets both $`p,q`$. Hence $`G[B]`$ is connected and has no induced three-vertex path, so it is a clique. In particular $`pq`$ is an edge. Traverse $`X`$ from the other end and then visit $`p,q`$. The suffix $`H`$ is a clique plus one vertex and is transitively orientable. The [comparability suffix theorem](COMPARABILITY.md) gives $`t`$.

## Lean verification

[GPPathComponent.lean](GPPathComponent.lean) proves `traceable_path_component_spectrum` and `traceable_path_component_interval`. It uses the [exterior lemma](GPMiddleOutside.lean), the [capacity step](GPPathComponentUpper.lean) and the [case of just two exterior vertices](GPPathComponentPair.lean). Clear1nsight used OpenAI Codex for the proof and formalization. The [verification script](verify_interval.sh) checks both statements and replays all modules. The theorem requires the induced path condition inside $`X`$.
