# The full interval for a separated segment of a Hamilton path

Let a finite simple graph have a Hamilton order $`L,X,R`$, with $`p`$ last in $`L`$ and $`q`$ first in $`R`$, and $`X`$ nonempty. Assume every neighbour of a vertex of $`X`$ outside $`X`$ belongs to $`\{p,q\}`$. Set

```math
U=V(G)\setminus X,\qquad W=U\setminus\{p,q\},\qquad u=c(U),\quad w=c(W).
```

Suppose $`W`$ is nonempty, so at least one vertex remains outside $`X`$ and its two attachments. The capacity $`c(H)`$ is the largest order of a transitively orientable induced subgraph on a subset of $`H`$. Write $`d(H,q)`$ for the corresponding maximum in which $`q`$ must be a sink if present.

**Theorem.** The orientation general position spectrum is the full interval $`[2,c(G)]\cap\mathbb Z`$. The [lower range](SEPARATED-MIDDLE.md) gives all scores through $`u`$. Below we prove that every integer $`u<t\le c(G)`$ occurs. The chord pattern of $`X`$ and the incidences with $`p,q`$ may be arbitrary, subject to the spanning path. The edge $`pq`$ is optional.

This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878), [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25). The proof builds on [#3051](https://github.com/1337isnot1337/solved-conjectures/pull/3051), [#3056](https://github.com/1337isnot1337/solved-conjectures/pull/3056) and the [clique component theorem](CLIQUE-COMPONENT.md).

## The terminal set

Suppose $`t`$ is missing. Since the [maximum score](BRIDGE.md) is attained, $`t\le c(G)-1`$. If $`W`$ has no induced three-vertex path then each of its connected components is complete. Any one of them is a nonempty clique separated from the rest by $`p,q`$, so the [clique component theorem](CLIQUE-COMPONENT.md) applies. Thus $`W`$ contains an induced three-vertex path, as does $`U`$.

Grow a suffix $`B`$ of $`X`$ starting from the end next to $`q`$. The capacity of

```math
H=W\cup B\cup\{q\}
```

starts at most $`u`$ with $`B`$ empty and ends at least $`c(G)-1`$ with $`B=X`$. Adding a vertex changes capacity by zero or one. Stop at capacity $`t`$. Then $`B`$ is nonempty, contains a neighbour of $`q`$, and has no edge to $`W`$. The complement of $`H`$ supports the path consisting of $`p`$ followed by $`X\setminus B`$ in Hamilton order.

If $`B`$ is noncomplete it is connected, so both $`W`$ and $`B`$ contain induced three-vertex paths. Apply [the two-side ordering argument](DUAL.md) to attain $`c(H)`$, a contradiction.

## The capacity when the suffix is complete

Put $`b=|B|`$ and $`d=d(W+q,q)`$. Then

```math
w\le d\le w+1,\qquad t=c(H)=d+b.
```

The first inequalities follow by omitting or removing $`q`$. For the lower bound on $`c(H)`$ take an anchored optimum on $`W+q`$, put the neighbours of $`q`$ first in a transitive order on $`B`$, and direct their edges into $`q`$ if selected. The union is transitive. No directed path can cross between the two parts through a shared sink, and no non-neighbour in the clique points to a neighbour of $`q`$.

For the upper bound choose $`z\in B`$ adjacent to $`q`$. The capacity of $`W+q+z`$ is at most $`d+1`$. A transitive selection omitting $`z`$ has size at most $`w+1`$. If both $`z,q`$ are selected then the arc between them forces $`q`$ to be a source or sink among the other selected vertices, since $`z`$ has no neighbours in $`W`$. Reverse if needed. Omitting $`q`$ already gives the same bound. Restoring the other $`b-1`$ vertices costs at most one each.

If $`d=w+1`$ and $`q`$ misses a vertex of $`B`$, then $`B+q`$ contains an induced three-vertex path. Force separate exclusion orders on $`W`$ and $`B+q`$ inside the terminal set $`H`$, starting from its capacity $`t`$ with the complementary path geodesic and its boundary pointing into $`H`$. This is allowed by the selected-sink argument of [the bridge proof](BRIDGE.md#using-a-missing-score). In a resulting maximum set at most $`w-1`$ vertices lie in $`W`$, at most $`b`$ in $`B+q`$, and at most two on the path. Their sum is $`w+b+1=t`$, contradicting a score above $`t`$. The orders act on disjoint sets. Edges from $`W`$ to $`q`$ are allowed.

## Keeping the orientation of the whole middle block

Write $`g_X`$ for the score of an orientation within $`X`$. Whenever the entire boundary of $`X`$ points outwards, no path leaves $`X`$ and returns. Thus at most $`g_X`$ vertices of $`X`$ occur in a general position set. A sink move outside $`X`$ preserves this orientation and the outward boundary.

For any chosen orientation on $`X`$ one can start with score at least $`w+g_X`$. Take a maximum transitively orientable subset of $`W`$, orient it transitively and direct its boundary outwards. This set and a maximum selection in $`X`$ can be selected together since neither can reach the other and neither has a return path through its complement. This is the construction of the [clique component proof](CLIQUE-COMPONENT.md) and uses no completeness of $`X`$.

If $`b=1`$, then $`t=d+1\le w+2`$. Also $`|X|\ge2`$ since $`c(G)\le u+|X|`$ and $`c(G)\ge t+1>u+1`$. Take $`g_X=2`$ by orienting its spanning path forward with all chords backward. Start as above and force an order on $`U`$ excluding forward transitive subsets of size $`u`$. At most $`u-1+2\le t`$ vertices can now be selected.

Suppose $`b\ge2`$. There is an orientation on $`X`$ of score exactly $`b`$ in which $`B`$ itself is in general position. Use as a geodesic the initial segment through the first two vertices $`x,y`$ of $`B`$, with its chords backward. Direct its boundary into the remaining $`b-2`$ vertices, ordered transitively. These two parts give the upper bound $`2+(b-2)`$. Both selected vertices of $`B`$ in the initial segment point directly to every vertex of the remaining clique. Within the initial segment only $`x,y`$ are selected and within the final clique every reachable pair is joined by an arc. Hence $`B`$ attains the upper bound.

If $`d=w`$, start with score at least $`w+b=t`$ as above. Force on $`W+q`$ the [anchored exclusion order](DEGREE-TWO.md#two-facts-about-orders) bounding its selected vertices by $`d-1`$. At most $`b`$ further vertices in $`X`$ and possibly $`p`$ can be selected, giving at most $`t`$.

It remains that $`d=w+1`$ and $`q`$ sees all of $`B`$. Take a transitive set $`T`$ of size $`d`$ in $`W+q`$ witnessing the anchored optimum. It contains $`q`$ as a sink. Orient its boundary pointing outwards except that edges from $`X`$ into $`q`$ must point into $`q`$. Keep the orientation just constructed on $`X`$ and all its boundary edges pointing outwards. The choices are compatible since $`q`$ is the only possible endpoint in $`T`$ of an edge from $`X`$. Orient all remaining edges arbitrarily.

The set $`B\cup T`$ of size $`b+d=t`$ is in general position. No path enters $`X`$ from outside. A path from $`X`$ entering $`T`$ for the first time must enter at $`q`$, where it cannot continue within $`T`$. After leaving $`T`$ no path can return to $`T`$, as outside $`T`$ only vertices of $`X`$ can enter $`T`$. Thus paths between vertices of $`T`$ stay inside its transitive orientation. Any path from a vertex of $`B`$ to one of $`T`$ ends at $`q`$ and has the direct arc to it. This proves the assertion.

Force the ordinary exclusion order on $`U`$. We obtain at most $`u-1`$ selected vertices there and at most $`b`$ on $`X`$. Since $`u\le w+2`$, this gives at most $`w+1+b=t`$, the last contradiction.

## Scope and Lean verification

The hypothesis on $`W`$ matters. Without it any Hamilton order on at least three vertices could be split into its endpoints and the segment between them. If the exterior consists only of $`p,q`$, the general high-score argument above lacks the induced three-vertex path in $`W`$. The [path](PATH-COMPONENT.md) and [clique](CLIQUE-COMPONENT.md) cases still apply in that setting.

[GPDualMiddle.lean](GPDualMiddle.lean) proves `separated_middle_spectrum` for a prescribed Hamilton order. With the [placement lemma](SEPARATED-MIDDLE.md#placing-the-segment), `traceable_block_spectrum` and `traceable_block_interval` only require a Hamilton path of the whole graph and a separate path from $`p`$ to $`q`$ with interior exactly $`X`$. Both results retain the same boundary and nonempty exterior assumptions.

The proof uses the [capacity step](GPDualCrossing.lean), the [two-side order](DUAL.md), the [capacity of the clique suffix](GPDualFloor.lean), its [orientation](GPDualClique.lean), the [union with a transitive set](GPDualJoin.lean) and [forcing outside the segment](GPDualForce.lean). Clear1nsight used OpenAI Codex for the proofs and formalization. The [verification script](verify_interval.sh) checks all three statements and replays the modules.
