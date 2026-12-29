# The low scores across a split

Use the notation and assumptions of [the high-score theorem](SPLIT.md). Throughout this note both $`A`$ and $`B`$ are traceable, and $`Z,C`$ are nonempty. The crossing edges are exactly $`Z\times C`$. Write $`g`$ for the orientation score and $`c`$ for the maximum order of a transitively orientable subset.

The high-score theorem gives all $`t`$ from $`\min(c(A),c(B))+2`$ through $`c(G)`$. If $`G`$ is traceable use the [Hamilton path theorem](HAMILTON.md). Otherwise at least one side, say $`A`$, has no Hamilton order with an endpoint in $`Z`$. Indeed orders of the two sides ending at contacts could be concatenated.

**Reduction.** Assume $`Z`$ contains at least two vertices, or no Hamilton order of $`A`$ has an endpoint in $`Z`$. Suppose $`4\le t\le\min(c(A),c(B))+1`$ is missing. Let $`B^+`$ be $`B`$ with a new vertex $`z`$ adjacent to exactly $`C`$. Then $`t-1`$ is missing among orientations of $`B^+`$ in which $`z`$ is a source. In fact for every orientation $`E`$ of $`B`$ the following two restrictions hold.

1. If $`g(E)=t-2`$, no maximum general position set remains in general position on adjoining $`z`$ as a selected source.
2. If $`g(E)=t-1`$, some maximum general position set remains in general position on adjoining $`z`$ as a selected source.

Consequently, **score four always occurs if $`4\le c(G)`$**. If either contact set is a singleton every score from four through $`c(G)`$ occurs. Combining this with [score three when two occurs](SINGLETON.md) gives an interval in that case. In particular, for two arbitrary traceable parts joined by one bridge the spectrum is an interval. Its minimum may be four. This extends the [bridge theorem](BRIDGE.md), which uses a spanning path through the bridge.

## A score formula

In an orientation $`F`$ of $`A`$ let $`s(F)`$ be the largest size of a selection that stays in general position upon adding a selected sink adjacent to $`Z`$. Do not count that sink. Let $`r(F)`$ be the largest size of a general position set no member of which can reach $`Z`$, counting paths of length zero for reachability. For $`E`$ on $`B`$ make the dual definitions using the source $`z`$ and the vertices unreachable from $`C`$. Thus $`0\le r\le s\le g`$ on both sides.

Point every crossing edge into $`B`$ and retain $`F,E`$ within their parts to form $`D`$. Then

```math
g(D)=\max\{g(F)+r(E),\,r(F)+g(E),\,s(F)+s(E)\}. \tag{1}
```

A path cannot leave a part and return. If either selected part is wholly inaccessible in the specified sense, no directed path crosses between the selections, giving the first two terms. Otherwise take a selected $`a\in A`$ reaching $`Z`$ and a selected $`b\in B`$ reachable from $`C`$. The shortest routes from $`a`$ to $`b`$ are precisely shortest routes to $`Z`$, a crossing edge, and shortest routes from $`C`$ to $`b`$. Every pair of such routes can be combined, by the complete bipartite boundary. Thus selections on both sides must be compatible with their extra sink or source. Conversely any compatible selections can be combined. When a shortest path crosses between selected vertices, no other selected vertex can occur in either segment. This proves (1), extending the [module identity](MODULE.md#projecting-a-uniformly-directed-cut).

## Proof of the reduction

Direct a Hamilton order of $`A`$ forwards and its chords backwards. In the resulting orientation $`F`$ we have $`g(F)=s(F)=2`$. When $`Z`$ contains two vertices, both point directly to the sink and give a compatible pair. If no Hamilton endpoint is a contact, failure of the equality forces the extension by the selected sink to have ordinary score at most two. A score-two orientation on at least three vertices with a sink has a spanning path ending there, by the [source observation](LEAF.md#the-lower-endpoint). Removing this sink contradicts our choice of $`A`$.

There exists an orientation of $`B`$ with score $`t-2`$ by the Hamilton path theorem. If $`r(F)=2`$, any such orientation gives score $`t`$ by (1). Thus $`r(F)\le1`$. Also, for every $`E`$ of score $`t-2`$ we must have $`s(E)\le t-3`$, proving the first restriction.

Now take $`E`$ of score $`t-1`$. If $`s(E)=t-2`$ then (1) gives $`t`$. Suppose $`s(E)\le t-3`$. This is impossible for $`t=4`$, since when $`s(E)\le1`$ every triple containing the source $`z`$ lies on a geodesic from $`z`$. The same distance argument as in the source observation gives a spanning geodesic, so $`g(E)\le2`$.

Thus $`t\ge5`$. First suppose there is an endpoint $`y`$ of some Hamilton order of $`A`$ that is not a contact. Orient the remaining path as a geodesic with its chords backwards and make $`y`$ a sink. Write $`F'`$ for this orientation. Since $`y`$ cannot reach $`Z`$,

```math
1\le r(F')\le s(F')\le g(F')\le3.
```

* If $`r(F')=1`$, use $`E`$ above. The second term of (1) equals $`t`$, and the others are at most $`3+(t-3)=t`$.
* If $`r(F')=2`$, use any orientation of $`B`$ of score $`t-2`$. Its compatible score is at most $`t-3`$ by the first restriction, so again (1) gives $`t`$.
* If $`r(F')=3`$, use any orientation of $`B`$ of score $`t-3\ge2`$. Again the second term attains $`t`$ and neither other term can exceed it.

## When every Hamilton endpoint is a contact

Suppose every Hamilton endpoint of $`A`$ belongs to $`Z`$. If $`Z=A`$ the [module theorem](MODULE.md) gives every required score, since then $`A`$ is a module. We assume $`Z\ne A`$. We continue with $`g(E)=t-1`$ and $`s(E)\le t-3`$.

### A compatible triple

We first construct $`F_3`$ with $`g(F_3)=s(F_3)=3`$ and $`r(F_3)\le2`$. Write a Hamilton order as $`L,p_1,\ldots,p_m=R`$. Make $`L`$ a source and orient the remaining path as a geodesic. If some Hamilton endpoint is not a leaf, take such an endpoint as $`L`$ and orient the geodesic from $`p_1`$ to $`R`$. A chord $`Lp_j`$ with $`j\ge2`$ gives a Hamilton order

```math
p_{j-1},\ldots,p_1,L,p_j,\ldots,R,
```

so $`p_{j-1}`$ is a contact. Select $`L,p_1,R`$ with the added sink. The chord gives a shortcut from $`L`$ to $`R`$ beating every route through $`p_1`$. A route from $`p_1`$ to the sink through $`R`$ is beaten by stopping at the earlier contact $`p_{j-1}`$. Both $`L`$ and $`R`$ have direct arcs to the sink. If every Hamilton endpoint is a leaf, orient the geodesic from $`R`$ to $`p_1`$ instead. Both leaves are then sources, and $`L,p_1,R`$ again work. In both cases the geodesic on $`A-L`$ gives the upper bound three. Since $`L`$ itself is a contact, $`r(F_3)\le2`$.

Every orientation $`E'`$ of $`B`$ of score $`t-2`$ now has $`s(E')\le t-4`$. Otherwise $`s(E')=t-3`$ by the first restriction, and (1) with $`F_3`$ gives $`t`$. If $`s(E)=t-3`$, use $`F_3`$ with $`E`$ for $`r(F_3)\le1`$ or with $`E'`$ for $`r(F_3)=2`$. Either choice gives $`t`$.

Thus $`s(E)\le t-4`$. Since $`s(E)\ge2`$, we have $`t\ge6`$ and $`|A|\ge5`$. In any Hamilton order make the first noncontact $`y`$ a sink after orienting the order as a geodesic. The strict prefix and strict suffix remain geodesics, so $`g\le5`$. Only $`y`$ cannot reach a contact, as the suffix ends at a contact. Hence (1) with $`E`$ works for $`s(E)\le t-5`$. If $`y`$ has only one earlier neighbour, the prefix still extends geodesically through $`y`$, so $`g\le4`$ and (1) works even for $`s(E)=t-4`$.

### The remaining deficit of four

It remains that $`s(E)=t-4`$ and that the first noncontact of every Hamilton order has at least two earlier neighbours. In particular the first two and the last two vertices of every Hamilton order are contacts. It suffices to find $`F`$ with $`g(F)\le4`$ and either $`r(F)\in\{1,2\}`$ or $`s(F)=4`$ and $`r(F)=0`$. Indeed, use $`E'`$ for $`r(F)=2`$ and $`E`$ otherwise.

Let $`J`$ be the first three vertices of a Hamilton order, with third vertex $`u`$, and let $`Q=q,\ldots,R`$ be the rest. Orient $`Q`$ geodesically towards $`R`$ and every edge between the parts from $`J`$ to $`Q`$. Every vertex reaches a contact, since $`u`$ points to $`q`$. We adapt the [three-vertex suffix proof](COMPARABILITY.md#using-a-suffix-of-order-t-1) with all arcs reversed.

**Three contacts.** Suppose $`J\subseteq Z`$. Fix $`a\in Q`$. Label each $`b\in J`$ by the shortest length $`f(b)`$ to $`a`$ with first step into $`Q`$, taking infinity if necessary. Orient $`J`$ transitively with $`f`$ nondecreasing along arcs. For a triangle take $`a=R`$ and sort by $`f`$. For a three-vertex path, choose $`a`$ adjacent to the middle vertex if possible and make the middle a source. Otherwise take $`a=R`$ and make the middle a sink, since its label is infinite.

The set $`J\cup\{a\}`$ is compatible. Indeed, a shortest route from $`b`$ to $`a`$ cannot use another member of $`J`$. Exiting at that other vertex would cost at least its finite label plus one, exceeding $`f(b)`$. Members of $`J`$ have direct arcs to the extra sink, and $`a`$ cannot reach $`J`$.

By (1) the combined score is at least $`t`$, hence at least $`t+1`$ if $`t`$ is missing. Every maximum general position set then uses five vertices of $`A`$, including all of $`J`$. To see this, the selected part of $`B`$ has at most $`s(E)=t-4`$ vertices whenever the selection in $`A`$ is nonempty, by $`r(F)=0`$. The geodesic on $`Q`$ permits at most two selections. Making a selected vertex of $`J`$ a source preserves both cuts and leaves all other selected vertices in general position, since their old shortest paths avoided the changed vertex and no new path between them can use it. Thus the score stays at least $`t`$ and hence at least $`t+1`$, and the same argument applies after each move.

For a three-vertex path make the middle and then one endpoint sources, creating a selected two-edge geodesic. For a triangle with a vertex having no neighbour in $`Q`$, make such a vertex a source. It reaches all of $`Q`$ via $`u`$, and every route from it to $`Q`$ uses another selected member of $`J`$. Both conclusions are impossible.

**Three exits.** Suppose $`J`$ is a triangle and every member sees $`Q`$, whether or not $`u`$ is a contact. Extend the geodesic to start at $`u`$, orient the other two vertices by nondecreasing old labels for $`a=R`$, and point their edges out to the geodesic. Now $`g(F)\le4`$ and $`J\cup\{R\}`$ is compatible. Indeed every old label is at most $`|Q|`$, while reaching $`R`$ via $`u`$ from another vertex of $`J`$ costs at least $`1+|Q|`$. The labels still exclude routes through the other member of $`J-u`$. The vertex $`u`$ reaches a contact before $`R`$ because the penultimate vertex is a contact. Thus $`s(F)=4`$ and $`r(F)=0`$.

**Two contacts and a missing exit.** We are left with $`u\notin Z`$. The earlier-neighbour condition makes $`J`$ a triangle. Some $`h\in J-u`$ has no neighbour in $`Q`$. Let $`x`$ be the remaining vertex. Neither $`xq`$ nor $`xR`$ is present. The former edge would give a Hamilton order $`u,h,x,q,\ldots,R`$, and the latter would close the order $`x,h,u,q,\ldots,R`$ to a cycle and again allow $`u`$ as an endpoint.

If $`u`$ sees only $`q`$ in $`Q`$, orient the geodesic $`R,\ldots,q,u`$ and send all edges from $`h,x`$ into it. Then $`g(F)\le4`$ and $`1\le r(F)\le2`$ since $`u`$ is a noncontact sink and $`h,x`$ are contacts.

Otherwise use the original cut $`J\to Q`$ with $`x\to h`$ and both $`x,h`$ pointing to $`u`$. Five selections would require $`h,u`$ and some vertex of $`Q`$, impossible since $`h`$ reaches every such vertex only via $`u`$. Select $`x,h,q,R`$. The direct arc $`xu`$ bypasses $`h`$ on routes from $`x`$ to $`Q`$. Both $`h,x`$ reach $`q`$ in two steps via $`u`$ with no tie through $`R`$, as neither sees $`R`$. Their routes to $`R`$ through $`q`$ are beaten by using a later neighbour of $`u`$. The vertex $`q`$ reaches a contact before $`R`$. Thus $`g(F)=s(F)=4`$ and $`r(F)=0`$, as required.

These contradictions prove the second restriction. The score on $`B^+`$ with $`z`$ a source is $`\max\{g(E),s(E)+1\}`$. Either restriction prevents it equalling $`t-1`$ when the corresponding $`g(E)`$ occurs, and no other value of $`g(E)`$ could work. This proves the reduction.

## Applications

If either contact set is a singleton, choose the labelling with $`|C|=1`$. If both are singletons, take $`A`$ with no contact at a Hamilton endpoint, as in the opening paragraph. Thus the reduction applies. The [one-vertex theorem](ONE-VERTEX.md) gives $`t-1`$ on $`B^+`$, as $`3\le t-1\le c(B)\le c(B^+)`$. Reversing all arcs if needed makes the leaf $`z`$ a source and preserves the score. This proves the asserted range. If both contact sets have size at least two and $`t=4`$, two contacts form a compatible pair for every orientation of $`B`$, contradicting the first restriction for a score-two orientation.

For a bridge this also gives the interval assertion. In fact any score-two orientation in which the split edges all point the same way forces a Hamilton path through the cut, without assuming Hamilton paths in the parts. To see this, both ordinary scores are at most two. Both compatible scores are at least one, and by (1) their sum is at most two. Hence both compatible scores equal one. The two sides augmented with their sink or source have score at most two. The source observation gives a Hamilton order of each side starting at a contact, also when one side is a singleton. Joining the orders gives a Hamilton path of the full graph. Every orientation of a single crossing edge meets the direction condition after relabelling. Thus if score two occurs, traceability gives the interval. Otherwise the only possible score below four is three, which also leaves an interval.

There is a second obstruction to a missing $`t`$. No such $`t`$ can equal $`c(B)+1`$. Otherwise every maximum-score orientation of $`B`$ has a compatible maximum set by the second restriction. If $`B`$ is noncomplete, impose the [order excluding maximum transitive sets](BRIDGE.md#an-order-excluding-all-maximum-transitive-sets) by maximizing the number of forward arcs lexicographically by tail over all maximum-score orientations of $`B`$. A compatible selected vertex can be made a sink within $`B`$. The other selected vertices remain in general position with $`z`$, since old shortest paths between them avoided the changed vertex and no new path between them passes through the new sink. Thus the new $`s`$ is at least $`t-2`$, forcing $`g=t-1`$ again by the first restriction. At the lexicographic optimum a compatible maximum set therefore induces a forward transitive set of order $`c(B)`$, impossible. If $`B`$ is complete and $`C`$ is proper, choose the transitive order placing $`C`$ first. The entire set is incompatible because any arc from $`C`$ to $`B\setminus C`$ gives a two-edge geodesic starting at $`z`$. Finally if $`C=B`$ compatibility is automatic.

For a missing score $`t\ge4`$, the remaining case requires $`5\le t\le\min(c(A),c(B))`$, at least two contacts on each side and the simultaneous restrictions above on **both** sides. A sufficient next step is the following independent assertion about an arbitrary traceable graph $`B`$ with a prescribed nonempty contact set $`C`$. Upon adjoining a source $`z`$ with out-neighbourhood $`C`$, all scores from four through $`c(B)-1`$ occur with $`z`$ a source. The unconditioned [one-vertex result](ONE-VERTEX.md) alone does not supply that direction constraint. With at least two contacts on each side, the separate question of score three when score two occurs is also unresolved by these arguments.

## What Lean verifies

[GPSplitScore.lean](GPSplitScore.lean) proves (1). [GPSplitLow.lean](GPSplitLow.lean) proves the two restrictions when no Hamilton order of $`A`$ has an endpoint in $`Z`$. [GPSplit.lean](GPSplit.lean) verifies score four when the capacity permits it and proves the interval for two traceable parts joined by a bridge. For that bridge, `bridge_two_path` shows that score two forces a Hamilton path even without assuming the parts traceable.

The extension when every Hamilton endpoint is a contact, the additional exclusion at $`c(B)+1`$, and the [argument for a single contact](SINGLETON.md) use written proofs. See the [verification instructions](INTERVAL.md#lean-verification). Clear1nsight used OpenAI Codex for these arguments and the formalization.
