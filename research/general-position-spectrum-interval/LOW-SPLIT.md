# The low scores across a split

Use the notation and assumptions of [the high-score theorem](SPLIT.md). Throughout this note both $`A`$ and $`B`$ are traceable, and $`Z,C`$ are nonempty. The crossing edges are exactly $`Z\times C`$. Write $`g`$ for the orientation score and $`c`$ for the maximum order of a transitively orientable subset.

The high-score theorem gives all $`t`$ from $`\min(c(A),c(B))+2`$ through $`c(G)`$. If $`G`$ is traceable use the [Hamilton path theorem](HAMILTON.md). Otherwise at least one side, say $`A`$, has no Hamilton order with an endpoint in $`Z`$. Indeed orders of the two sides ending at contacts could be concatenated.

**Reduction.** Assume no Hamilton order of $`A`$ has an endpoint in $`Z`$. Suppose $`4\le t\le\min(c(A),c(B))+1`$ is missing. Let $`B^+`$ be $`B`$ with a new vertex $`z`$ adjacent to exactly $`C`$. Then $`t-1`$ is missing among orientations of $`B^+`$ in which $`z`$ is a source. In fact for every orientation $`E`$ of $`B`$ the following two restrictions hold.

1. If $`g(E)=t-2`$, no maximum general position set remains in general position on adjoining $`z`$ as a selected source.
2. If $`g(E)=t-1`$, some maximum general position set remains in general position on adjoining $`z`$ as a selected source.

These restrictions give **score four whenever $`c(G)\ge4`$**. They also give the whole range from four for a bridge. The [full argument](ALL-FOUR.md) treats arbitrary nonempty contact sets.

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

Thus $`t\ge5`$. Take an endpoint $`y`$ of some Hamilton order of $`A`$ that is not a contact. Orient the remaining path as a geodesic with its chords backwards and make $`y`$ a sink. Write $`F'`$ for this orientation. Since $`y`$ cannot reach $`Z`$,

```math
1\le r(F')\le s(F')\le g(F')\le3.
```

* If $`r(F')=1`$, use $`E`$ above. The second term of (1) equals $`t`$, and the others are at most $`3+(t-3)=t`$.
* If $`r(F')=2`$, use any orientation of $`B`$ of score $`t-2`$. Its compatible score is at most $`t-3`$ by the first restriction, so again (1) gives $`t`$.
* If $`r(F')=3`$, use any orientation of $`B`$ of score $`t-3\ge2`$. Again the second term attains $`t`$ and neither other term can exceed it.

The score of $`B^+`$ with $`z`$ a source is $`\max\{g(E),s(E)+1\}`$. For it to equal $`t-1`$ one would need $`g(E)=t-2`$ and $`s(E)=t-2`$, or $`g(E)=t-1`$ and $`s(E)\le t-2`$. Both possibilities were excluded. This proves the reduction.

## Applications

If $`C`$ is a singleton, the [one-vertex theorem](ONE-VERTEX.md) gives $`t-1`$ on $`B^+`$, since $`3\le t-1\le c(B)\le c(B^+)`$. Reversing all arcs if needed makes the leaf $`z`$ a source and preserves the score, a contradiction. If $`C`$ has at least two contacts and $`t=4`$, the geodesic orientation on $`B`$ has ordinary score two. Two contacts form a compatible pair with the new source, contradicting the first restriction. Thus four is attained whenever the capacity permits it. When the crossing edge is unique, $`C`$ is a singleton for either labelling, giving all scores from four to the maximum.

For a bridge this also gives the interval assertion. In fact any score-two orientation in which the split edges all point the same way forces a Hamilton path through the cut, without assuming Hamilton paths in the parts. To see this, both ordinary scores are at most two. Both compatible scores are at least one, and by (1) their sum is at most two. Hence both compatible scores equal one. The two sides augmented with their sink or source have score at most two. The source observation gives a Hamilton order of each side starting at a contact, also when one side is a singleton. Joining the orders gives a Hamilton path of the full graph. Every orientation of a single crossing edge meets the direction condition after relabelling. Thus if score two occurs, traceability gives the interval. Otherwise the only possible score below four is three, which also leaves an interval.

For arbitrary nonempty contact sets the [compatible triple construction](ALL-FOUR.md) now gives the entire range from four, using the first restriction above. For score three when score two occurs see the [cut vertex](SINGLETON.md) and [contact endpoint](ENDPOINT.md) arguments.

## What Lean verifies

[GPSplitScore.lean](GPSplitScore.lean) proves (1). [GPSplitLow.lean](GPSplitLow.lean) proves the two restrictions when no Hamilton order of $`A`$ has an endpoint in $`Z`$. [GPSplit.lean](GPSplit.lean) verifies score four when the capacity permits it and proves the interval for two traceable parts joined by a bridge. For that bridge, `bridge_two_path` shows that score two forces a Hamilton path even without assuming the parts traceable.

The [cut vertex argument](SINGLETON.md) and the [contact endpoint argument](ENDPOINT.md) also have Lean proofs. See the [verification instructions](INTERVAL.md#lean-verification). Clear1nsight used OpenAI Codex for these arguments and the formalization.
