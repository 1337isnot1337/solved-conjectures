# General position spectra of cycles with independent copies

Let $`G`$ be obtained from a cycle of length $`m\ge 4`$ by replacing any pairwise nonadjacent positions by nonempty independent sets of arbitrary sizes. Each vertex in such a set has the original two neighbours of its position. All positions not replaced remain single vertices.

**Interval theorem.** The general position numbers of the orientations of $`G`$ form an integer interval. Its upper endpoint is $`n`$ for even $`m`$ and $`n-1`$ for odd $`m`$, where $`n=|V(G)|`$. If every position has size at most two, the lower endpoint is two. The [minimum formula](CYCLE-MINIMUM.md) gives the lower endpoint for all other sizes.

This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878). It extends the cycle calculation of [Chandran et al., Theorem 4.25](https://arxiv.org/pdf/2604.15909v1#page=23) and uses Cinna Davis’s [argument for redundant copies](BIPARTITE.md#redundant-profiles-of-a-twin-class). [Chandran et al., Theorem 4.12](https://arxiv.org/pdf/2604.15909v1#page=19) gives nontraceable graphs attaining two by means of parallel paths. The case $`m=4`$ here is complete bipartite. For length at least six the graph need not be complete multipartite or traceable.

## The first scores

Write $`g(D)`$ for the largest size of a set meeting every shortest directed path in at most two vertices. Such a set is in general position. It suffices to check shortest paths between its members, since a subpath of a shortest path is shortest. Let $`M`$ be the largest position size. Keep one representative per position, so there are $`d=n-m`$ extra copies. We may assume $`d\gt 0`$ by the pure cycle result.

Two vertices of the same position with the same incoming and outgoing neighbours can replace one another on any shortest path with endpoints outside the pair. More precisely, deleting one preserves all distances on the remaining vertices. A path through the deleted vertex can use the other one instead, producing a walk of the same length, and deletion cannot shorten distances. Making the deleted vertex a source when putting it back also preserves the remaining distances. General position on those remaining vertices depends only on those distances, via the finite equality $`d(x,y)+d(y,z)=d(x,z)`$ for distinct vertices in some order. Thus making such a copy a source changes the score by at most one.

Start with a minimum-score orientation. At the largest position keep one vertex for each pattern with one incoming and one outgoing arc. Make every other vertex there a source, one by one. Each changed vertex either has a retained copy with its old pattern or was a sink. A sink, like a source, cannot occur internally, so changing a sink to a source also preserves distances elsewhere. There are at most two retained vertices. The resulting sources at that position together with both its neighbours are in general position. A source is never internal and it points directly to both neighbours. The score has therefore reached at least $`(M-2)+2=M`$.

Now direct all edges around the cycle in one direction. This gives score $`M`$ since $`M\ge 2`$. A position is in general position. Every three vertices at distinct positions lie on a shortest directed segment, since every arc advances one position. Two at a common position and one elsewhere lie on a shortest full lap between the two copies. These facts also show that a triple from a single position cannot be collinear.

Starting with this orientation, make every extra copy a source, one at a time. Each still agrees with its representative until changed, since different enlarged positions are nonadjacent. The final score is at least $`d+1`$ by taking the sources and any one representative. These two sequences, each changing the score by at most one per step, together realize every integer from the minimum through $`d+1`$.

## The next two scores

Number the representatives $`x_0,\ldots,x_{m-1}`$ in cyclic order and direct them as the long path

```math
x_0\to x_1\to\cdots\to x_{m-1}
```

with the shortcut $`x_0\to x_{m-1}`$. Make every extra copy a source. The long path minus either endpoint is geodesic. Hence at most three representatives can be selected, and selecting three requires both endpoints.

For $`d+2`$, take position $`m-1`$ enlarged. A source there reaches $`x_{m-1}`$ by a two-edge geodesic through $`x_0`$, forbidding the selection of all sources together with three representatives. For equality take all the extra copies and $`x_1,x_{m-1}`$. No shortest route from an extra copy to $`x_{m-1}`$ goes through $`x_1`$. The only possible approaches to $`x_1`$ come from $`x_0`$ or from a copy at position 2 or 0. From $`x_0`$ there is the shortcut, from position 2 one may go straight to $`x_3`$ and then follow the long path, and from position 0 there is a direct edge. This proves equality.

For $`d+3`$, take position 0 enlarged instead. Positions 1 and $`m-1`$ are singletons, so $`x_0`$ is itself a source. Add it to the set just used. Its direct edges to $`x_1,x_{m-1}`$ show this larger set is in general position.

## All remaining scores

For $`4\le t\le m`$ we seek $`d+t`$, omitting $`t=m`$ when $`m`$ is odd. Put $`\ell=m-t+1`$. Direct

```math
x_0\to x_1\to\cdots\to x_\ell.
```

Call the other route around the cycle from $`x_0`$ to $`x_\ell`$ the complementary path. It has $`t-1`$ edges. In each construction all extra copies will be sources or sinks, and the complementary path is not directed from $`x_0`$ to $`x_\ell`$. Thus the displayed path is geodesic and the score is at most $`n-(\ell+1)+2=d+t`$.

**Even $`t`$.** Choose position 0 enlarged, so position 1 is a singleton. Alternate the edges on the complementary path starting out of $`x_0`$ and ending into $`x_\ell`$. Its $`t`$ vertices are all sources or sinks among representatives. Give each extra copy on this path the same source or sink status as its representative. Give all other extra copies source status. There is no conflict because enlarged positions are nonadjacent. The $`t`$ designated representatives remain sources or sinks in the full graph. In particular position 1 gives no extra arc into $`x_0`$, and any extra copy at $`\ell-1`$ points into $`x_\ell`$. All $`t+d`$ sources and sinks are in general position.

**Odd $`t\ge5`$.** We have $`\ell\ge2`$. Choose the numbering so that positions $`1`$ and $`\ell+1`$ are singletons. If more than half the positions are singletons, their set meets its cyclic translate by $`\ell`$. Otherwise $`m`$ is even, the singletons alternate with the enlarged positions, and $`\ell`$ is even.

Alternate the edges along $`x_0,x_{m-1},\ldots,x_{\ell+1}`$ beginning out of $`x_0`$. This path has odd length $`t-2`$, so it ends into $`x_{\ell+1}`$. Direct the remaining edge $`x_{\ell+1}\to x_\ell`$. Give the copies on the alternating path the same source or sink status as their representatives there. Make all other extra copies sources.

Select the vertices of the alternating path, $`x_1`$, and every extra copy. Within this set every vertex is a source or sink. Indeed $`x_1,x_{\ell+1}`$ are sinks within the set, and any extra copy not on the alternating path can only meet these two selected representatives. Every boundary edge points out of the set. This follows from the edges $`x_1\to x_2`$ and $`x_{\ell+1}\to x_\ell`$, the source status of the interior copies, and the singleton condition at positions $`1,\ell+1`$. Therefore paths between selected vertices stay in the set and have no internal vertex. This gives the required $`d+t`$.

For odd $`m`$, a score of $`n`$ would force the entire orientation to be transitive, as a directed two-edge path without a forward shortcut is shortest. On the induced odd cycle of representatives this would require sources and sinks to alternate, which is impossible. This proves the theorem.

## Examples with unbounded minimum path cover

For $`h\ge3`$ take a cycle of length $`2h`$ and double every other position. The cyclic orientation has score two. The bipartition has sizes $`2h`$ and $`h`$, so at least $`h`$ vertex-disjoint paths are needed to cover the vertices, including singletons if desired. Exactly $`h`$ suffice, using each singleton between the two copies of the preceding position. Thus even graphs attaining the smallest possible score can require arbitrarily many disjoint paths.

## Lean verification

[GPCycleInterval.lean](GPCycleInterval.lean) proves the interval and its upper endpoint. `cycle_spectrum_of_surjective` takes a surjection onto the positions and the adjacency and size conditions. [GPCycleCover.lean](GPCycleCover.lean) proves the exact path count and spectrum $`[2,3h]`$ for the alternating family in `alternating_spectrum`. See the [replay instructions](INTERVAL.md#lean-verification) and [lower endpoint](CYCLE-MINIMUM.md).
