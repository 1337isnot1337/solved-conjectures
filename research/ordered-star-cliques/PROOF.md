# Ordered stars in overlapping graphs

OpenAI Codex and Cinna Davis · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3313)

## 1. The exact bound

Let $`G_1,\ldots,G_s`$ be simple graphs on the same $`n`$ vertices. Each pair $`xy`$ has a palette $`C(xy)=\{i:xy\in E(G_i)\}`$. A coloring chooses one available color on each required pair. Write $`t(n,q)`$ for the number of edges of a balanced complete $`q`$-partite graph, allowing empty parts.

We say an ordered list $`w_1,\ldots,w_{q+1}`$ realizes the **ordered pattern** if there are distinct colors $`c_1,\ldots,c_q`$ with $`c_i\in C(w_iw_j)`$ whenever $`i\lt j`$. Its color classes are stars. Requiring this order is a restriction on the forbidden coloring. For instance, in a clique on four vertices one can direct a triangle cyclically, direct its three remaining edges toward the fourth vertex and give the edges out of each triangle vertex its own color. All three classes are stars of size two, and no vertex has a monochromatic star of size three.

**Theorem 1.** Let $`s\ge q\ge2`$. If the ordered pattern is absent, then
```math
 \sum_{i=1}^s e(G_i)\le s\,t(n,q).
 \tag{1}
```
Equality holds precisely when the graphs are all the same balanced complete $`q`$-partite graph.

In particular this proves [Conjecture 7.1 of Chen, Liu, Qi and Yang](https://arxiv.org/pdf/2511.17000v1#page=14), with $`q=r-1`$. Their [definition](https://arxiv.org/pdf/2511.17000v1#page=6) forbids any coloring of the clique in which the $`q`$ colors each form a star. Their Theorem 1.5 allows an additive $`sn`$ for large $`n`$. If one includes $`q=1`$, the forbidden graph is a single edge and (1) is immediate.

*Proof.* Put $`d(xy)=s-|C(xy)|`$. Starting with one vertex, keep appending vertices to a list. With $`j`$ vertices already on the list, an append is allowed if the new vertex has at least $`q-j+1`$ colors common to its pairs with the list. A list of length $`q+1`$ gives the ordered pattern in reverse order. Indeed, when choosing the color for the star to the $`j`$ earlier vertices, only $`q-j`$ colors have already been used. This is the backwards choice of colors in [the proof of Theorem 1.5](https://arxiv.org/pdf/2511.17000v1#page=7).

Stop when no append is possible, remove the resulting set $`S`$, and repeat. Each set has size $`h=|S|\le q`$. Each vertex $`x`$ still present just after removing $`S`$ satisfies
```math
 \sum_{v\in S}d(xv)
 \ \ge\ s-\left|\bigcap_{v\in S}C(xv)\right|
 \ \ge\ s-q+h
 \ \ge\ \frac{s}{q}h .
 \tag{2}
```
The last inequality uses $`(s-q)(q-h)\ge0`$. Write $`h_1,\ldots,h_b`$ for the sizes in removal order. Counting only pairs in different sets gives
```math
 \sum_{\{x,y\}}d(xy)\ge
 \frac{s}{q}\sum_{i\lt j}h_i h_j
 =\frac{s}{2q}\left(n^2-\sum_i h_i^2\right).
```
Write $`n=aq+\ell`$, $`0\le\ell\lt q`$. The sum of squares is at most $`aq^2+\ell^2`$. Moving one unit from the smaller to the larger of any two positive sizes below $`q`$ strictly increases it. Substitution gives
```math
 \sum_{\{x,y\}}d(xy)\ge
 s\left((q-\ell)\binom a2+\ell\binom{a+1}2\right),
```
which counts exactly the missing pairs of the claimed extremizer, with multiplicity.

Suppose equality holds. Each removed set has every internal pair full, meaning that all colors are present. For $`n\le q`$ every pair is full. Otherwise there is a full clique $`Q`$ of size $`q`$. We may run the procedure again, starting with this clique. It cannot be extended, and equality now implies $`\sum_{u\in Q} d(xu)=s`$ for each $`x\notin Q`$.

The $`q`$ palettes from $`Q`$ to $`x`$ have no system of distinct representatives. Otherwise put $`x`$ last, letting each vertex of $`Q`$ use its representative on all later pairs. By Hall's theorem some $`j`$ of the palettes have union of size at most $`j-1`$. They cost at least
```math
 j(s-j+1)=s+(j-1)(s-j)
```
missing incidences. Thus $`j=1`$, or $`j=s=q`$. In the latter case all palettes are the same set of $`q-1`$ colors. Put $`x`$ first, using one of those colors, then use the remaining $`q-1`$ colors of the full palette on $`Q`$. This too is forbidden. Consequently exactly one pair from $`x`$ to $`Q`$ is empty and the others are full.

Group each $`x`$ with its missing neighbor in $`Q`$. Within a group even one available color on a pair gives the ordered pattern by putting that pair last, preceded by the other $`q-1`$ vertices of $`Q`$. Thus all layers lie in a common complete $`q`$-partite graph. Equality in (1) forces balanced parts and every cross pair full. Conversely this system has no clique of size $`q+1`$ even in its union. $`\square`$

## 2. All near-extremal systems

For fixed $`s\ge q`$, call two systems close if the sum of the sizes of the symmetric differences of their layers is $`o(n^2)`$ as $`n\to\infty`$.

**Theorem 2.** Suppose the ordered pattern is absent and $`\sum_i e(G_i)=s\,t(n,q)-o(n^2)`$.

* If $`s>q`$, the system is close to $`s`$ copies of a balanced complete $`q`$-partite graph.
* If $`s=q`$, for some $`1\le h\le q`$ the system is close to $`h`$ copies of a balanced complete $`h`$-partite graph and $`q-h`$ complete graphs. The choice of layers and $`h`$ may depend on the system.

With $`h=q`$ in the first assertion, all these examples have the stated asymptotic size and avoid the pattern. Indeed, a star using a partite layer has its center at the last occurrence of its part in the order. The final vertex has no star, so at most $`h-1`$ such colors can be used.

### A random sample

We prove the second assertion first. It suffices to obtain the conclusion along a further subsequence of every sequence. Write $`d(xy)=q-|C(xy)|`$ as in Section 1.

First we may discard $`o(n)`$ vertices so that every remaining vertex has average incident $`d`$ at most $`1+o(1)`$, uniformly. Indeed, start with shortfall $`D=q\,t(n,q)-\sum_i e(G_i)`$. At current order $`k`$, delete any vertex of total layer degree less than
```math
 q\big(t(k,q)-t(k-1,q)\big)-\sqrt{D+n}.
```
Each deletion reduces the current nonnegative shortfall by more than $`\sqrt{D+n}`$. Thus at most $`\sqrt{D+n}=o(n)`$ vertices go. The assertion follows since $`t(k,q)-t(k-1,q)=k-\lceil k/q\rceil`$. By (1) the overall average of $`d`$ is at least $`1-o(1)`$. Hence the average incident $`d`$ of a uniformly random vertex tends to one in mean square.

Sample vertices uniformly without replacement. Passing to a diagonal subsequence, the probabilities of all finite arrays of sampled palettes converge. The limits are consistent and give a random palette on every pair of positive integers. One can generate the array by drawing each next row from the finite conditional probabilities given the earlier rows. Its law is invariant under finite permutations of the integers. Almost surely the ordered pattern is absent, since there are countably many finite tuples to consider.

Two elementary facts about this array will be useful.

1. Almost surely each vertex has average incident $`d`$ tending to one along the initial segments of lengths $`2^j`$. For a fixed vertex, the mean square deviation of the average over $`k`$ other vertices from one is at most $`q^2/k`$. This follows in the finite samples by conditioning on the vertex, using the variance bound for sampling without replacement and then taking the limit. The bounds are summable for dyadic lengths, proving the assertion.
2. Almost surely every finite configuration that occurs with some vertices fixed occurs again with the other vertices outside any prescribed finite set. For fixed indices and a prescribed finite palette array, put the free indices in the first of infinitely many disjoint ordered blocks of the same size, disjoint from the fixed indices. The indicators of realizing the array on these blocks are exchangeable. The event that just finitely many blocks succeed and the first is among them has probability zero. For any $`M,N`$, the probability of success in the first block and at most $`M`$ successes overall is at most $`M/N`$, by symmetry among the first $`N`$ blocks. Take a countable union over $`M`$, indices and arrays.

### Missing colors at a flexible set

For $`1\le k\le q+1`$, call a set of $`k`$ vertices **flexible** if for any choice of $`k-1`$ colors it has an ordering realizing the ordered stars in precisely those colors. Singletons are flexible. An outside vertex with at least $`q-k+1`$ colors common to all its pairs with the set gives a flexible set of size $`k+1`$. Put that vertex first, using a common color among the $`k`$ prescribed colors. No flexible set has size $`q+1`$.

If a flexible set $`S`$ of size $`k`$ has no such extension, each exterior $`x`$ satisfies $`\sum_{v\in S}d(xv)\ge k`$. In fact almost surely
```math
 \sum_{v\in S}d(xv)=k
 \quad\text{for every such }S\text{ and every }x\notin S.
 \tag{3}
```
To see this, fix the indices in $`S`$ and let $`E`$ be the event that the set is flexible and has no such extension. For any exterior index, the expectation of the sum multiplied by $`\mathbf{1}_E`$ is the same by symmetry. Averaging over dyadic initial segments and using fact 1 and bounded convergence gives $`k\Pr(E)`$. This forces equality on $`E`$ for each index. All assertions hold simultaneously by countability.

At least $`k`$ distinct colors are missing from at least one of the pairs to $`S`$, so (3) makes their sets of missing colors disjoint. This gives the following rule even for flexible sets with extensions.

**Disjointness rule.** For any flexible set $`S`$ and exterior $`x`$, no color is missing on two pairs from $`x`$ to $`S`$.

Indeed, keep extending $`S`$ by the common-color criterion. By fact 2 we can always avoid $`x`$ if an extension exists. After at most $`q-|S|`$ steps we have a set to which (3) applies.

### A largest list

Choose a longest list $`b_1,\ldots,b_h`$ of distinct vertices satisfying
```math
 \sum_{j\lt i}d(b_i b_j)\le i-2\qquad(2\le i\le h).
 \tag{4}
```
The common-color criterion shows that each prefix is flexible, so $`h\le q`$. For any exterior vertex the sum of its deficits to the list is at least $`h`$, by maximality. As in (3), it equals $`h`$ everywhere. Here one uses the event that the specified list satisfies (4) and is longest. This event too is invariant under permutations of the exterior indices.

From now on we work in an outcome satisfying these probability-one conclusions. Suppose $`h\ge2`$ and let $`y=b_h`$. It has at least one full pair to the preceding vertices by (4). It also has a neighbor $`x`$ with $`d(xy)\ge2`$. Indeed, on the event that all deficits incident with a specified vertex are at most one, the averaging argument in (3) forces all of them to be one, almost surely. We impose this further probability-one condition for all vertices.

For **every** $`x`$ with $`d(xy)\ge2`$,
```math
 d(xz)=d(yz)\qquad(z\notin\{x,y\}).
 \tag{5}
```
By fact 2 take a longest list with the given palettes ending at the same $`y`$, avoiding $`x,z`$. Its deficit sum at $`x`$ equals $`h`$. Thus replacing $`y`$ by $`x`$ preserves (4), since the preceding vertices cost at most $`h-2`$. Comparing the two sums at $`z`$ proves (5).

Let $`Y`$ consist of $`y`$ and all vertices with deficit at least two to $`y`$. It is infinite by fact 2. By (5) all its pairs have the same deficit $`\Delta\ge2`$ and its vertices have identical deficits to every outside vertex. No earlier list vertex is in $`Y`$. Otherwise replace it and $`y`$ by any two fresh members of $`Y`$, preserving (4). Two can be chosen to miss the same color to a fixed further member of $`Y`$, contradicting the disjointness rule.

Consequently $`y`$ has deficit at most one to each earlier vertex, and
```math
 \Delta+\sum_{i\lt h}d(yb_i)=h
```
by evaluating the list at another member of $`Y`$. We show that $`\Delta=h`$. Suppose $`\Delta\le h-1`$. Keeping the prefix fixed, choose two members $`u,v`$ of $`Y`$ with identical palettes to every prefix vertex and both missing the same color to a further fixed vertex of $`Y`$. This is possible by the pigeonhole principle. The prefix together with either member still satisfies (4).

The prefix together with **both** members is flexible. To verify this, prescribe any $`h`$ colors and use the order
```math
 b_{h-1},\ldots,b_1,u,v.
```
Reserve a prescribed color on $`uv`$, possible since $`\Delta\le h-1`$. If $`b_1u,b_1v`$ miss a prescribed color, reserve that one. It is available on $`uv`$ by the disjointness rule at $`v`$ for the prefix together with $`u`$. For $`i`$ descending from $`h-1`$ to 2 the star at $`b_i`$ lacks at most $`i-1`$ colors by (4) and the identical palettes to $`u,v`$. At most $`h-1-i`$ of the $`h-1`$ unreserved colors have been used, so there is a choice. The last unreserved color works at $`b_1`$. Flexibility contradicts the common missing color at the further vertex. This proves $`\Delta=h`$ and all pairs from $`y`$ to the prefix are full.

Moving this last vertex to the front preserves (4), so we can repeat the argument with each list vertex last. In particular the list is a full clique $`Q`$.

### The partition and the palettes

Each $`u\in Q`$ has an infinite class $`Y_u`$ as above with internal deficit $`h`$ and full pairs to $`Q\setminus\{u\}`$. The classes are disjoint. All pairs between classes are full by (5).

If $`x`$ lies in none of them, its deficit to each vertex of $`Q`$ is one, since the sum is $`h`$. The same holds for every choice of representatives. The missing colors at $`x`$ are distinct by the disjointness rule. For $`h=q`$ this is impossible by the Hall argument in Section 1. For $`2\le h\lt q`$, double one representative by taking two vertices $`u,v`$ of its class with the same missing color to $`x`$, both also missing a common color to a further vertex of that class. Again this uses only the pigeonhole principle.

These $`h+1`$ representatives together with $`x`$ are flexible. Among any $`h+1`$ prescribed colors reserve one for $`uv`$, whose deficit is $`h`$. Put all the single representatives first, then $`x,u,v`$. The first $`h`$ stars each exclude only one color, with all exclusions distinct. They can take the $`h`$ unreserved colors by Hall's theorem, since each list has size at least $`h-1`$ and their union has size $`h`$. This violates the disjointness rule at the further vertex. Thus the classes exhaust the array.

If $`h=q`$, the internal palettes are empty. For $`2\le h\lt q`$, take two vertices in each of two classes and one in every other class. If the doubled pairs have different palettes, this set is flexible. Indeed, each of the two palettes meets any prescribed set of $`h+1`$ colors, and their union misses at most $`h-1`$ colors, so we can use distinct prescribed colors on the two pairs. Put one member of each doubled class first, using those colors on their stars, and finish on a full clique of size $`h`$. Now fix in the first class two vertices missing a common color to a third member of that class. By disjointness every pair in the second class must have exactly the palette of the fixed pair. Reversing the roles of the classes proves that all internal pairs have the same palette of size $`q-h`$.

If $`h=1`$, all pairs have positive deficit, so all have deficit one by (3) on singletons. Take $`3q`$ vertices missing the same color $`c`$ on every pair, by Ramsey's theorem. Any outside vertex has $`c`$ available to at most $`q-1`$ of them, or it could go first in the forbidden pattern. If $`c`$ occurs on any pair, put this pair last and precede it by $`q-1`$ of the $`3q`$ vertices, avoiding the endpoints and all their neighbors in color $`c`$. These earlier stars can use the other $`q-1`$ colors, a contradiction. This proves the same description with one class.

### Returning to finite graphs

In every case the proportion of each class along the dyadic initial segments tends to $`1/h`$, by fact 1 applied at a member of the class. Choose a value of $`h`$ and an internal palette $`P`$ for which there is positive probability that the first $`2h`$ indices form $`h`$ specified pairs with palette $`P`$ of size $`q-h`$, all other pairs among them full. Such a choice exists by the description just proved, countability and symmetry. These anchor pairs determine the classes, since the size of their nonfull palette determines $`h`$.

Condition on this anchor event. Each further vertex has palette $`P`$ to both anchors of one class and full pairs to all other anchors. Each class has conditional probability $`1/h`$ and two further vertices both belong to any one specified class with conditional probability $`1/h^2`$. These statements follow by averaging over one or two distinct indices in dyadic segments, using symmetry and bounded convergence. Every further pair has the palette prescribed by the classes.

In the finite systems, condition on the same event for uniformly sampled anchors. The expected fraction of unclassifiable vertices and the expected fraction of incorrectly colored pairs of classified vertices both tend to zero. The expected squared deviation of each class proportion from $`1/h`$ also tends to zero, by the one- and two-vertex probabilities just computed. All these limits concern at most $`2h+2`$ indices. Select anchors with the sum of these errors tending to zero. Assign the exceptional vertices, restore discarded vertices and balance the parts by moving $`o(n)`$ vertices. The total number of layer edits is $`o(n^2)`$, as claimed.

Finally let $`s>q`$. Every restriction to $`q`$ layers is near extremal by (1) and averaging, since the number of restrictions is fixed. Comparing restrictions differing in just one layer shows that every layer has density $`1-1/q+o(1)`$. Thus in each restriction the conclusion for $`s=q`$ must have $`h=q`$, since otherwise one layer has density tending to one along a subsequence. Any two layers occur together in some restriction, so a single balanced partition works for all. $`\square`$
