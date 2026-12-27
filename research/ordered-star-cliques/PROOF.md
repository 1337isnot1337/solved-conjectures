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
