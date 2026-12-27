# Clique blowups with disjoint base triads

OpenAI Codex and Cinna Davis

We use the notation and reduction in Theorem 1 at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/PROOF.md>.

Let $`B`$ be prismatic. Replace every $`v\in V(B)`$ by a nonempty independent set $`F_v`$ of size $`w_v`$, with all edges between fibres of adjacent vertices and none otherwise. Write $`H`$ for the resulting graph. Its complement $`G`$ is an ordinary clique blowup of the antiprismatic graph $`\overline B`$.

**Theorem 2.** Suppose the triangles of $`B`$ are pairwise vertex-disjoint. For every choice of positive integer multiplicities and every pair of integers $`s,t\ge2`$ with $`\chi(G)=k=s+t-1>\omega(G)`$, the graph $`G`$ has an $`(s,t)`$-split.

The hypothesis concerns the base. Triangles of $`H`$ can overlap. The first part of the proof works without any restriction on how the triangles of $`B`$ meet.

## 1. The reduction for arbitrary multiplicities

**Lemma.** If an ordinary clique blowup of an antiprismatic graph fails to admit the prescribed split, every vertex-critical induced subgraph of chromatic number $`k`$ is double-critical.

Assume $`s\le t`$ and pass to such a subgraph. Keep the same notation and discard empty fibres. The restricted base remains prismatic. Every triangle of $`H`$ uses three distinct fibres and dominates $`H`$. In fact another copy over one of its vertices sees the other two. A vertex over any other base point sees exactly one of the three. Thus $`G`$ is claw-free with independence at most three. As in Section 1 of Theorem 1 we may assume $`H`$ contains a triangle, $`n=|V(G)|\ge2k-1`$ and $`\delta(G)\ge k-1`$. At $`s=2`$ the lemma is immediate. For $`s\ge3`$ the same Chudnovsky–Seymour and Longbrake–Tariq bounds give $`\omega(G)\le k-s`$ and $`k\ge5s-3`$.

Take $`x\in F_v`$. If $`v`$ belongs to no triangle of $`B`$, its neighbourhood in $`B`$ is independent, giving $`d_H(x)\le k-s`$. Otherwise take a triangle $`vab`$ of $`B`$. Partition the $`G`$-neighbours of $`x`$ according to whether they see a representative of $`a`$ or of $`b`$ in $`H`$. Further copies of $`v`$ see both, so assign them arbitrarily. Each part in $`H`$ lies in an independent blowup of a matching and isolated vertices, and hence is bipartite. Thus $`x`$ belongs to an $`s`$-clique $`Q`$ in $`G`$ by the same $`(k-1)/4`$ estimate. We may replace other members by copies of $`v`$ until $`Q`$ contains $`\min(s,w_v)`$ copies, since these have identical external neighbours.

Colour $`G-Q`$ with $`k-s`$ colours. A class with two $`H`$-neighbours of $`x`$ must have size three, since otherwise it could absorb $`x`$. Its base triangle must contain $`v`$, by prismacity of $`B`$. Such a class contains exactly two neighbours of $`x`$ and uses a remaining copy of $`v`$. It follows that
```math
d_H(x)\le k-s+\max(0,w_v-s).
```
If either endpoint fibre of a $`G`$-edge has size at least $`s`$, extend the edge to an $`s`$-clique by adding copies in that fibre. This works also when both endpoints lie in it. Otherwise the common neighbourhood in $`G`$ has size at least $`2s-3`$ by the degree bound. It contains no triad by claw-freeness, so we may join the edge to a subset inducing an $`(s-2)`$-chromatic graph as in Theorem 1. Either way the edge alone costs two colours. This proves the lemma.

## 2. Ordering disjoint base triangles

Now suppose the triangles of $`B`$ are pairwise disjoint and there is no split. Use the double-critical restriction above. If there is a single base triangle, any one of its fibres meets every triangle of $`H`$. A singleton fibre is impossible. Delete its point and a $`G`$-neighbour and colour the remainder with $`k-2`$ colours. At least $`n-2k+2\ge1`$ classes of size three must survive. For a larger fibre apply CFP 5.5, <https://arxiv.org/pdf/1309.1020#page=10>, to the claw-free base $`\overline B`$. Deleting the corresponding base vertex leaves independence exactly two, witnessed by the other two points of the triangle. Our ordinary blowup is reduced in the sense of CFP because there are no changeable pairs. Their lemma says deleting two copies costs at most one colour, a contradiction.

Suppose there are $`m\ge2`$ base triangles. They admit an order $`T_1,\ldots,T_m`$ and labels in $`\mathbb Z/3\mathbb Z`$ such that the matching in $`B`$ from earlier to later advances labels by one. To see this, fix one triangle and first give every other triangle the labels induced by its matching to that triangle. Between any two others the matching is a derangement. A fixed point would form a further triangle through a point of the first one. Every derangement of three labels shifts them by one in one of the two directions. Orient each pair in the direction of the positive shift. A directed triangle would yield a further triangle of $`B`$ by following one label through three increments. The tournament is therefore transitive. Order it accordingly, put the first triangle at the start and decrease its labels by one.

Each base vertex outside these triangles sees one label on each. A later label cannot equal an earlier one plus one, since those two neighbours would be adjacent and make another triangle. Thus if the sequence starts at $`a`$, it can only use $`a,a-1`$, and cannot return to $`a`$ after dropping. Assign each copy of the vertex to the gap of the drop, or to the combined outer gap if the sequence is constant.

## 3. Counting copies

Choose one representative of every base triangle vertex. For consecutive representative triangles use the three $`G`$-edges joining label $`a`$ to $`a-1`$. For the first and last use the three joining equal labels. Even when $`m=2`$ these are two different sets of edges.

In each sum of three common $`G`$-neighbour counts, the six endpoints contribute zero. **Every other copy of an endpoint contributes once.** Indeed, on its own triangle it sees in $`G`$ just its own representative, and it also sees the representative paired with that point on the opposite triangle. Every copy on a third triangle contributes once by the ordered matching rule.

An off-triangle copy seeing labels $`r,q`$ in $`H`$ contributes twice exactly when $`r=q+1`$ in an internal sum, or $`r=q`$ in the outer sum. In all other sums it contributes once. Hence each sum is $`n-6`$ plus the weight in its designated gap. By double criticality and the recolouring argument in Theorem 1 it is at least $`3(k-2)`$. Each gap has weight at least $`d=3k-n\ge0`$.

Let $`W`$ be the total weight on base triangle vertices. Only copies over those vertices can occur in three-vertex colour classes. After deleting the endpoints of any edge there must be at least $`n-2k+2`$ such classes, so $`W\ge3(n-2k+2)`$. Summing over the gaps yields
```math
2d\le md\le n-W\le n-3(n-2k+2)=2d-6.
```
This proves Theorem 2.

## 4. An example outside the ordinary and quasi-line classes

Take $`m\ge2`$ disjoint triangles with the ordered matchings above. Add a five-cycle whose vertices are labelled $`0,1,2,0,1`$ in cyclic order, and a vertex $`z`$ labelled zero with no neighbours on the five-cycle. Each of these six vertices sees exactly the point of its own label on each triangle. There are no other edges.

The only triangles of this base are the original $`m`$. A triangle crossing three original triangles would need two successive increments of one to equal one modulo three. A vertex outside the original triangles sees only one point on each, and its chosen points in different triangles have equal labels and hence miss one another. Adjacent cycle vertices have distinct labels. This also verifies prismacity by the prescribed matching and projection rules.

Give each original triangle vertex weight $`h\ge2`$ and all six other vertices weight one. The resulting $`H`$ fails the one-neighbour condition, since another copy of a triangle vertex sees two points of the triangle. Also $`G`$ is not quasi-line. The neighbourhood of $`z`$ in $`G`$ contains the complement of the five-cycle, which cannot be covered by two cliques.

A clique of $`G`$ contains at most $`h`$ points from each original triangle's fibres, at most two cycle points and possibly $`z`$, giving $`\omega(G)\le mh+3`$. Assign cost $`1/3`$ to each copy over the original triangles, $`1/2`$ to each cycle vertex and $`2/3`$ to $`z`$. Every clique of $`H`$ has cost at most one, so
```math
\chi(G)\ge\left\lceil mh+\frac52+\frac23\right\rceil=mh+4.
```
Equality follows by partitioning the triangle fibres into $`mh`$ triangles of $`H`$, covering the cycle with two edges and a singleton, and putting $`z`$ alone. Thus the strict chromatic gap holds for arbitrarily large multiplicities.
