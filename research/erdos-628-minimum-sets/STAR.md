# Why double-critical edges at a single vertex do not suffice

**Source update, 29 December 2026.** [Obinna Okechukwu’s preprint](https://hexagonmath.org/pdf/2612.10134v1#page=3) proposes counterexamples to the split $`(2,k-1)`$ in general graphs and identifies a conflict with [Dharmarajan and Ramachandran](https://doi.org/10.1142/S1793830922501336). The [verification notes](https://github.com/obinnaokechukwu/math-results/blob/c02957b103095789683111041fe31bdb44a5724b/results/double-critical-conjecture/README.md) describe which statements were checked. We have not resolved the conflict.

[Köksal Berkay Denktaş](https://zenodo.org/records/25595063/files/Denktas%20-%20Double-Critical%20Edge%20Graphs%20-%20Two%20Conjectures%20Disproved.pdf#page=1) studies the graph formed by all double-critical edges and reports that its minimum degree can grow without bound at fixed chromatic number. Large degree there still allows edges of the original graph to be absent. Our proposition concerns all edges at one vertex and the chromatic number of its neighborhood.

OpenAI Codex and Cinna Davis · 27 December 2026

For a graph of chromatic number $`k`$, an edge is double-critical if deleting its two endpoints leaves chromatic number $`k-2`$. The case $`s=2`$ of Erdős problem 628, <https://www.erdosproblems.com/628> and <https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1>, asks whether every finite simple graph with $`\chi(G)\gt\omega(G)`$ has an edge that is not double-critical. This note concerns a possible local approach. The original question is tracked in <https://github.com/1337isnot1337/solved-conjectures/issues/546>.

**Proposition.** There are vertex-critical graphs with $`\alpha(G)=3`$ and $`\chi(G)=\omega(G)+2`$ having a vertex $`v`$ such that **every edge at** $`v`$ **is double-critical**, yet $`\chi(G)-1-\chi(N(v))`$ is arbitrarily large. In these examples some edges away from $`v`$ are not double-critical.

Here is the obstruction to a local proof. Put $`H=G-v`$ and $`J=N_G(v)`$. When $`G`$ is vertex-critical and every edge at $`v`$ is double-critical, $`J`$ is exactly the set of vertices whose deletion lowers $`\chi(H)`$. Indeed a nonneighbor can share a color with $`v`$, so deleting both costs at most one color. Also every optimal coloring of $`H`$ uses all its colors on $`J`$, or we could color $`v`$ for free. Our examples show that even together these two facts need not make $`\chi(J)`$ close to $`\chi(H)`$.

## Construction

Let $`m`$ be an odd positive multiple of three and set $`2b+1=9m`$. On a cycle of length $`9m`$ mark every third vertex. Denote the $`3m`$ marks by $`a_0,\ldots,a_{3m-1}`$ in cyclic order. In each successive block of nine marks, form three triples using the following indices relative to the start of the block.
```math
 \{0,2,4\},\qquad \{1,3,6\},\qquad \{5,7,8\}.
```
Add the three edges of a triangle on each triple to obtain $`F`$. Use its complement as the graph on $`J`$.

Add a clique $`Y`$ of order $`b`$. For each mark $`a_i`$ give it a distinct representative in $`Y`$. This representative is adjacent to all marks except $`a_i`$. Add three more vertices of $`Y`$ as reserves, one for each position in the displayed triples when ordered as written. Each reserve is adjacent to all marks except those in its position in each triple. This is possible since $`b\ge3m+3`$. All other vertices of $`Y`$ see every mark. No vertex of $`Y`$ sees an unmarked vertex of $`J`$. Finally add $`v`$ adjacent exactly to $`J`$.

In particular each vertex of $`Y`$ misses at most one mark in each triple. Even after one vertex of $`Y`$ is deleted we can still assign distinct representatives nonadjacent to their own marks, by replacing a lost representative with the corresponding reserve.

## Colors on the cycle complement

The only triangles of $`F`$ are the added triples. The two neighbors of an unmarked point on the cycle are nonadjacent in $`F`$, and the marks induce just the disjoint triangles. Hence colors on $`J`$ have size at most three. At most $`m`$ colors are triples, and $`\chi(J)=4m`$. Indeed $`9m`$ vertices need at least $`(9m-m)/2`$ colors, attained with the $`m`$ triples and the $`3m`$ pairs of unmarked points between successive marks.

Call a color special if it contains at least two marks. No vertex of $`Y`$ can receive a special color, since the two marks belong to the same added triangle. We will use two observations.

* Every coloring of $`J`$ with at most $`b`$ colors has at least two special colors. Otherwise, to cover $`2b+1`$ vertices there must be exactly one triple and all remaining classes must be pairs of cyclically consecutive vertices. But the first two marks of the removed triple are six cycle edges apart, with no other removed vertex between them. The five vertices between them cannot be paired.
* With at most $`b-1`$ colors there are at least three triple classes by counting vertices. These colors are all special.

There is also a coloring with $`b`$ colors and exactly two special colors. Use the first triple $`\{a_0,a_2,a_4\}`$ and the pair $`\{a_1,a_3\}`$ from the second triple. The five removed points have odd successive cyclic distances, four of length three and one of length $`9m-12`$. Pair all remaining points consecutively along the resulting even paths.

## Verifying the critical edges

For any $`j\in J`$, pair the $`2b`$ remaining cycle points consecutively along the path obtained by deleting $`j`$. Give the pairs distinct colors. A pair containing a mark can share its color with that mark's representative in $`Y`$. Use the other colors on the remaining vertices of $`Y`$ arbitrarily. This gives $`\chi(H-j)=b`$, with the lower bound from the clique.

No coloring of $`H`$ with at most $`b+1`$ colors can use only $`b`$ or fewer colors on $`J`$. Two special colors would leave at most $`b-1`$ colors for $`Y`$. Thus $`\chi(H)=b+1`$ by adding $`j`$ back, and $`\chi(G)=b+2`$ by adding $`v`$. All edges $`vj`$ are double-critical.

Deleting any $`j`$ from $`G`$ permits $`b+1`$ colors by the path coloring and a fresh color on $`v`$. To delete any one vertex of $`Y`$, take the coloring of $`J`$ with exactly two special colors just constructed. Put the surviving $`b-1`$ clique vertices on the $`b-2`$ ordinary colors and one extra color, assigning representatives to all ordinary colors containing a mark. The extra color can be shared with $`v`$. This proves vertex criticality.

In contrast, after deleting two vertices of $`Y`$, a $`b`$-coloring would have to use at most $`b-1`$ colors on $`J`$ because of $`v`$. Three special colors leave too few colors for the remaining $`b-2`$ clique vertices. Thus every edge of $`Y`$ fails to be double-critical.

Finally, a clique meeting both $`Y`$ and $`J`$ uses only marks on the $`J`$ side and excludes their distinct representatives on the other side. A clique avoiding $`Y`$ has at most $`4m+1\le b`$ vertices. Hence $`\omega(G)=b`$. An independent triple in $`J`$ cannot be enlarged, and an independent set containing $`v`$ has size at most two. Since $`Y`$ is a clique, $`\alpha(G)=3`$. The claimed gap is
```math
 \chi(G)-1-\chi(N(v))=b+1-4m=\frac{m+1}{2}.
```
This completes the proof. $`\square`$
