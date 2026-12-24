# Degree-two contacts and dense odd cores

**Partial result for [Gallai's path decomposition conjecture](README.md).**

Let $`G`$ be a minimum-order, minimum-edge counterexample, and let $`x`$ have degree two. Its neighbors $`u,v`$ are adjacent by the [suppression reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample). Put $`H=G-x`$. Then $`G`$ has even order $`2k`$ and $`p(H)=k`$: otherwise partition $`H`$ inductively and add the ear $`u-x-v`$ as one path. Remove just one of the two edges at $`x`$. The resulting connected same-order graph is smaller in edge count, and its path partition into at most $`k`$ paths must attach the remaining leaf edge to an endpoint of an optimum of $`H`$. A singleton leaf edge would leave fewer than $`k`$ paths for $`H`$. Thus either port can separately be exposed in an optimum.

If two different paths of one optimum end at the two respective ports, extend the two paths to $`x`$. If one path ends at $`u`$ and avoids $`v`$, extend it along the whole ear. Both contradict minimality. Hence all ending paths at either port in an optimum pass through the opposite port. Mixed parity in $`H`$ is impossible: expose the even-degree port on at least two ending paths, and the odd-degree port has an endpoint in every partition, allowing distinct ending paths.

## The support chord is not a bridge

Suppose $`uv`$ is a bridge of $`H`$. The ports have the same parity in $`H`$ by the preceding argument.

If both degrees are even, each port has odd degree in its component of $`H-uv`$. Partition each component inductively. Each partition has a path ending at its port. Joining these two paths across $`uv`$ saves one path, enough to add the ear $`u-x-v`$. The two orders sum to $`2k-1`$, so their ceilings sum to $`k`$.

If both degrees are odd, each optimum of $`H`$ has a path joining the ports, since both are exposed and distinct ending paths are impossible. The bridge forces this path to be the single edge $`uv`$. By connectivity and $`|V(H)|\ge3`$, some other path $`Q`$ meets a port, say $`u`$. It avoids $`v`$ because it avoids the bridge. Split $`Q`$ at $`u`$, allowing a half of length zero. From the first half continue along $`uv`$ and from the other along $`u-x-v`$. These two simple paths replace $`Q`$ and the singleton while covering the ear. Both parity cases contradict $`p(G)>k`$.

This excludes degree one at either port in $`H`$. Finally suppose a port, say $`u`$, has degree two in $`H`$, with other neighbor $`w`$. Since $`uv`$ is not a bridge, deleting $`u`$ leaves $`H-u`$ connected. If $`vw`$ is absent, add it to $`H-u`$, use an inductive partition on $`2k-2`$ vertices, replace $`vw`$ in its covering path by $`v-x-u-w`$, and cover $`uv`$ separately. If $`vw`$ is present, in the partition of $`H-u`$ replace that edge by $`v-u-w`$ and add a path $`w-v-x-u`$. Both give at most $`k`$ paths in $`G`$. Thus the two neighbors of $`x`$ have the same degree parity in $`G`$. Either both degrees are even and at least four, or both are odd and at least five.

## Correction of 24 December 2026

An earlier argument invoked [Arumugam, Hamid and Abraham, Lemma 18](https://doi.org/10.1155/2013/721051) to exclude odd degrees at both ports in $`H`$. We withdraw that exclusion. The inference used here was that a cycle $`C`$ and an edge-disjoint path $`Q`$ meeting it can always be partitioned together into two simple paths if some cycle vertex lies outside $`Q`$. The following examples disprove that inference, even if $`Q`$ must contain the chord joining the neighbors of the omitted vertex in the second example.

Use vertices $`0,\pm1,\ldots,\pm m`$. Each row gives consecutive vertices of the indicated walk.

```text
m = 5
C   0  1  2  4  3  5 -5 -3 -4 -2 -1  0
Q   5  4  1  3  2 -2 -3 -1 -4 -5

m = 6
C   0  1  2  3  4  5  6 -6 -5 -4 -3 -2 -1  0
Q   6  4  2  5  3  1 -1 -3 -5 -2 -4 -6
```

There are $`4m`$ edges, so two paths would both have to be Hamiltonian. Each would use one edge at $`0`$ and hence start there. Their other ends must be $`m`$ and $`-m`$, the two odd-degree vertices. The first steps lead to opposite signs. After leaving $`0`$ there are just two edges between signs, one of which joins $`m`$ to $`-m`$. If either path ends on its starting side, both do, and each needs both crossing edges to visit the other side. Otherwise each crosses exactly once. The path crossing from $`m`$ to $`-m`$ or vice versa then enters its destination side at its final vertex and misses every other vertex there. This proves the impossibility. Splitting the cycle at a single edge and retaining $`Q`$ gives three paths.

These examples address only the inference about the union. They satisfy Gallai's bound. Claude Opus 5.6 researchers found the examples and checked the replacement arguments for Cinna Davis. Codex wrote the corrections and ran the finite checks. The checker exhausts two-path partitions of the two examples. Its separate tests on sampled contacts give no general absorption theorem.

## Walecki partitions with a free marked path

For an odd clique $`K_{2m+1}`$ minus a matching or star of $`r\le m-1`$ edges, let $`L=m-r\ge1`$. The path number is exactly $`m+1`$: the edge count exceeds $`2m^2`$, while any path has at most $`2m`$ edges. We give a partition into $`m+1`$ paths with a bonus path ending at a specified vertex $`u`$ and avoiding any specified surviving neighbor $`v`$. In particular adding a new ear of length two along any surviving edge costs no extra path.

Label the vertices $`\{\infty\}\cup\mathbb Z_{2m}`$. Use the classical Walecki cycles of color $`i=0,\ldots,m-1`$, listed as
```math
\infty,\ i,\ i-1,\ i+1,\ \ldots,\ i-(m-1),\ i+(m-1),\ i-m,\ \infty.
```
The color of a finite edge is $`i`$ if its endpoint sum is $`2i-1`$ or $`2i`$ modulo $`2m`$; the two incident infinity edges of that color have finite ends $`i,i+m`$. The listed cycles realize these rules: each successive finite pair alternates these sums, and every edge occurs once. If a bonus path uses exactly one edge of each of $`L`$ colors, delete that edge from its cycle and delete one prescribed missing edge from each unused color. Then the $`m`$ cut cycles and the bonus path give the desired partition. It remains to realize all deleted-edge and terminal types up to relabeling.

For a matching, the $`m`$ antipodal pairs $`\{a,a+m\}`$ have distinct colors, and we delete the pairs of the unused colors. If $`u`$ is unmatched, use bonus path $`\infty,0,\ldots,L-1`$ and choose $`u=\infty`$. Its colors are $`0,\ldots,L-1`$. No antipodal pair is contained in its finite vertices, so a matched $`v`$ can be chosen outside whenever any pair is missing. There are $`2L`$ unmatched finite vertices, at least $`L`$ outside the bonus, so an unmatched $`v`$ is also available.

If $`u`$ is matched, take the bonus path $`0,d,\ldots,Ld`$ modulo $`2m`$, with $`d=m+1`$ for even $`m`$ and $`d=m-1`$ for odd $`m`$. These vertices are distinct: the step has order $`2m`$ or $`m`$ respectively and $`L\le m-1`$. Its colors are the $`L`$ consecutive colors strictly following the color of $`\{0,m\}`$ for even $`m`$, and strictly preceding it for odd $`m`$, as the finite sums increase by $`2d`$. Thus $`0`$ is matched to $`m`$ by a missing edge. No antipodal pair is entirely on the bonus path: their distance under this step is $`m`$ in the even case, and the bonus visits only even residues in the odd case. If $`v`$ is matched and a surviving neighbor, it lies in another missing pair, so a representative outside the bonus exists. If $`v`$ is unmatched, there are $`2L+1`$ unmatched vertices and at most $`L`$ of them on the bonus. The relative types exhaust all ordered adjacent pairs in a clique minus a matching.

For a nonempty star of missing edges centered at $`\infty`$, if $`u`$ is finite use $`0,1,\ldots,L`$ so the used colors are $`1,\ldots,L`$. In omitted color zero choose the missing finite leaf $`0`$ or $`m`$ according as $`u=0`$ should or should not be a missing leaf; in the other omitted colors $`i`$ choose $`i+m`$. All missing leaves except possibly $`0`$ are outside the bonus. There are at least $`m-1`$ finite nonleaves outside the bonus, and $`m\ge2`$ here. Thus the other marked vertex can be realized in any surviving adjacency type, including the center if $`u`$ is not a missing leaf. If $`u`$ is the center, use $`\infty,0,\ldots,L-1`$ and missing edges $`\infty(i+m)`$ in unused colors $`i`$. Then $`m`$ is a surviving neighbor outside the bonus. The empty star is already the matching case.

The proof uses deletion color patterns for matchings and stars; it does not cover arbitrary odd semicliques. [Reproducible Walecki and absorption fixtures](verify_degree_two_contacts.py).
