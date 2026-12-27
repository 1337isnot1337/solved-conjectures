# A sharp size bound at square deficits

OpenAI Codex and Cinna Davis, 27 December 2026

We use Sections 1 and 2 of the [large-order form of Żak's graph packing conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zak-graph-packing/PROOF.md). Graphs are simple and packing means assigning vertices of one graph bijectively to those of the other with no common edge.

**Theorem.** Fix $`\varepsilon>0`$. For all sufficiently large $`n`$ the following holds. Let $`G,H`$ have order $`n`$ and let $`M=\max(\Delta(G),\Delta(H))=n-s\le n-2`$. If they do not pack and $`e(G)+e(H)\le(3-\varepsilon)n`$, then
```math
 e(G)+e(H)\ge 2(n-s)+(s-1)\sqrt{s}.
 \tag{1}
```
Equality holds precisely when $`s=m^2`$ for an integer $`m\ge2`$ and each graph is a star on $`n-s+1`$ vertices together with $`m-1`$ disjoint cliques of order $`m+1`$.

These are the examples in [Żak's paper on packing two graphs, page 2](https://galaxy.agh.edu.pl/~zakandrz/Publikacje/size_maxdegree_G.pdf#page=2), with his parameter equal to $`m+1`$. In our size range $`s=O(n^{2/3})`$ for these graphs, since $`(s-1)\sqrt{s}\le3n`$. Their two centers cannot be matched by the degree sum. They cannot both be matched to leaves, since then the two center-leaf edges between the matched pairs would clash. A center matched to a clique vertex forces its $`m`$ clique neighbors to be matched to an independent set among the $`m-1`$ cliques of the opposite graph, an impossibility.

## Two extension facts

First, let two graphs of order $`N`$ have at most $`(1-\eta)N`$ edges in total for a fixed $`\eta>0`$. Any packing of $`o(N)`$ pairs extends for large $`N`$. Indeed minimize the number of common edges among completions and view both edge sets on one ground set. If there is a common edge, take an unfixed endpoint $`x`$. For exchange with $`x`$, exclude the fixed vertices, $`x`$ and all its neighbors in either graph. Every other forbidden exchange would use an edge in one graph from a neighbor of $`x`$ in the other graph to the exchange vertex. Each such edge excludes just one further vertex and is not incident with $`x`$. Thus at most $`o(N)+1+e_1+e_2\lt N`$ choices are lost. An allowed exchange removes the common edge without creating any.

Second, suppose $`P,Q`$ have order $`N`$, at most $`3N`$ edges each, and both maximum degrees at most $`(1-\gamma)N`$ for fixed $`0\lt \gamma\lt 1`$. Assume also $`e(P)\le(1-\gamma)N`$. Given $`Y\subseteq V(P)`$ of size $`o(N)`$ and $`X\subseteq V(Q)`$ of size at most $`(1-\gamma)N`$, we can pack while avoiding $`Y\times X`$.

To see this, take a hypothetical sequence of failures. Use the degree subsequence and the center, partner and marking construction of Section 2, with the following choices. Take $`K\ge100`$ with $`6/K\lt \gamma/100`$ and choose fixed $`L,\delta`$ there so that
```math
 \delta\le10^{-7},\qquad 10000LK\delta\lt \gamma.
```
When choosing partners in $`P`$ for the centers of $`Q`$, avoid $`Y`$, the centers of $`P`$ and the entire neighborhood of their union. There are at least $`N-e(P)-|Y|-L`$ choices before the degree and separation requirements, since every vertex outside the union reached by it costs a distinct edge. In $`Q`$ choose partners outside $`X`$ for the centers of $`P`$. The same degree and separation exclusions $`6N/K+L(1+K+K\delta N)`$ as in Section 2 leave a choice on each side. There is no reciprocal center adjacency since the partners in $`P`$ have empty profile.

No marked vertex of $`P`$ is in $`Y`$. When pairing the marked vertices, avoid $`Y`$ for each new partner in $`P`$. This extra exclusion costs $`o(N)`$ candidates. As in Section 2, after these choices the weights at all remaining vertices are at most $`(2L+2LK)\delta N\lt \gamma N/1000`$.

Now pair every remaining vertex of $`Y`$ to a fresh vertex of $`Q`$ outside $`X`$ of degree at most $`K`$. Keep the weights on the $`Q`$ side under control as in Section 1. Their total increment is at most $`6KN`$. At any stage at most $`1500K`$ unpaired vertices of $`Q`$ have weight above $`N/200`$, since each such vertex gained at least $`N/250`$. Avoid their neighborhoods at each choice, excluding at most $`1500K\delta N`$. This keeps the weights on that side below $`N/100`$. Those on the $`P`$ side increase by at most $`K|Y|=o(N)`$ each, so the immediate exclusions together with used vertices, degree exclusions and the neighborhoods just charged cost less than $`\gamma N`$. This completes the choice. Section 1 now applies. Its proof allows $`o(N)`$ pairs initially, since their number is used only to bound the number of unavailable vertices and to leave $`N-o(N)`$ unpaired. All restrictions on $`Y`$ have already been met.

## A vertex of maximum degree

Suppose the theorem fails along a sequence with $`n\to\infty`$, so there is no packing and
```math
 e(G)+e(H)\le\min\big\{(3-\varepsilon)n,\ 2(n-s)+(s-1)\sqrt s\big\},
```
with the equality examples excluded. Passing to subsequences as necessary, the size theorem in Section 2 gives $`s=o(n)`$. For $`s\le3`$, the second bound is strictly less than $`2n-2`$, so the [Bollobás–Eldridge size theorem](https://arxiv.org/pdf/1508.03672#page=1) gives a packing for $`n\ge10`$. Assume $`s\ge4`$.

Choose $`v`$ of degree $`n-s`$ in $`G`$. Write $`D=G-v`$ and $`S`$ for the $`s-1`$ nonneighbors of $`v`$ in $`D`$. We have
```math
 e(H)+e(D)\le\min\{(2-\varepsilon)n+s,\ n-s+(s-1)\sqrt s\}. \tag{2}
```
If $`H`$ has an isolate, pair it to $`v`$. The remaining graphs pack by the same size theorem at order $`n-1`$ since both maximum degrees are at most $`n-4`$ and their edge counts sum to at most $`2(n-1)-3`$ for large $`n`$.

Pass to a subsequence on which $`\Delta(H)/n`$ and $`e(H)/n`$ converge. We first rule out $`\Delta(H)/n`$ bounded away from one. Fix $`\beta>0`$ with $`\Delta(H)\le(1-\beta)n`$ on this subsequence.

### Bounded $`s`$

Suppose $`s`$ stays bounded. The edge budget (2) is $`n+O(1)`$. If $`H`$ has minimum degree at least two, the degree-two argument in Section 3 of the mixed theorem applies. We have $`e(D)\le (s-1)\sqrt{s}-s\lt \binom{s-1}{2}`$ for $`s\ge4`$, and only $`O(1)`$ total excess over degree two in $`H`$. Pair a vertex of degree two having both neighbors of degree two to $`v`$, and its neighbors to a nonadjacent pair in $`S`$. A random completion has expected clashes $`O(1/n)`$.

Otherwise take a leaf of $`H`$ with neighbor of degree $`h`$, and a vertex in $`S`$ of minimum $`D`$-degree $`g`$ there. As in the forbidden rectangle argument in Section 3, match the leaf to $`v`$ and its neighbor to this vertex of $`S`$. Here
```math
 h+(s-1)g/2\le n+O(1),\qquad r=n-1-h-g\ge\beta n/3-O(1).
```
A uniform completion avoiding the rectangle has expected clashes at most $`(r+O(1))^2/(2r(r-1))\lt 1`$. This gives a packing.

### Unbounded $`s`$

We can now take $`s\to\infty`$. Let $`c=\lim e(H)/n`$.

If $`c\lt 1`$, then $`H`$ has linearly many tree components of bounded order. Indeed $`n-e(H)`$ is at most the number of tree components, and there are at most $`n/k`$ components of order at least $`k`$. No vertex is isolated. Take a leaf $`x`$ and its neighbor $`y`$ in a bounded tree. Match $`x`$ to $`v`$ and $`y`$ to $`z\in S`$ of degree $`o(n)`$ in $`D`$, available by averaging. Pass to a subsequence on which $`\Delta(D)/n`$ converges.

If $`\Delta(D)/n\to1`$, take a second such tree component and a vertex $`v'`$ of maximum degree in $`D`$. It is distinct from $`z`$. Match the second leaf to $`v'`$ and its neighbor to an unused nonneighbor of $`v'`$, possible since $`s\to\infty`$. There are no clashes among these pairs. Delete $`v,v'`$ and their leaf partners. The two graphs remaining have at most $`(1-\varepsilon)n+o(n)`$ edges together. The first extension fact preserves both neighbor pairs and finishes. The deleted leaves cannot create new clashes.

If $`\Delta(D)/n`$ stays away from one, delete the two pairs just chosen in the first tree. To complete, the remaining neighbors of $`y`$ must avoid the remaining neighbors of $`z`$. Apply the second extension fact with $`P`$ the remaining part of $`H`$, with $`Y`$ the remaining neighbors of $`y`$, and with $`X`$ the remaining neighbors of $`z`$ in the other graph. These have sizes $`O(1)`$ and $`o(n)`$ respectively and a common positive $`\gamma`$ exists by the bounds on $`c`$ and on both maximum degrees.

Suppose $`c\ge1`$. Then $`e(D)\le(1-\varepsilon)n+o(n)`$. We will match a vertex $`x`$ of $`H`$ of bounded degree $`k`$ to $`v`$ and its neighbors to $`k`$ independent vertices of $`S`$ of $`D`$-degree $`o(n)`$, with
```math
 \left|\bigcup_{y\in N_H(x)}N_H(y)\right|\le (1-\beta/2)n .
```
If a leaf exists, take it for $`x`$ and use averaging in $`S`$. Otherwise (2) shows $`e(D)\le(s-1)\sqrt s-s=o(s^2)`$. Thus all but $`o(s)`$ vertices of $`S`$ have $`D`$-degree $`o(s)`$, in the sense that a common degree cutoff $`o(s)`$ works after discarding $`o(s)`$ vertices. Greedy choice gives the required independent vertices for any bounded $`k`$.

To find $`x`$ in this last case, call the vertices of $`H`$ of degree greater than $`n^{2/3}`$ large. Their number is $`O(n^{1/3})`$. The sum of their degrees is at most $`e(H)+O(n^{2/3})\le(2-\varepsilon)n+o(n)`$. Thus linearly many vertices have at most one large neighbor. Some such vertex $`x`$ has bounded degree by the degree sum. Its one possible large neighbor has degree at most $`(1-\beta)n`$, and the other neighbors contribute $`O(n^{2/3})`$. This proves the displayed inequality.

After matching $`x`$ and its neighbors as specified, delete these pairs. The remaining neighbors in $`D`$ of their $`k`$ chosen images form a set $`Y`$ of size $`o(n)`$. Avoid pairing $`Y`$ to the displayed union $`X`$ on the remaining vertices. The second extension fact with $`P`$ the remaining part of $`D`$ applies, since $`\Delta(D)\le e(D)`$ and both graphs retain a fixed degree gap. This rules out the case in which $`\Delta(H)/n`$ stays away from one.

## When both graphs have almost universal vertices

Take $`w`$ of degree $`n-t=\Delta(H)`$, where $`s\le t=o(n)`$. Write $`B=H-w`$ and $`T`$ for the $`t-1`$ nonneighbors of $`w`$ in $`B`$. Then
```math
 e(D)+e(B)\le(1-\varepsilon)n+s+t,\qquad
 e(D)+e(B)\le (s-1)\sqrt s+t-s. \tag{3}
```
Put $`g=\min_{z\in S}d_D(z)`$ and $`h=\min_{z\in T}d_B(z)`$. If a leaf at $`w`$ exists, then
```math
 \alpha(B[T])\le g-1, \tag{4}
```
where $`\alpha`$ is the independence number. Indeed otherwise match that leaf to $`v`$, match $`w`$ to a minimizing vertex $`z`$ in $`S`$, and match the $`g`$ neighbors of $`z`$ in $`D`$ to an independent set in $`T`$. Here $`g\le t-1=o(n)`$ under the supposition. Delete $`v,w`$ from their respective graphs. In $`D,B`$ the neighbors of $`z`$ are already paired. Remove $`z`$ and the leaf at $`w`$ as well, and keep those $`g`$ pairs. The first extension fact and (3) finish the packing. Similarly, a leaf at $`v`$ forces $`\alpha(D[S])\le h-1`$.

If $`v`$ has no leaf, then
```math
 2e(D)\ge n-s+(s-1)g
```
by counting degrees inside $`S`$ and outside it. The corresponding inequality holds if $`w`$ has no leaf. By (3) at least one center has a leaf. Suppose only $`w`$ does. Then $`g\ge2`$ by (4), and the elementary bound on the independence number by the average degree gives
```math
 2e(B)\ge (t-1)^2/(g-1)-(t-1).
```
Adding and using the arithmetic–geometric mean inequality yields
```math
 2(e(D)+e(B))\ge n-s+(s-1)+2(t-1)\sqrt{s-1}-(t-1).
```
If only $`v`$ has a leaf, the same lower bound holds with $`s,t`$ interchanged. Both lower bounds are at least $`n+2(s-1)\sqrt{s}-o(n)`$ since $`t\ge s`$, $`t=o(n)`$ and $`(s-1)(\sqrt s-\sqrt{s-1})=O(\sqrt s)`$. This contradicts the second part of (3). Therefore both centers have leaves.

Put $`p=2e(D)/(s-1)`$ and $`q=2e(B)/(t-1)`$. The independence inequalities in both directions imply
```math
 (p-1)(q+1)\ge t-1,\qquad (q-1)(p+1)\ge s-1 .
```
Indeed $`g\le p`$ and $`\alpha(B[T])\ge(t-1)/(q+1)`$, and likewise on interchanging the sides. Adding gives $`pq\ge(s+t)/2`$. Thus
```math
 e(D)+e(B)\ge \sqrt{(s-1)(t-1)(s+t)/2}
 \ge (s-1)\sqrt{s}+(t-s)\sqrt{(s-1)/2}.
```
For the last step use $`\sqrt{(a+b)(c+b)}\ge\sqrt{ac}+b`$ with $`a=s-1,c=2s,b=t-s`$. Since $`s\ge4`$, the second inequality of (3) forces $`s=t`$ and equality throughout. In particular $`p=q=\sqrt s`$ and both independence bounds are equalities.

For completeness, in a graph on $`r`$ vertices of average degree $`d`$, take a uniform vertex ordering and select every vertex earlier than all its neighbors. The result is independent and has expected size $`\sum_i1/(1+d_i)\ge r/(1+d)`$ by convexity. Equality with the independence number requires all degrees equal and the selected set of constant size. An induced three-vertex path would prevent the latter, by taking its three vertices first and starting once with the middle and once with both ends. Later selections do not change. Hence equality requires a union of equal cliques.

Consequently all edges of $`D`$ lie in $`S`$, and all edges of $`B`$ lie in $`T`$, since otherwise the average-degree inequality on the corresponding induced graph would have been strict. The common degree there is $`\sqrt s`$, necessarily an integer $`m`$. There are $`(s-1)/(m+1)=m-1`$ cliques of order $`m+1`$ on each side. This is the excluded pair. The theorem follows.

## Packing a graph with itself

[Conjecture 3 in Żak's paper on embedding in the complement](https://home.agh.edu.pl/~zakandrz/Publikacje/size_maxdegree.pdf#page=4) asks whether $`e(F)+\Delta(F)\le2n-7`$ suffices for an $`n`$-vertex graph $`F`$ to pack with itself. Here we obtain the large-order assertion and its first equality case. The [unrestricted assertion fails at orders eleven and fourteen](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zak-self-embedding/README.md).

**Corollary.** For all sufficiently large $`n`$, if $`e(F)+\Delta(F)\le2n-6`$, then $`F`$ packs with itself unless it is the disjoint union of two copies of $`K_4`$ and a star on $`n-8`$ vertices.

**Proof.** Pass to a sequence of counterexamples with $`\Delta(F)/n\to\lambda`$. If $`\lambda=0`$, use the empty initial placement in Section 1 of the mixed theorem paper. If $`0\lt \lambda\lt 1`$, the limiting edge count per vertex after subsequence extraction is at most $`2-\lambda\lt 2`$. In the proof of the size theorem the distribution of profiles therefore has a supported empty profile or a supported singleton. In the latter case some other supported profile avoids that singleton since its index has limiting degree less than one after normalization. The prescriptions for disjoint profiles apply to two copies of the same graph. Both cases give a packing.

It remains that $`\lambda=1`$. A universal vertex is impossible since $`2(n-1)>2n-6`$. Put $`s=n-\Delta(F)\ge2`$. Since $`2e(F)\le2n+2s-12=2n+o(n)`$, (1) applies to the two copies, giving
```math
 (s-1)\sqrt{s}\le4s-12,\qquad
 (\sqrt{s}-3)(s-\sqrt{s}-4)\le0 .
```
Thus $`s\in\{7,8,9\}`$. For $`s=9`$ we must have equality in (1), giving exactly the stated exception. This example has $`e(F)+\Delta(F)=2n-6`$ and does not pack with itself, as verified above.

For $`s=7,8`$ delete a vertex of degree $`n-s`$. The remaining graph has at most $`2s-6`$ edges, so the deleted vertex has a leaf neighbor for large $`n`$. Among its $`s-1`$ nonneighbors some vertex has remaining degree at most $`\lfloor(4s-12)/(s-1)\rfloor=2`$. Inequality (4), applied to the two copies, forces the nonneighbors to form a clique. But $`\binom{s-1}{2}>2s-6`$, a contradiction. This proves the corollary.

See the [source and review notes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zak-graph-packing/REVIEW.md).
