# Monochromatic clique covers of three-coloured complete graphs

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The maximum and the colourings that attain it

Colour the edges of $`K_n`$ red, blue or green. Write $`c(\chi)`$ for the fewest monochromatic cliques needed to cover all the edges of the colouring $`\chi`$. A single edge counts as a clique. Cliques in the cover may share edges.

For a graph $`G`$, let $`\mathrm{cc}(G)`$ be its edge clique covering number. If $`G_1,G_2,G_3`$ are the three colour classes on the common vertex set, then

```math
c(\chi)=\mathrm{cc}(G_1)+\mathrm{cc}(G_2)+\mathrm{cc}(G_3).
```

Indeed, splitting a cover by colour gives three covers, and combining three minimum covers gives a cover of the colouring. Empty classes cost zero.

In their concluding remarks, D. de Caen, P. Erdős, N. J. Pullmann and N. C. Wormald suggest $`2n^2/5+5`$ for the maximum of this sum. They credit the leading estimate to L. Pyber. See *Extremal clique coverings of complementary graphs*, Combinatorica **6** (1986), 309–314, <https://doi.org/10.1007/BF02579256>, especially <https://users.renyi.hu/~p_erdos/1986-06.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1986-06.pdf#page=6>.

The suggestion specifies neither rounding nor a range of orders. The displayed value is integral only for multiples of five. Even among those orders, it fails at 15. We prove the following eventual form.

**Theorem.** For all sufficiently large $`n`$, the maximum over three-colourings is

```math
\max_\chi c(\chi)=t_5(n)+5,\qquad
t_5(n)=\left\lfloor\frac{2n^2}{5}\right\rfloor.
```

Up to permuting the vertices and the colours, all the maximisers are obtained as follows.

1. Partition the vertices into five parts whose sizes differ by at most one. Colour all edges within parts green.
2. Arrange the parts around a pentagon. Colour all edges between consecutive parts red and the other crossing edges blue. The blue pairs of parts also form a pentagon.
3. Recolour any selection of crossing edges green, subject to two conditions. Between each pair of parts the green edges form a matching, and no green triangle meets three parts.

These are precisely the colourings that Cummings, Král’, Pfender, Sperfeld, Treglown and Young used in Theorem 2 of their work on minimising the number of monochromatic triangles. See <https://arxiv.org/pdf/1206.1987#page=2>. Here the quantity being maximised is the minimum number of monochromatic cliques in an edge cover.

To see the rounding, note that the number of crossing pairs for sizes $`n_i`$ is $`(n^2-\sum_i n_i^2)/2`$. Moving one vertex from a larger part to a smaller one increases this count whenever the sizes differ by at least two. For $`n=5q+r`$ with $`0\le r\lt5`$, the balanced count is

```math
10q^2+4qr+\binom r2
=\frac{2n^2}{5}-\frac{r(5-r)}{10}
=t_5(n).
```

In the stated construction no crossing edge lies in a monochromatic triangle. A red or blue triangle would project to a triangle in its pentagon. A green triangle meeting two parts would violate the matching condition, and the other condition excludes one meeting three. Thus every crossing edge needs a clique of its own, and none of these cliques covers an internal edge. Once each part has at least two vertices, five further cliques are necessary and sufficient. This proves the lower bound. The rest of the proof shows why equality forces this construction.

**The exception at order 15.** Restrict the colouring of R. E. Greenwood and A. M. Gleason to the 15 nonzero elements of $`\mathbb F_{16}`$. See *Combinatorial Relations and Chromatic Graphs*, Theorem 4, pp. 4–5, <https://doi.org/10.4153/CJM-1955-001-4>. The multiplicative group is cyclic of order 15. Colour a pair by the coset of its difference modulo the subgroup $`H`$ of order five. The order of subtraction is immaterial in characteristic two.

A monochromatic triangle would give nonzero differences $`a,b,a+b`$ in one coset. Then $`u=b/a\ne1`$ and both $`u`$ and $`1+u`$ belong to $`H`$. Hence

```math
1=(1+u)^5=1+u+u^4+u^5=u+u^4.
```

Multiplying by $`u`$ gives $`u^2+u+1=0`$, so $`u^3=1`$, contrary to order five. Every edge needs its own clique. Thus the maximum at 15 is $`\binom{15}{2}=105`$, whereas $`t_5(15)+5=95`$.

## 2. A weighted bound

We will first cover edges cheaply by using large monochromatic cliques. Each vertex will then see at most two colours on the edges left to cover. If two remaining edges lie in a common monochromatic triangle, one clique can cover both. We charge half a unit to each edge of such a pair and one unit to each edge left unpaired.

**Lemma.** Let $`H`$ be a finite edge-coloured graph with at least one vertex and at most two colours incident at each vertex. Mark some edges so that no monochromatic triangle of the graph contains two marked edges. Set $`w_{ij}=1`$ on marked edges, $`w_{ij}=1/2`$ on other edges, and $`w_{ij}=0`$ on missing pairs and loops. Then

```math
\lambda=\max_{x_i\ge0,\ \sum_i x_i=1}
            \sum_{i,j}w_{ij}x_ix_j\le\frac45.
```

There is an absolute $`\eta>0`$ such that $`\lambda>4/5-\eta`$ forces a clique of order five with all ten edges marked.

**Proof.** Compactness gives a maximiser. Choose one with as few positive coordinates as possible. Its support induces a clique. Otherwise transferring mass between two nonadjacent support vertices makes the objective affine in the amount transferred, so one endpoint gives a maximiser with smaller support. Work on that clique. Varying two positive coordinates in opposite directions shows that the weighted degrees $`\sum_j w_{ij}x_j`$ are equal. Their weighted average is $`\lambda`$. Put $`\sigma=2\lambda-1`$. The mass $`d_i`$ of the marked neighbours of $`i`$ satisfies

```math
2\lambda=1-x_i+d_i,\qquad d_i=\sigma+x_i. \tag{1}
```

Choose a vertex $`v`$ of largest mass $`m`$. Divide its marked neighbours $`S`$ into the red neighbours $`A`$ and the blue neighbours $`B`$, naming the two possible colours at $`v`$ locally. Write $`a,b`$ for the two masses and $`m_A,m_B`$ for the largest individual masses in the two sets, taking zero for an empty set. Put $`d=a+b=\sigma+m`$.

All edges within $`A`$ are nonred by the marking rule. If there are any, they have a common colour, since every vertex of $`A`$ can use only one other colour and any two vertices must agree on it. The marked edges inside $`A`$ therefore form a matching. The same argument applies to $`B`$. Counting marked neighbours outside $`A`$ by their total possible mass and using $`2x_ix_j\le x_i^2+x_j^2`$ on its matching gives

```math
a\sigma+\sum_{i\in A}x_i^2
=\sum_{i\in A}x_i d_i
\le a(1-a)+\sum_{i\in A}x_i^2.
```

Consequently $`a,b\le1-\sigma`$.

For marked edges between $`A`$ and $`B`$, the colour determines which end we count.

* Each vertex in $`B`$ has at most one marked blue edge to $`A`$. Two such neighbours in $`A`$ would both use red and blue. Their mutual edge must be blue, giving a forbidden triangle.
* Each vertex in $`A`$ has at most one marked nonblue edge to $`B`$. Two such neighbours in $`B`$ have a nonblue mutual edge. At each of them this uses the only colour available besides blue, so both marked edges have that same colour.

Thus the sum of $`x_i x_j`$ over marked edges between the sets is at most $`b m_A+a m_B`$. Each $`i\in S`$ has at least $`d_i-(1-d)`$ mass of marked neighbours in $`S`$. Summing with weights $`x_i`$ and applying the two matching bounds gives

```math
d(\sigma+d-1)+\sum_{i\in S}x_i^2
\le \sum_{i\in S}x_i^2+2(bm_A+am_B).
```

We may suppose $`\lambda\ge3/4`$, so $`d>0`$. It follows that $`\sigma+d-1\le2m`$. Also $`d\le1-m`$. Substituting $`d=\sigma+m`$ gives

```math
2\sigma-1\le m\le (1-\sigma)/2.
```

Hence $`\sigma\le3/5`$, proving the bound on $`\lambda`$.

For the second assertion, suppose there were graphs with no marked five-clique and with $`\lambda\to4/5`$. The bounds just proved force $`m\to1/5`$, $`d\to4/5`$ and $`a,b\to2/5`$. Also

```math
0\le b(m-m_A)+a(m-m_B)
\le d\left(m-\frac{\sigma+d-1}{2}\right)\longrightarrow0,
```

so $`m_A,m_B\to1/5`$. For any support vertex $`i`$, the other vertices missing a marked edge to it have total mass $`1-\sigma-2x_i`$ by (1). This tends to zero for a heaviest vertex of $`A`$. Within $`A`$ its marked neighbours therefore have mass tending to $`2/5-1/5=1/5`$. There is at most one such neighbour, so eventually it has a mate of mass tending to $`1/5`$. We obtain two such vertices in $`B`$ as well. Each of the four vertices and $`v`$ has mass tending to $`1/5`$ and misses marked edges to only $`o(1)`$ mass of other vertices. Eventually all ten edges are marked, a contradiction. This proves the lemma.

## 3. Finding five large green cliques

Consider any sequence of colourings with $`n\to\infty`$ and $`c(\chi)\ge t_5(n)+5`$. We will show that every sufficiently late member has the form in §1. This suffices, since arbitrarily large exceptions to the theorem would give a sequence of exceptional maximisers. All asymptotic estimates below refer to the chosen sequence.

By the finite Ramsey theorem we can let $`k`$ tend to infinity so slowly that the three-colour Ramsey number for $`K_k`$ is at most $`\sqrt n`$. Greedily remove disjoint monochromatic cliques of size $`k`$ until fewer than $`\sqrt n`$ vertices remain. Cover all edges incident to these leftover vertices individually. Label each removed vertex by the colour of its clique. Cover each removed clique $`C`$ once. For every vertex outside $`C`$, take it together with all its neighbours in $`C`$ in the colour of $`C`$, omitting this clique if there are no such neighbours. We have used at most

```math
n\sqrt n+(n+1)n/k=o(n^2)
```

cliques and covered every edge whose colour equals either endpoint's label.

Let $`H`$ be the graph of uncovered edges on all $`n`$ vertices. At each vertex at most two colours remain. Pair edges of $`H`$ greedily until no further pair is possible. Two edges can be paired if they lie in a common monochromatic triangle **in the original colouring**. An edge belongs to at most one pair, but the third edge of a witnessing triangle can be used again, even if already covered.

Cover each pair by its triangle. Mark the unpaired edges and cover them individually. By maximality, no monochromatic triangle of the original colouring contains two marked edges. This remains true even for triangles whose third edge is absent from $`H`$. With the weights from §2, this part of the cover costs $`\sum_{i\lt j}w_{ij}`$. The hypothesis on $`c(\chi)`$ and the uniform vector in the lemma give

```math
(2/5-o(1))n^2\le\sum_{i\lt j}w_{ij}\le2n^2/5.
```

### Minimum degree and a marked five-clique

Let $`D=2n^2/5-\sum_{i\lt j}w_{ij}`$ and $`\epsilon=\sqrt{D/n^2+1/n}`$. Keep the weights fixed on surviving pairs. At current order $`p`$, delete a vertex if its weighted degree is below $`(4/5-\epsilon)p`$. Each deletion decreases the current deficit $`2p^2/5-\sum_{i\lt j}w_{ij}`$ by more than $`\epsilon p-2/5`$. While $`p\ge n/2`$ this is at least $`\epsilon n/3`$ for large $`n`$. The lemma keeps the deficit nonnegative in every induced subgraph. Hence there are at most $`3D/(\epsilon n)\le3\epsilon n=o(n)`$ deletions and the order never reaches $`n/2`$.

On the remaining $`p`$ vertices the uniform vector gives objective at least $`4/5-\epsilon`$. By the lemma there is a marked clique $`Q`$ of order five. A vertex of $`Q`$ cannot have three neighbours of the same colour in $`Q`$. Their mutual edges would all have to use their common second colour, forming a monochromatic triangle. Thus each vertex has two edges of each of two colours in $`Q`$. Every colour used forms cycles of length at least four on its nonisolated vertices. In a four-cycle, opposite vertices would have to use the same second colour on their diagonal and on both edges to the fifth vertex, again giving a monochromatic triangle. We are left with two complementary five-cycles, say red and blue. Denote their colouring by $`\tau`$.

### Reading the parts from the weights

For each remaining vertex $`x`$ put $`q(x)=\sum_{i\in Q}w_{xi}`$. If one term vanishes, possibly at a loop, then $`q(x)\le4`$ with equality only for four marks. If all five edges are present they must be red or blue, since these are the colours already present at every vertex of $`Q`$. A marked red edge $`xi`$ requires $`i`$ to be isolated in the red cycle restricted to the red neighbours of $`x`$ in $`Q`$. Otherwise $`xi`$ and a marked red cycle edge lie together in a red triangle. The blue condition is identical.

There are at most two such isolated vertices in total. If the smaller colour class of neighbours has size zero or one, the larger class has no isolate in its cycle. If the smaller class is an adjacent pair in its cycle, neither of its vertices is isolated, and the other three contain an edge of their own cycle. If the pair is nonadjacent, it is adjacent in the other cycle, whose remaining three vertices form a path. Thus when all five edges are present, $`q(x)\le2+3/2=7/2`$.

Summing the degree bound over $`Q`$ gives $`\sum_x q(x)\ge(4-5\epsilon)p`$. Each value below four loses at least half a unit, so all but $`o(n)`$ vertices have value four. Put these vertices in sets $`X_i`$ according to their unique zero term $`w_{xi}`$. In particular $`i\in X_i`$. For $`x\in X_i`$, the four marked edges to $`Q\setminus\{i\}`$ have the colours of the corresponding edges from $`i`$. Indeed, they complete another marked five-clique. In each colour the four old vertices form a path, and $`x`$ must join its two ends.

Two distinct vertices in $`X_i`$ have a common marked red neighbour and a common marked blue neighbour in $`Q`$. Their original edge must therefore be green. For $`x\in X_i`$ and $`y\in X_j`$ with $`i\ne j`$, the indices have a common neighbour in the cycle of the colour opposite to $`\tau(ij)`$. The two marks to that neighbour rule out this opposite colour on $`xy`$. Thus $`xy`$ has colour $`\tau(ij)`$ or green.

Every green edge at a vertex of $`X_i`$ has weight zero, since its two colours in $`H`$ are already red and blue. The weighted degree there is at most $`p-|X_i|`$. The lower degree bound gives $`|X_i|\le n/5+o(n)`$, hence $`|X_i|=n/5+o(n)`$ for all five sets since they contain $`n-o(n)`$ vertices together. Moreover, at every $`x\in X_i`$ the number of crossing edges to other sets $`X_j`$ missing the prescribed colour is at most

```math
p-|X_i|-\deg_w(x)=o(n).
```

This estimate is uniform over the vertices. Call $`X=\bigcup_i X_i`$ the core.

The cover built in this section has served its purpose. We now build a fresh cover of the original colouring, so none of the preliminary $`o(n^2)`$ cost enters the exact count.

## 4. Covering the edges from one vertex to the core

Fix $`\delta=1/100`$. A vertex has **type** $`i`$ if, for each $`j\ne i`$, at least $`|X_j|-\delta n`$ vertices of $`X_j`$ are joined to it in colour $`\tau(ij)`$. There is no condition on its edges to $`X_i`$. Every vertex in $`X_i`$ has type $`i`$ for large $`n`$. No vertex has two types, since any two rows of the pentagon colouring differ at some third index $`j`$, and $`|X_j|>2\delta n`$.

Let $`Y_i`$ consist of the vertices of type $`i`$, and let $`F`$ consist of the vertices with no type. Write $`f=|F|`$. We have $`X_i\subseteq Y_i`$, $`|Y_i|=n/5+o(n)`$ and $`f=o(n)`$.

**Claim.** There is a constant $`\gamma>0`$ such that, for all sufficiently late members of the sequence, the edges from each $`x\in F`$ to $`X`$ can be covered by at most $`(4/5-\gamma)n`$ cliques.

Suppose otherwise. On a subsequence choose $`x\in F`$ whose edges to $`X`$ require at least $`(4/5-o(1))n`$ cliques. Passing to a further subsequence, let the numbers of red and blue neighbours of $`x`$ in $`X_i`$, divided by $`n/5`$, tend to $`r_i`$ and $`b_i`$. These limits are nonnegative and $`r_i+b_i\le1`$, since $`|X_i|=n/5+o(n)`$. All the green edges from $`x`$ to $`X`$ cost at most five cliques, one for each green set $`X_i`$.

### Pairing neighbours on a five-cycle

For a five-cycle $`C`$ and nonnegative loads $`u_i`$, let $`L_C(u)`$ be the least cost of grouping these loads into singletons and adjacent pairs, allowing fractional amounts. Minimise $`\sum_i a_i+\sum_{ij\in E(C)}p_{ij}`$ subject to

```math
a_i+\sum_{j:\,ij\in E(C)}p_{ij}=u_i,\qquad a_i,p_{ij}\ge0.
```

Here $`p_{ij}`$ pays for a pair using one unit at each endpoint. We have

```math
L_C(u)=\max\left\{\frac12\sum_i u_i,\quad
          \max_{I\text{ independent in }C}\sum_{i\in I}u_i\right\}. \tag{2}
```

Indeed, linear programming duality gives the maximum of $`\sum_i u_i z_i`$ over $`z_i\le1`$ with $`z_i+z_j\le1`$ on each cycle edge. We may impose $`z_i\ge0`$ since raising negative entries to zero preserves feasibility and cannot decrease the objective. Choose an optimal extreme point of this bounded polytope. On its strictly fractional coordinates consider the graph of tight pair constraints. No tight edge joins a fractional coordinate to an integral one. A bipartite component, even an isolated vertex, would allow small perturbations of opposite signs on its two sides, in either direction. Thus any fractional component contains an odd cycle, necessarily all of $`C`$. The five equalities then force every entry to be $`1/2`$. Integral feasible vectors are the indicators of independent sets. Both kinds of candidate in (2) are feasible, proving the formula.

Let $`C_R,C_B`$ be the red and blue cycles of $`\tau`$. The red edges from $`x`$ to the core can be covered using at most

```math
(n/5)L_{C_R}(r)+o(n)
```

cliques. To realise this bound, take optimal pair amounts for $`r`$, multiply by $`n/5`$ and round each down. Where the requested pairs use more vertices at an index than there are actual red neighbours, reduce an incident pair count one unit at a time. The sum of the initial positive excesses is $`o(n)`$ by convergence of the five loads, and each reduction decreases it by at least one. Thus only $`o(n)`$ pairs are lost.

For each remaining request between indices $`i,j`$, allocate equally sized groups of red neighbours in $`X_i,X_j`$, using disjoint groups for the different requests. Take a maximal red matching between the two groups. If any vertices are unmatched, an unmatched vertex has no red neighbours among those unmatched on the other side. The uniform estimate in §3 bounds that opposite set by $`o(n)`$, and the two unmatched sets have the same size. There are only five cycle edges. Each successful pair gives a red triangle through $`x`$, saving one clique over individual edges. Covering the remaining edges individually therefore gives the stated cost, since $`L_C(u)=\sum_i u_i-\sum_{ij\in E(C)}p_{ij}`$ at the optimum. The same reasoning works in blue.

### When can both costs be large?

Adding the two colour bounds and the five green cliques, then dividing by $`n/5`$ and taking limits, gives

```math
L_{C_R}(r)+L_{C_B}(b)\ge4.
```

If both terms in this sum are given by half-sums in (2), their sum is at most $`5/2`$. If one is a half-sum and the other is an independent-set weight $`q`$, then $`q\le2`$, and the total is at most $`(5-q)/2+q\le7/2`$. Hence both terms must be independent-set weights equal to two. Each is attained by a pair of nonadjacent indices in its cycle with both coordinates equal to one. The two pairs are disjoint because $`r_i+b_i\le1`$.

Call the unused index 0 and number the red cycle $`0,1,2,3,4`$ in order. The possible red pairs are $`\{1,3\}`$, $`\{1,4\}`$ and $`\{2,4\}`$. Only $`\{1,4\}`$ leaves a pair adjacent in red, as required for a pair nonadjacent in blue. Thus the two red indices are $`1,4`$ and the two blue indices are $`2,3`$, just as in the row of index 0. The corresponding vertices $`x`$ miss only $`o(n)`$ prescribed edges to each of these four sets. Eventually they have type 0, contradicting $`x\in F`$. This proves the claim.

## 5. The cost of edges inside the parts

Begin a cover on $`\bigcup_i Y_i`$ with one clique per crossing edge. In each $`Y_i`$ take a **maximum** matching $`M_i`$ of the nongreen internal edges. Write $`s_i=|M_i|`$, let $`D_i`$ be the unmatched vertices, and put $`s=\sum_i s_i`$. Each matching edge has an endpoint outside $`X_i`$, so $`s=o(n)`$. Each $`D_i`$ is a green clique of size $`n/5+o(n)`$, since a nongreen edge in it would enlarge the matching.

We can cover all edges within $`Y_i`$ at cost at most

```math
1+2s_i+s_i|D_i|+\binom{2s_i}{2}
=1+s_i(|Y_i|+1). \tag{3}
```

Use one clique on $`D_i`$ and at most one from each matched endpoint to its green neighbours in $`D_i`$. For $`uv\in M_i`$, if $`u,v`$ have distinct choices of nongreen neighbours in $`D_i`$, two disjoint edges to these neighbours can replace $`uv`$, enlarging the matching. Thus either one endpoint has no such neighbour, or both have just the same single neighbour. In either case at most $`|D_i|`$ nongreen edges join the two endpoints to $`D_i`$, since $`|D_i|\ge2`$ eventually. Cover these edges and all pairs of matched endpoints individually.

Now fix $`uv\in M_i`$ of colour $`h`$. There are two indices $`j`$ with $`\tau(ij)=h`$. In each $`X_j\cap D_j`$ at least

```math
|X_j|-2s_j-2\delta n
```

vertices $`z`$ have both $`uz`$ and $`vz`$ of colour $`h`$, since both endpoints have type $`i`$. For every such $`z`$ replace the two crossing cliques on $`uz,vz`$ by the triangle $`uvz`$. We can use $`uv`$ repeatedly. No crossing edge is spent twice, since its unique matched endpoint determines the matching edge and its other endpoint determines $`z`$.

The saving per matching edge is at least $`(2/5-4\delta-o(1))n`$. The cost per matching edge beyond the five base cliques in (3) is $`(1/5+o(1))n`$. These bounds hold uniformly, so even a single matching edge saves at least $`n/10`$ net for large $`n`$. Thus the cover on the typed vertices costs at most

```math
\sum_{i\lt j}|Y_i||Y_j|+5-\frac{sn}{10}
\le t_5(n-f)+5-\frac{sn}{10}. \tag{4}
```

For each $`x\in F`$ use §4 and cover its edges to vertices outside $`X`$ individually. There are only $`o(n)`$ such edges per vertex, so the additional cost is at most $`(4/5-\gamma/2)nf`$. This allows even a double count of edges within $`F`$. If $`f>0`$, then eventually

```math
t_5(n)-t_5(n-f)
\ge \frac45nf-\frac25 f^2-1
> (4/5-\gamma/2)nf,
```

since $`f/n\to0`$ and $`nf\ge n`$. This would give a cover smaller than $`t_5(n)+5`$. Hence $`f=0`$. By (4) we must also have $`s=0`$, and the crossing count must attain $`t_5(n)`$. All five parts are green inside and balanced, and $`c(\chi)=t_5(n)+5`$.

## 6. Which crossing edges can change colour?

The five green cliques and all individual crossing edges now give a minimum cover. A monochromatic triangle containing any crossing edge contains at least two. Replacing its crossing cliques by that triangle would save at least one clique. Consequently no such triangle exists.

Suppose an edge from $`Y_i`$ to $`Y_j`$ has a red or blue colour $`h\ne\tau(ij)`$. The indices $`i,j`$ are nonadjacent in the cycle of colour $`h`$, so they have a common neighbour $`k`$ there. By the types of the endpoints, at least $`|X_k|-2\delta n>0`$ vertices complete this edge to a triangle of colour $`h`$. This is impossible.

Every deviation is therefore green. A vertex with two green neighbours in a second part would form a green triangle with them. Applying this at either end gives the matching condition for every pair of parts. A green triangle on three parts is also forbidden. These are precisely the two conditions shown sufficient in §1, completing the proof.
