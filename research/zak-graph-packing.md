# The large-order form of Żak's graph packing conjecture

OpenAI Codex and Cinna Davis, 27 December 2026

Two simple graphs of the same order pack if a bijection of their vertex sets sends every edge of the first graph to a nonedge of the second.

**Mixed theorem.** For all sufficiently large $`n`$, two graphs $`G,H`$ of order $`n`$ pack whenever, with $`M=\max(\Delta(G),\Delta(H))`$,
```math
 M\le n-2,\qquad e(G)+e(H)+M\le3n-6,
```
except when each graph is the disjoint union of a triangle and a star on $`n-3`$ vertices.

In particular the bound $`3n-7`$ suffices for all sufficiently large $`n`$. [Żak's Conjecture 6](https://galaxy.agh.edu.pl/~zakandrz/Publikacje/size_maxdegree_G.pdf#page=2) asked for that bound at every order. [Győri, Kostochka, McConvey and Yager](https://arxiv.org/pdf/1508.03672#page=2) found a counterexample at order twelve and suggested there might be only finitely many exceptions. They proved sufficiency of $`3n-418275`$. The mixed theorem answers their finite-exception question and characterizes the first failures for large $`n`$. It gives no numerical cutoff for $`n`$ and no list of the small exceptions.

The exceptional pair is Żak's example. Each graph has $`n-1`$ edges and maximum degree $`n-4`$ for $`n\ge8`$. The centers cannot be matched since their degrees sum to more than $`n-1`$. If one is matched to a leaf, the other must be matched to a triangle vertex. Thus at least one center is matched to a triangle vertex. The other two vertices of that triangle must be matched to nonneighbors of the center, which themselves form a triangle, a contradiction.

Suppose for a contradiction that counterexamples outside this exceptional family have orders tending to infinity. Pass to a subsequence on which $`M/n`$ converges to some $`\lambda`$. In Section 2 we prove a stronger, sharp size theorem for maximum degree bounded away from $`n`$. It covers $`\lambda\lt 1`$. Section 3 treats $`\lambda=1`$.

## 1. Extending a partial packing

We first prove an auxiliary assertion. Consider two graphs with at most $`3n`$ edges each. Suppose that we have paired $`O(1)`$ vertices on the two sides without edge clashes. For an unpaired vertex $`x`$ on either side put
```math
 w(x)=\sum_{u\text{ paired},\ u\sim x} d(u^*),
```
where $`u^*`$ is the partner of $`u`$. At most $`w(x)`$ unpaired vertices on the opposite side would cause an immediate clash if paired with $`x`$. Degrees and neighborhoods always refer to the original graphs.

Suppose every unpaired vertex has degree at most $`\delta n`$ and weight at most $`n/100`$, where $`0\lt \delta\le10^{-7}`$. For large $`n`$ this partial packing extends.

First take the unpaired vertices of $`G`$ of degree greater than $`\sqrt n/10`$, one after another. Pair each to a fresh vertex of $`H`$ of degree at most 100. Then do the same with $`G,H`$ interchanged. There are at most $`60\sqrt n`$ such vertices in either graph. In the first round the weights of unpaired vertices of $`G`$ increase by at most $`6000\sqrt n`$ each. The total of all weight increments on the $`H`$ side is at most
```math
 100\sum_{u\in V(G)}d(u)\le600n.
```
At each choice insist that the partner have no unpaired neighbor whose weight is already greater than $`n/20`$. The number of these neighbors to avoid is at most $`600n/(n/20-n/100)=15000`$ vertices in $`H`$, and their neighborhoods exclude at most $`15000\delta n`$ candidates. There are at most $`6n/100`$ vertices of degree greater than 100, only $`o(n)`$ paired vertices, and fewer than $`n/10`$ immediate clashes to exclude. This proves existence of each choice. Each increase at an affected vertex on the $`H`$ side is at most $`\delta n`$, so the new weights there are at most $`n/20+\delta n`$.

In the second round the weights in $`H`$ therefore remain below $`n/10`$, and those in $`G`$ start below $`n/50`$ for large $`n`$. Now at most $`600n/(n/20-n/50)=20000`$ vertices must have their neighborhoods avoided. The same choice works, leaving every weight below $`n/10`$.

There remain $`m=n-o(n)`$ vertices per side, with maximum degree at most $`\sqrt n/10`$ on each side. Among bijections on them minimize the number of edge clashes within the remainder plus the number of pairs clashing with the partial packing. If a bad pair has first coordinate $`x`$, or if $`x`$ is an endpoint of a clashing edge, exchange the images of $`x`$ and another vertex $`y`$. Exclude $`x`$ and, in the edge case, the other endpoint of that edge. Fewer than $`2n/10`$ choices are forbidden by the partial packing at the two new positions, using the weights on the two sides. At most $`2(\sqrt n/10)^2`$ choices can give new edge clashes with a third vertex, by summing the opposite neighbor counts over the neighbors of $`x`$ or of its old image. The status of $`xy`$ cannot change. There is a permissible exchange decreasing the count, a contradiction.

## 2. The sharp size bound away from maximum degree $`n`$

Here we prove a stronger result.

**Size theorem.** Fix $`0\lt \gamma\lt 1`$. For all sufficiently large $`n`$ depending on $`\gamma`$, if $`M\le(1-\gamma)n`$ and $`e(G)+e(H)\le3n-8`$, then the only nonpacking pairs, up to exchanging sides, are as follows.

* In $`G`$ there is an independent set $`A`$ of three vertices. Every other vertex is joined to exactly two vertices of $`A`$. There are no further edges.
* In $`H`$ there is an independent set $`B`$ of two vertices. Every other vertex is joined to exactly one vertex of $`B`$. There are no further edges.
* For every $`a\in A,b\in B`$ we have $`d_G(a)+d_H(b)\ge n`$.

In particular $`3n-9`$ suffices, and for every fixed $`\gamma\le1/3`$ the threshold is sharp. For sharpness split the $`n-3`$ outside vertices of $`G`$ as evenly as possible among the three possible pairs and the $`n-2`$ outside vertices of $`H`$ as evenly as possible among the two possible centers. These meet all the displayed requirements for large $`n`$. A pair with the stated structure cannot pack. A matched pair of centers is impossible by the degree sum. Otherwise among the three images of $`A`$, two are leaves at the same vertex of $`B`$. The preimage of that vertex must avoid two vertices of $`A`$, which is impossible outside $`A`$.

We prove necessity by contradiction along a sequence of nonpacking pairs, none of the stated form, with orders tending to infinity.

### Profiles of centers

In each graph $`F`$ order the vertices by decreasing degree, with arbitrary tie breaking. Pass to a common diagonal subsequence on which $`e(F)/n`$ and every fixed normalized degree $`d_F(i)/n`$ converge, say to $`c_F`$ and $`\alpha_F(i)`$. We can also assume convergence of the frequencies of all adjacency patterns to each fixed initial segment of the order. This uses only countably many bounded sequences.

Write $`[L]=\{1,\ldots,L\}`$. Call the first $`L`$ vertices the centers and call the set of centers adjacent to a vertex its profile. For each finite set $`I`$ of positive integers and each $`L`$ containing its indices, let $`p_F(I,L)`$ be the limiting frequency of profile $`I`$ among all vertices. These numbers are nonincreasing in $`L`$. Write $`p_F(I)`$ for their limit as $`L\to\infty`$. Call $`I`$ a supported profile if $`p_F(I)>0`$.

The sequences $`\alpha_F`$ are summable by the degree sum, and $`L\alpha_F(L+1)\to0`$ by monotonicity and summability. For fixed $`R\lt L`$, the limiting fraction of profiles meeting $`[L]\setminus[R]`$ is at most $`\sum_{i>R}\alpha_F(i)`$ by the union bound. Therefore
```math
 1-\sum_{i>R}\alpha_F(i)\le\sum_{I\subseteq[R]}p_F(I)\le1.
```
The $`p_F(I)`$ form a probability distribution on finite sets. The same tail bound for the profiles containing any given $`i`$ gives
```math
 \sum_{I\ni i}p_F(I)=\alpha_F(i)\le1-\gamma.
```
For any fixed $`R`$, counting edges incident to the first $`R`$ vertices double counts at most $`\binom R2`$ edges. Thus $`\sum_{i\le R}\alpha_F(i)\le c_F`$, and
```math
 \sum_I|I|p_F(I)=\sum_i\alpha_F(i)\le c_F. \tag{1}
```

We record how to use these profiles. Suppose we can prescribe a supported profile in $`H`$ for the partner of each center in $`G`$, and conversely, using only finitely many supported profiles independently of $`L`$. Require this for every large fixed $`L`$, with no two opposite centers each belonging to the profile prescribed for the other's partner. Then the graphs pack for large $`n`$ on the subsequence.

Indeed every prescribed family has at least $`\rho n`$ candidates for some fixed $`\rho>0`$ independent of large fixed $`L`$, once $`n`$ is sufficiently large depending on $`L`$. Fix
```math
 0\lt \eta\lt \min(\rho,\gamma)/20,\qquad K\ge100\quad\text{with }6/K\lt \eta.
```
Choose a fixed $`L`$ large enough to include all the prescribed indices and then $`\delta\le10^{-7}`$ so that
```math
 \max_F\alpha_F(L+1)\lt \delta,\qquad 100LK\delta\lt \eta.
```
This is possible by the decay above. Every noncenter has degree at most $`\delta n`$ for large $`n`$.

Choose all the partners outside the centers and with degree at most $`K`$. Within either graph require the chosen partners to be distinct, nonadjacent, and to have no common neighbor outside the centers. For each previous partner these conditions preclude at most $`1+K+K\delta n`$ vertices. The degree requirement excludes at most $`6n/K`$. Thus the choice is possible. The pairs with centers on the same side cannot clash, and opposite centers cannot clash by the prescriptions.

On either side mark all the neighbors outside the centers of the chosen partners. There are at most $`LK`$ marked vertices there, and each sees exactly one chosen partner. These marked vertices are still unpaired. Pair them one at a time to distinct fresh unmarked vertices of degree at most $`K`$ on the opposite side. To do so for $`x`$, avoid all neighbors of the center paired with its unique adjacent partner, leaving at least $`\gamma n`$ candidates. Also avoid the neighborhoods of all already paired noncenters on the opposite side. These exclude at most $`(L+2LK)\delta n`$ candidates. Excluding high degrees, centers, used and marked vertices still leaves a choice. This avoids every possible clash with an earlier pair, since only one paired neighbor of $`x`$ has a center as partner.

We have paired at most $`2L+2LK`$ vertices on each side. No unpaired vertex has a neighbor paired to a center. Consequently its weight is at most $`(2L+2LK)\delta n\lt n/100`$. Section 1 completes the packing.

### The only possible limiting profiles

If either side supports the empty profile, prescribe that profile there and any one supported profile on the other side. Thus both distributions are on nonempty sets.

If $`G`$ supports disjoint profiles $`P_1,P_2`$ and $`H`$ supports disjoint profiles $`Q_1,Q_2`$, use the following prescriptions.
* In $`G`$, the centers in $`P_1`$ get partners of profile $`Q_1`$, the rest of profile $`Q_2`$.
* In $`H`$, the centers in $`Q_1`$ get partners of profile $`P_2`$, the rest of profile $`P_1`$.

Whenever a center in $`G`$ has a partner adjacent to a center of $`H`$, the reverse adjacency is excluded. So a packing exists, a contradiction.

We may therefore suppose the supported profiles of $`G`$ are pairwise intersecting. A singleton would force its unique index to have limiting normalized degree one. Hence all supported profiles of $`G`$ have size at least two. By (1) and $`c_G+c_H\le3`$, we have $`c_G=2,c_H=1`$. All supported profiles of $`G`$ have size two and those of $`H`$ have size one.

A pairwise intersecting family of two-element sets with no common index consists of the three pairs from a triple $`A`$. Indeed two pairs meet in one index, a pair omitting that index is forced, and no fourth pair meets all three. A common index is again impossible by the maximum degree condition. In $`H`$ at least two singleton types occur. If three occur, assign the three centers in $`A`$ partners of these three different singleton types, and assign all other centers of $`G`$ any one of the three types. At each of the three corresponding centers in $`H`$ prescribe the pair from $`A`$ avoiding the one center assigned its type. At every other center of $`H`$ use any pair from $`A`$. This gives a packing, a contradiction. Thus exactly two singleton types occur, indexed by a set $`B`$.

### Removing the limiting qualification

Regard $`A,B`$ now as the corresponding actual vertices in each graph of the sequence. The number of edges within $`G-A`$ and within $`H-B`$ is $`o(n)`$, since the degrees at $`A`$ and $`B`$ sum to $`2n+o(n)`$ and $`n+o(n)`$ respectively. Call a vertex outside $`A`$ or $`B`$ clean if it is isolated in the respective remaining graph and has one of the supported profiles on $`A`$ or $`B`$. Each supported type occurs on linearly many clean vertices, and only $`o(n)`$ vertices fail to be clean outside the centers. For the latter assertion, each supported type has limiting frequency on those centers at least its mass $`p_F(I)`$, and the masses sum to one.

Suppose some $`w`$ outside $`B`$ has no neighbor in $`B`$. Write $`A=\{a_1,a_2,a_3\}`$ and $`B=\{b_1,b_2\}`$. Pair $`a_3`$ to $`w`$, and $`a_i`$ to a clean leaf at $`b_i`$ for $`i=1,2`$. Pair $`b_i`$ to a clean vertex of $`G`$ with profile $`A\setminus\{a_i\}`$. There are no clashes among these pairs, even if the centers on either side span edges. Match all the remaining neighbors of $`w`$ to fresh clean vertices of $`G`$ of type $`\{a_1,a_2\}`$. There are only $`o(n)`$ such neighbors. Now no future clash with the centers is possible.

Suppose instead some $`u`$ outside $`A`$ has at most one neighbor in $`A`$, say its neighbors there are contained in $`\{a_3\}`$. Pair $`b_1`$ to $`u`$, and $`b_2`$ to a clean vertex of $`G`$ of type $`\{a_1,a_2\}`$. Pair $`a_1,a_2`$ to clean leaves at $`b_1`$, and $`a_3`$ to a clean leaf at $`b_2`$. This creates no clash among paired vertices. Match all remaining neighbors of $`u`$ to fresh clean leaves at $`b_2`$, again using only $`o(n)`$ vertices. No future clash with the centers is possible here either.

In either construction every remaining nonisolated vertex of $`G-A`$ or $`H-B`$ can be matched to an unused isolate of the other, since only $`o(n)`$ vertices are nonisolated there. Every pair outside the centers already made also has an isolate on one side. Finishing arbitrarily on isolates gives a packing.

Thus every vertex outside $`A`$ has at least two neighbors in $`A`$, and every vertex outside $`B`$ at least one in $`B`$. These edges alone account for $`2(n-3)+(n-2)=3n-8`$ edges. Equality forces precisely the first two structural conditions.

If some $`a\in A,b\in B`$ satisfy $`d_G(a)+d_H(b)\le n-1`$, match them. Pair the two other centers from $`A`$ to leaves at $`b`$, which has linearly many leaves. Pair the remaining leaves at $`b`$ to unused nonneighbors of $`a`$, possible by the degree inequality. The remaining vertices of $`G`$ are independent and can be matched arbitrarily to the other star. There is no clash since all neighbors of $`b`$ received nonneighbors of $`a`$ and every leaf has just one neighbor. This contradiction proves the size theorem.

In our original mixed bound, when $`M/n\to\lambda\lt 1`$, take any $`\gamma`$ with $`0\lt \gamma\lt 1-\lambda`$. For $`M\ge3`$ the bound $`e(G)+e(H)+M\le3n-6`$ implies $`e(G)+e(H)\le3n-9`$. For $`M\lt 3`$ Section 1 suffices. Thus this regime gives no counterexamples even at $`3n-6`$.

## 3. Maximum degree almost the order

Suppose $`M/n\to1`$. Let $`v`$ have degree $`M=n-s`$ in $`G`$, interchanging graphs as needed. Thus $`2\le s=o(n)`$. Put $`D=G-v`$, and let $`S`$ be the $`s-1`$ nonneighbors of $`v`$ other than itself. The budget is
```math
 e(H)+e(D)\le n+2s-6. \tag{2}
```
For $`s\le3`$ we have $`e(G)+e(H)\le2n-3`$, so the Bollobás–Eldridge size theorem gives a packing for $`n\ge10`$ ([Theorem 1.3](https://arxiv.org/pdf/1508.03672#page=1)). We may take $`s\ge4`$.

If $`H`$ has an isolated vertex $`x`$, pair it to $`v`$ and take a uniform bijection on the remaining vertices. The expected number of clashes is
```math
 \frac{e(H)e(D)}{\binom{n-1}{2}}\le\frac{(n+2s-6)^2}{2(n-1)(n-2)}\lt 1
```
for large $`n`$. Thus assume $`H`$ has no isolated vertices.

If the minimum degree in $`H`$ is at least two, then $`e(D)\le2s-6`$ and the total excess over degree two in $`H`$ is at most $`4s`$. At most $`4s`$ vertices have degree greater than two and their degrees sum to at most $`12s`$. Hence some vertex $`x`$ of degree two has both neighbors of degree two. There are two nonadjacent vertices in $`S`$ since $`\binom{s-1}2>2s-6`$. Pair $`x`$ to $`v`$ and its neighbors to those two vertices. All clashes involving $`v`$ have been avoided. Under a random completion the expected number of clashes entirely among the remaining vertices is at most $`e(H)e(D)/\binom{n-3}2=O(s/n)`$. The two paired neighbors of $`x`$ have only one remaining edge each at most, so the expected number of other clashes is at most $`2e(D)/(n-3)=O(s/n)`$. This gives a packing.

### Leaves and a forbidden rectangle

It remains that $`H`$ has a leaf. Take any leaf $`x`$, with neighbor $`y`$ of degree $`h`$. Fix $`z\in S`$ of minimum degree $`g`$ in $`D`$ among the vertices of $`S`$. Pair $`x`$ to $`v`$ and $`y`$ to $`z`$. On the remaining $`m=n-2`$ vertices the only constraints imposed by these pairs are to avoid matching
```math
 X=N_H(y)\setminus\{x\}\quad\text{to}\quad Y=N_D(z).
```
Put $`r=m-|X|-|Y|=n-1-h-g`$. The remaining graphs have edge counts summing to at most
```math
 n+2s-6-h-g=r+2s-5.
```

If $`r\ge20s`$, use a uniform bijection avoiding $`X\times Y`$. Such bijections exist since $`|X|+|Y|\le m`$. Each specific assignment has probability at most $`1/r`$. Indeed a row in $`X`$ has $`m-|Y|\ge r`$ symmetric choices, while a row outside $`X`$ belongs to a class of $`m-|X|\ge r`$ equivalent rows competing for any specified column. Conditional on any possible first assignment, the smaller bijection is uniform with the two sets restricted, and its value of $`r`$ falls by at most one. Thus two specific assignments have probability at most $`1/(r(r-1))`$. An edge clash allows two orders, so the expected number of clashes is at most
```math
 \frac{(r+2s-5)^2}{2r(r-1)}\lt 1.
```
Consequently $`h+g>n-1-20s`$ for every choice of the leaf.

Since $`e(D)\ge(s-1)g/2`$ and $`e(H)\ge h`$, (2) gives $`(s-3)g/2\lt 22s`$. Thus $`g=O(1)`$ and every leaf neighbor has degree $`n-O(s)`$. Two distinct such neighbors would already account for at least $`2n-O(s)-1`$ edges in $`H`$, violating (2). All leaves therefore have the same neighbor $`y`$.

### The two centers

Write $`h=n-t`$. Since $`h\le M`$ we have $`s\le t=O(s)`$. Put $`B=H-y`$ and $`T=V(B)\setminus N_H(y)`$, of size $`t-1`$. Every vertex of $`T`$ has degree at least two in $`B`$, since $`H`$ has no isolates and all leaves are adjacent to $`y`$. Consequently
```math
 e(D)+e(B)\le 2s+t-6,\qquad e(B)\ge t-1,\qquad
 \frac{(s-1)g}{2}\le e(D)\le 2s-5.
```
In particular $`g\le3`$. We must match the neighbors of $`z`$ in $`D`$ to vertices of $`T`$ with no clash among them. An independent set of size $`g`$ in $`T`$ suffices.

For $`g\le1`$ this is immediate.

For $`g=2`$, $`e(D)\ge s-1`$ and $`e(B)\le s+t-5\le2t-5`$. For $`t\ge5`$ this is smaller than $`\binom{t-1}{2}`$.

For $`g=3`$, $`3(s-1)/2\le2s-5`$ implies $`t\ge s\ge7`$. In this case
```math
 e(B)\le t+s/2-9/2\le 3t/2-9/2
       \le\binom{t-1}2-\frac{(t-1)^2}{4}.
```
The last inequality is strict for $`t>7`$. If $`T`$ has no independent triple, Mantel's theorem on the complement forces equality throughout and $`s=t=7`$. In particular $`e(B)=6`$. Every vertex in $`T`$ has degree at least two in $`B`$, so all six edges lie in $`T`$ and $`B[T]`$ is 2-regular. It must consist of two triangles, since a six-cycle has an independent triple. Also $`9\le e(D)\le9`$, so $`D[S]`$ is 3-regular on six vertices. The three neighbors of $`z`$ cannot form a triangle, which would leave a component of order four and just two more vertices of degree three. Match two nonadjacent neighbors into one triangle of $`B[T]`$ and the third into the other. There is again no clash.

This leaves only $`g=2`$ with $`s=t=4`$ and $`T`$ a triangle. The bounds give $`e(B)=e(D)=3`$. Also every vertex of $`S`$ has degree at least two in $`D`$, so $`D[S]`$ is a triangle. The two original graphs are precisely the pair of disjoint unions of a star and a triangle excluded in the theorem.

In all other cases keep the pairs $`x,v`$ and $`y,z`$ and match the neighbors of $`z`$ into $`T`$ as above. There is now no clash among paired vertices. No future pair can cause a clash at $`v`$ or $`y`$. The two graphs $`D`$ and $`B`$ have only $`O(s)=o(n)`$ nonisolated vertices each. Match every remaining nonisolated vertex of either graph to an unused isolate of the other and finish arbitrarily on the remaining isolates. This avoids all remaining clashes.

The two regimes exhaust the possible limits of $`M/n`$. This proves the mixed theorem, including its equality assertion.


The [companion theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zak-square-bound.md) gives the sharp total edge bound at every square degree deficit in a fixed range below three times the order. See the [source and review notes](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zak-graph-packing-review.md).
