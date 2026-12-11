# The one-third threshold for ordinary eight-cycle connectivity

For $`0\lt\beta\lt1`$, consider the assertion that every sufficiently large $`n`$-vertex graph with at least $`\lceil n^{2-\beta}\rceil`$ edges contains a subgraph of at least $`c n^{2-2\beta}`$ edges in which every two distinct edges lie together on a simple cycle of length at most eight **in that subgraph**. Here $`c>0`$ is independent of $`n`$. Call the internal cycle condition $`C_8`$-connectivity. There is no extra requirement on incident edges.

**The assertion holds exactly when $`0\lt\beta\le1/3`$.** This answers the first question in [Fox and Sudakov, §3, p. 1061](https://people.math.ethz.ch/~sudakovb/cycle-connected.pdf). The positive direction, with an absolute constant, is [Li, Theorem 1.2](https://arxiv.org/abs/2606.06522v1). We prove the converse with a power saving.

**Theorem.** For every fixed $`0\lt\alpha\lt2/3`$ there is an $`\eta>0`$ such that for all sufficiently large $`n`$ there is a bipartite graph on $`n`$ vertices with $`\lceil n^{1+\alpha}\rceil`$ edges in which every $`C_8`$-connected subgraph has at most

```math
O_\alpha(n^{2\alpha-\eta})
```

edges. Substitute $`\alpha=1-\beta`$ to obtain the stated converse.

The [separate sparse estimate](sparse.md) gives the sharp order for $`0\lt\alpha\le1/3`$. We do not determine the sharp order in the intervening range $`1/3\lt\alpha\lt2/3`$.

## Outline

Start with a bipartite base graph of high girth. Replace each vertex by copies carrying a pair of polynomials. The colors on the base edges prescribe subspaces of allowed differences of these labels. Finally replace each labelled vertex by another set of copies.

* Projecting any qualifying subgraph to the base gives a tree of radius at most two. Within a single base edge, short paths give lists of possible translated edges. A random thinning bounds the number of edges there even if all the second copies are used.
* If the tree has many branches, interpolation forces all the neighbors of each leaf vertex to have a single polynomial label. The same argument makes the polynomial label at the center common to all pairs of branches.
* The two arcs of an eight-cycle now require **two different copies of that same center**. We choose the allowed copies by the one-sided common-neighbor obstruction from the [strong six-cycle construction](https://github.com/1337isnot1337/solved-conjectures/blob/e44a22f399c10238a1b14481fe79ce3375a6b3cd/research/erdos-584-strong-c6/proof.md). This bounds the total number of active labels across branches.

As the dimension parameter increases, the exponents of the graph order and degree in the subspace size $`D`$ approach three and two respectively. All dimensions are fixed before the field size tends to infinity.

## 1. The spaces of allowed shifts

Fix an integer $`k\ge2`$. Let $`p`$ tend to infinity through primes. Write $`F=\mathbb F_p`$, and let $`P_j`$ be the space of homogeneous polynomials of degree $`j`$ in three variables over $`F`$. Put

```math
r=\binom{k+1}{2},\quad R=\binom{k+2}{2},\quad
D=p^r,\quad W=P_k\times P_k,\quad
a=\frac{1}{8R},\quad f=\lfloor p^a\rfloor.
```

Thus $`\dim P_{k-1}=r`$, $`\dim P_k=R`$. We use colors $`1,\ldots,2f`$, viewed also as distinct field elements.

**Choice of lines.** There are $`2f`$ distinct projective lines with linear equations $`\ell_i=0`$ in the projective plane over $`F`$ such that for **any** $`R`$ disjoint pairs of colors, the only member of $`P_k`$ vanishing at all $`R`$ pairwise intersection points is zero. Here disjoint means no color occurs twice in the list of pairs.

To see this, choose independent uniform projective lines. Repetitions have probability $`O(f^2/p^2)`$. Fix one list of disjoint pairs and condition only on different lines within each pair. Their intersections are independent uniform projective points by symmetry. Choose any nonzero representatives for evaluation. Expose these points sequentially. As long as fewer than $`R`$ evaluations have been exposed, choose any nonzero member of $`P_k`$ annihilated by all of them. If the next evaluation is dependent on its predecessors, that polynomial must vanish at the new point. The probability of this event is at most $`2k/p`$, since a nonzero polynomial of degree $`k`$ has at most $`kp^2`$ zeros in $`F^3`$ by the polynomial root bound, and vanishing is invariant under nonzero rescaling. A union bound costs at most $`(2f)^{2R}2Rk/p=o(1)`$ in addition to the probability of repetitions. This proves the choice.

Define the subspaces and projections

```math
L_i=\{(A,iA): A\in \ell_i P_{k-1}\}\subset W,\qquad
\pi_i(B,C)=C-iB.
```

Each $`L_i`$ has size $`D`$. Distinct ones intersect only in zero. In $`W/L_i`$ write $`V_j`$ for the image of $`L_j`$ for $`j\ne i`$, with the fixed $`i`$ suppressed. The map $`\pi_i`$ factors through this quotient and is injective on each $`V_j`$, with image $`\ell_j P_{k-1}`$. Consequently

1. Every nonzero coset in $`W/L_i`$ belongs to at most $`k`$ of the $`V_j`$. If it belongs to one, its image under $`\pi_i`$ is nonzero and must be divisible by every corresponding distinct linear factor.
2. For distinct $`j,h\ne i`$, $`|V_j\cap V_h|\le p^{r-k}`$. Indeed the image must be divisible by $`\ell_j\ell_h`$ and $`\dim P_{k-2}=r-k`$.

One useful consequence is the following bound on sets of cosets.

**Lemma 1.** If $`\mathcal C\subset W/L_i`$ has all its nonzero differences in the union of the $`V_j`$, then $`|\mathcal C|\le D`$.

**Proof.** This holds if the set is empty or contained in any translate of a single $`V_j`$. Otherwise fix $`c_0\in\mathcal C`$. For each $`j`$ choose $`c_j\in\mathcal C`$ outside $`c_0+V_j`$. Every member in $`c_0+V_j`$ belongs to some $`c_j+V_h`$ with $`h\ne j`$. Two such translates intersect in at most $`p^{r-k}`$ points. Sum over the indices. The bound is $`(2f)^2p^{r-k}\le D`$.

## 2. A family of subsets for the second copies

The next lemma has no graph-theoretic hypotheses. It is important that the bound applies to any collection with pairwise intersections of size at least two. There is no restriction on which elements witness the intersections.

**Lemma 2.** For any fixed $`r`$ as above and any $`\varepsilon>0`$, there are constants $`0\lt c\lt\varepsilon`$ and $`\delta>0`$ such that for all large $`p`$ there exists a system of $`t`$ indexed subsets $`A_1,\ldots,A_t`$ of a set $`\Omega`$ of size $`T`$, with

```math
t\le D,\qquad t\asymp T\asymp D,\qquad \rho\asymp p^{-c},
```

having these properties.

1. Each subset has size $`\rho T`$ and each element occurs in $`\rho t`$ subsets.
2. If $`I\subseteq\{1,\ldots,t\}`$ and $`|A_i\cap A_j|\ge2`$ for all different $`i,j\in I`$, then $`|I|\le \rho t p^{-\delta}`$.

**Proof.** We give the deduction from [Lemmas 1 and 2 of the matrix construction](https://github.com/1337isnot1337/solved-conjectures/blob/e44a22f399c10238a1b14481fe79ce3375a6b3cd/research/erdos-584-strong-c6/proof.md). Only the rigidity and separating-direction statements of those lemmas are needed. In particular, a bound on the number of edges of a strongly connected subgraph alone would not give property 2.

To specify the parameters in the cited lemmas, choose an integer $`K\ge32`$ and let

```math
r_0=K^6+K,\quad
s_0=4K(K+1)+(2K-1)K^4+K,\quad
L=K(r_0+s_0),\quad
a_0=\frac{1}{2Kr_0(2r_0+3)}.
```

Take $`K`$ so large that $`c=r s_0/(r_0+s_0)\lt\varepsilon`$. Use a second prime $`q`$ between $`D^{1/L}/2`$ and $`D^{1/L}`$ by Bertrand's postulate. Work over $`\mathbb F_q`$. Put $`N=q^{Kr_0}`$, $`Q=q^{Ks_0}`$.

The cited slope lemma gives $`\mathcal S`$ of size asymptotic to $`N`$ in the $`r_0\times s_0`$ matrices. For every $`r_0\times s_0`$ matrix $`M`$ there is a nonzero $`K\times r_0`$ matrix $`J`$ with $`JS=JM`$ for at most one $`S\in\mathcal S`$.

Index the subsets by all $`(X,U)`$ of shapes $`K\times r_0`$ and $`K\times s_0`$. Take as ground set all $`(S,V)`$ with $`S\in\mathcal S`$ and $`V`$ of shape $`K\times s_0`$. Declare

```math
(S,V)\in A_{X,U}\quad\Longleftrightarrow\quad U=XS+V.
```

Then $`t=NQ=q^L`$, $`T=|\mathcal S|Q`$, $`\rho=1/Q`$. These satisfy the size and incidence requirements.

In a collection as in property 2, no two different pairs can have the same $`X`$, by disjointness. Write $`U=g(X)`$ on the selected domain. For all distinct selected $`X,Y`$ we have

```math
g(X)-g(Y)=(X-Y)S
```

for at least two different slopes, since $`S`$ determines $`V`$ in the first subset. In particular $`wX=wY`$ implies $`wg(X)=wg(Y)`$ for every row $`w`$. If the domain had at least $`Nq^{-a_0}`$ points, the cited rigidity lemma would give $`g(X)=XM+B`$ on more than $`N/q`$ of them. Two of these points lie on one line parallel to the separating matrix $`J`$ for $`M`$. Substitution gives $`JS=JM`$ for two different slopes, a contradiction. Thus the size is below $`Nq^{-a_0}`$. Take $`\delta=r a_0/(2L)`$ and use $`N=\rho t`$ to prove property 2.

## 3. The graph

Use Lemma 2 with $`\varepsilon=a/8`$. Fix

```math
b=\min\{a/8,\delta/4\},\qquad \lambda=p^{-b}.
```

Take a simple bipartite base graph $`B`$ of girth at least ten, with $`f^9`$ vertices per side, maximum degree at most $`f`$ and at least $`f^{10}/2`$ edges. For existence take a maximal graph subject to the first three conditions. If the edge count were smaller, more than half of each side would have degree less than $`f`$. A vertex sees at most $`1+f+\cdots+f^7`$ vertices within seven steps, so for large $`f`$ one could join two unsaturated vertices at distance greater than seven without creating a cycle of length at most eight. Give the edges a proper coloring with the $`2f`$ colors, greedily.

Replace each base vertex $`v`$ by the vertices $`(v,x)`$, $`x\in W`$. Over a base edge $`e=uv`$ of color $`i`$, permit an edge between $`(u,x)`$ and $`(v,y)`$ exactly when $`x-y\in L_i`$. Retain each permitted edge independently with probability $`\lambda`$. Call the resulting graph $`G_0`$. Write $`v_0=2 f^9 p^{2R}`$ for its order. Its edge count has mean $`e(B)|W|D\lambda`$, so with probability tending to one

```math
e(G_0)/v_0\ge fD\lambda/8.
```

For each vertex $`u`$ of $`G_0`$ and each base edge incident with its base vertex, assign the $`D`$ potential neighbors $`v`$ over that edge to the $`t`$ indices of Lemma 2 as equally as possible. In particular each index is used at most $`2D/t`$ times per base edge. Write $`A_u(v)`$ for the assigned subset. The assignments may be made before thinning. They are made separately at the two ends. At a given $`u`$ use the **same** ground set and family for all incident base edges.

Our final graph $`G`$ has vertices $`(u,\omega)`$ for $`u\in V(G_0)`$ and $`\omega\in\Omega`$. Over each retained edge $`uv`$ of $`G_0`$ place all edges between $`\{u\}\times A_u(v)`$ and $`\{v\}\times A_v(u)`$. In particular

```math
n_p=|V(G)|=v_0 T,\qquad
e(G)/n_p\ge fD\lambda\rho^2 T/8
```

on the edge-count event. Also, for any $`(u,\omega)`$ its degree is at most

```math
f\cdot (2D/t)\cdot (\rho t)\cdot(\rho T)=2 f D\rho^2 T.
```

Indeed the middle two factors bound how many potential neighbors of $`u`$ per base edge are accessible to this copy. We do not use thinning in this degree bound.

Let $`H`$ be an internally $`C_8`$-connected subgraph with at least two edges. Discard isolated vertices and call all remaining vertices active. All its vertices have degree at least two. Any two vertices are on a common short cycle by picking incident edges. Hence the diameter is at most four and opposite pairs are at distance at most three.

The projection $`\mathcal T`$ formed by the base edges used by $`H`$ is connected and has diameter at most four. It is a tree. Indeed a breadth-first tree rooted at any vertex has depth at most four, so an extra edge would yield a cycle of length at most nine. The intermediate projection to $`G_0`$ may have vertices of degree one. The short-distance bounds still hold there by projecting paths.

## 4. Controlling a single base edge

Fix a base edge $`e=uv`$ of color $`i`$, with $`u`$ on the left. In the first replacement its permitted edges split into complete bipartite graphs, one on the two copies of each coset of $`L_i`$. Call a coset active at $`e`$ if the projection of $`H`$ to $`G_0`$ uses an edge there, and count only endpoints of such edges when discussing activity at this base edge.

Take two different active cosets $`C,C'`$, an active label $`x\in C`$ at $`u`$ and an active label $`y\in C'`$ at $`v`$. They cannot be joined by an edge. Hence there is a path of length three between them in the projection to $`G_0`$. In the base tree a walk of length three between adjacent vertices either goes back and forth on their edge or makes a two-step excursion at one end of it. The first case cannot change the coset. In the second case the colors are $`i,j,j`$ or $`j,j,i`$ for some $`j\ne i`$. It follows that $`C'-C\in V_j`$. By Lemma 1 at most $`D`$ cosets are active at $`e`$.

For each possible color $`j`$ there is a unique $`t_j\in L_j`$ representing the difference $`C'-C`$, by the trivial intersection of $`L_j`$ with $`L_i`$. There are at most $`k`$ such colors. For the first walk pattern the initial edge over $`e`$ must have labels $`(x,y-t_j)`$. For the second pattern the final edge over $`e`$ must have labels $`(x+t_j,y)`$. Thus at least one edge on the following list must be present.

```math
(x,y-t_j),\qquad (x+t_j,y)
\qquad (j\ne i,\ C'-C\in V_j).
```

We may include both patterns and all the possible colors on this list, even if the appropriate incident edge of that color is absent in the base.

**Lemma 3.** With probability tending to one in the thinning of the first replacement, for every choice of $`H`$ and every $`e`$, at most one active coset has at least $`s`$ active labels at each endpoint, for a constant $`s=s(k)`$.

**Proof.** Fix the base edge, two different cosets, $`s`$ distinct labels at $`u`$ in the first and $`s`$ at $`v`$ in the second. For each of the $`s^2`$ pairs consider the list just displayed. If any list is empty the required paths are impossible. Otherwise each list has size at most $`2k`$. Each edge occurs on at most $`2k`$ lists, since the translations for a fixed color and pattern are injective on the pairs. Greedy selection gives at least $`s^2/(4k^2)`$ disjoint lists. The probability all the lists are hit is therefore at most

```math
(2k p^{-b})^{s^2/(4k^2)}.
```

There are at most $`v_0^{2s}`$ choices, where $`v_0=2f^9 p^{2R}`$ is the order of $`G_0`$. Indeed the two ordered tuples of vertices in $`G_0`$ determine the base edge and both cosets. Choose $`s`$ so that $`b s^2/(4k^2)>2s(2R+9a)`$. The union bound tends to zero. Two cosets with at least $`s`$ active labels on both sides would have given a forbidden choice, proving the lemma.

In the projection to $`G_0`$ at each base edge one exceptional coset can contribute at most $`D^2`$ edges, and each other active coset at most $`sD`$. Therefore the number of edges over any one base edge is at most $`(s+1)D^2`$. Each retained edge contributes at most $`(\rho T)^2`$ final edges. Fix a choice of $`G_0`$ satisfying both the edge count and Lemma 3. We have established for every $`H`$ and every base edge $`e`$ the bound

```math
\#\{\text{edges of }H\text{ over }e\}\le(s+1)D^2\rho^2 T^2.
```

## 5. Many branches force one common center label

Choose a center of the tree $`\mathcal T`$ so that every vertex lies within two steps of it. Call its neighbors the arms, denoted $`b_i`$ according to the distinct colors $`i`$ of their edges to the center. We refer to the vertices at distance two as leaves. A turn is a path from the center through an arm to a leaf, with its two colors in order. If there are at most $`(4R+2)f`$ turns, there are $`O_k(f)`$ base edges in the tree and Section 4 gives

```math
e(H)=O_k(fD^2\rho^2 T^2).
```

Suppose from now on that there are more turns than this. For any fixed arm $`b_i`$, the turns on other arms include $`R`$ with disjoint color pairs. Indeed a single color occurs first on at most $`f`$ turns, and second on at most $`f`$ turns, once per arm. If a maximal collection of turns on other arms with disjoint pairs had size less than $`R`$, its fewer than $`2R`$ colors would cover all turns except possibly the at most $`f`$ on arm $`b_i`$. Also, more than $`k`$ arms have a leaf.

Write the polynomial label of a vertex for its coordinate in $`W`$, forgetting the last copy index in $`\Omega`$.

**Lemma 4.** In this many-branch case the following hold.

1. Over a fixed arm $`b_i`$ all active polynomial labels $`y`$ have the same $`\pi_i(y)=C_i`$.
2. For each active vertex over a leaf, all its neighbors in $`H`$ have the same polynomial label.
3. There is one $`z\in W`$ with the following property. For any two active vertices over leaves on different arms, every four-edge path in $`H`$ between them goes through the base center with polynomial label $`z`$.

**Proof.** Fix two active polynomial labels $`y,y'`$ above $`b_i`$. For each of the $`R`$ selected turns on other arms, say of colors $`j,h`$, take one active vertex of polynomial label $`x`$ over its leaf. It is on the opposite side from the two vertices over $`b_i`$. Each reaches it in at most three steps, and the base distance is three. Both paths must project to the unique tree path. Thus

```math
y-x,\ y'-x\in L_i+L_j+L_h.
```

It follows that $`\pi_i(y-y')`$ vanishes at the intersection of $`\ell_j=0`$ and $`\ell_h=0`$. Interpolation on the selected turns gives $`\pi_i(y-y')=0`$. This proves part 1.

For a leaf edge of color $`h`$ on arm $`b_i`$, all neighbors of a fixed vertex over that leaf lie above $`b_i`$. Any difference of their polynomial labels belongs to $`L_h`$ and has zero image under $`\pi_i`$. Since $`h\ne i`$, the difference is zero. This proves part 2. The copy indices of these neighbors need not agree.

For part 3 use only the arms having leaves. For each such $`i`$ fix a vertex over one leaf and let $`y_i`$ be the polynomial label of its neighbors. For different $`i,j`$, the two fixed leaf vertices are at base distance four. They lie on a common short cycle. It has length eight and both arcs between them must follow the four-edge tree path. Thus some polynomial label at the center belongs to

```math
(y_i+L_i)\cap(y_j+L_j).
```

In particular for all these $`i,j`$ we obtain the polynomial congruence

```math
\pi_j(y_i)\equiv C_j\pmod{\ell_i}.
```

Indeed applying $`\pi_j`$ to the intersection label gives $`C_j`$, and the difference from $`y_i`$ has both components divisible by $`\ell_i`$. The congruence holds also for $`j=i`$.

Fix two distinct arm colors $`u,v`$ having leaves. There is a unique $`z\in W`$ with $`\pi_u(z)=C_u`$ and $`\pi_v(z)=C_v`$, by solving two linear equations with determinant a nonzero field element. For every $`i`$ having leaves, the two congruences with $`j=u,v`$ now imply that both components of $`z-y_i`$ are divisible by $`\ell_i`$. Hence, for any $`j`$ having leaves,

```math
\pi_j(z)-C_j\equiv0\pmod{\ell_i}
```

for every such $`i`$. There are more than $`k`$ distinct linear factors and the degree is at most $`k`$. Thus $`\pi_j(z)=C_j`$ for every such $`j`$. On any four-edge path as in part 3 the center label has these prescribed projections for the two arms used, by part 1. Two distinct projections determine it uniquely. This proves Lemma 4.

## 6. The two arcs and the number of active labels

Let $`w`$ be the vertex of $`G_0`$ at the base center with polynomial label $`z`$ from Lemma 4. For each arm $`b_i`$ with leaves, let $`Y_i`$ consist of the vertices $`v`$ of $`G_0`$ above this arm that occur as endpoints of edges of $`H`$ over one of its leaf edges, after forgetting copy indices. Only leaf incidences enter this definition.

Fix $`v\in Y_i`$, $`v'\in Y_j`$ on different arms. Choose any actual leaf edges of $`H`$ witnessing them. A cycle through the two edges has two four-edge arcs between their leaf endpoints. By Lemma 4 both arcs use the same **vertex of $`G_0`$** at each arm, namely $`v,v'`$, and the same vertex $`w`$ at the center. The cycle is simple in $`G`$, so its two central copies are distinct. In particular $`wv,wv'`$ are retained edges and

```math
|A_w(v)\cap A_w(v')|\ge2.
```

Furthermore every copy of $`v`$ used on a leaf edge has copy index in $`A_v(w)`$. Indeed we were free to take that very edge as the first of the two edges on the cycle.

Count the indices of the assigned subsets at $`w`$. The indices used by the $`Y_i`$ on just one arm each account for at most $`2D/t`$ vertices per index. All the indices used on at least two different arms form a family satisfying Lemma 2, property 2. To compare any two distinct such indices, we can realize them on different arms. This handles the absence of an intersection condition within an arm. Since each index is used at most $`2fD/t`$ times in total, we get

```math
\sum_i |Y_i|\le 2D+2fD\rho p^{-\delta}.
```

At most $`\rho T`$ copies of each of these vertices occur on leaf edges, each of degree at most $`2fD\rho^2 T`$. Combining this count with Section 4 for the at most $`f`$ base edges at the center gives

```math
e(H)=O_k\left(fD^2\rho^2T^2+
 f^2D^2\rho^4T^2p^{-\delta}\right).
```

Here the term $`fD^2\rho^3 T^2`$ was absorbed using $`\rho\le1`$. The same estimate covers the small tree case.

## 7. Exponents and graph orders

Let

```math
\sigma=2r+a-b-2c,\qquad
\nu=2R+9a+r,\qquad
\tau=\min\{a-2c-2b,\delta-2b\}>0.
```

The sign follows from $`c\lt a/8`$, $`b\le a/8`$ and $`b\le\delta/4`$. The graph order is $`n_p\asymp_k p^\nu`$. The edge count divided by the order is at least a constant times $`fD\lambda\rho^2 T\asymp_k p^\sigma`$. Dividing the bound in Section 6 by $`(fD\lambda\rho^2 T)^2`$ gives

```math
O_k\left(p^{2b-a+2c}+p^{2b-\delta}\right)
=O_k(p^{-\tau}).
```

Thus every qualifying subgraph has $`O_k(p^{2\sigma-\tau})`$ edges, including the one-edge case.

Choose the parameters of Lemma 2 as functions of $`k`$ only. As $`k\to\infty`$, $`r/R\to1`$ and $`\sigma/\nu\to2/3`$. For any fixed $`0\lt\alpha\lt2/3`$ choose $`k`$ with $`\alpha\lt\sigma/\nu`$. For large $`n`$ take a prime $`p`$ between $`C n^{\alpha/\sigma}`$ and twice that number by Bertrand's postulate. The constant $`C`$ is taken large enough that $`e(G)/n_p\ge4 n^\alpha`$. We have $`n_p=o(n)`$. Take $`\lfloor n/n_p\rfloor`$ disjoint copies and pad to order $`n`$ with isolated vertices. This gives at least $`2n^{1+\alpha}`$ edges. A qualifying subgraph with at least two edges has all its edges in one copy. Its size is therefore at most

```math
O_\alpha(n^{2\alpha-\eta}),\qquad
\eta=\alpha\tau/\sigma>0.
```

Delete excess edges to achieve the prescribed count. The internal cycle requirement ensures that deletion cannot create a new qualifying subgraph. This proves the theorem.
