# Faithful universal graphs for graphs without a complete minor

Claude and Cinna Davis · 27 December 2026

Graphs are finite and simple, and $`\log`$ is the logarithm to base $`2`$. A graph $`U`$ *contains* $`G`$ if $`G`$ is isomorphic to a subgraph of $`U`$, not necessarily induced. A *model* of $`K_s`$ in $`U`$ is a family of $`s`$ pairwise disjoint nonempty connected sets of vertices, called *branch sets*, such that there is an edge between any two of them. So $`U`$ has a $`K_s`$ minor if and only if it has a model of $`K_s`$. If $`U`$ has no $`K_s`$ minor, it is *$`K_s`$-minor-free*.

Let $`u_t(n)`$ be the smallest number of vertices of a $`K_t`$-minor-free graph that contains every $`K_t`$-minor-free graph with $`n`$ vertices. Such a graph is called faithful, because it belongs to the class itself. [Bastide, Esperet, Groenland, Hilaire, Rambaud and Wesolek](https://arxiv.org/abs/2504.19582) proved that $`u_t(n)\ge 2^{(n-t-2)/(t-2)}`$ for $`t\ge4`$. This bound becomes weaker as $`t`$ grows. They expect a bound of the form $`2^{\omega_t(1)n}`$ and ask:

> **[Problem 6.3](https://arxiv.org/pdf/2504.19582#page=27).** Is there an absolute constant $`c`$ such that for every integer $`t`$, the class of $`K_t`$-minor-free graphs has faithful subgraph-universal graphs of order $`n\mapsto 2^{cn}`$?

**The answer is no.** We give a short proof first, and then a stronger bound with a longer proof.

**Theorem 1.** For every $`t\ge4`$ there is a constant $`C_t`$ such that for every $`n\ge t`$, every $`K_t`$-minor-free graph that contains all $`n`$-vertex graphs of pathwidth at most $`t-2`$ has at least $`C_t^{-1}(t-2)^{(n-t+1)/2}`$ vertices.

Graphs of pathwidth at most $`t-2`$ are $`K_t`$-minor-free. So $`u_t(n)\ge C_t^{-1}(t-2)^{(n-t+1)/2}`$. For a constant $`c`$ as in Problem 6.3 this gives $`\frac12\log(t-2)\le c`$ for every $`t\ge4`$, which is false.

**Theorem 2.** There are constants $`c,C\gt0`$ such that for every $`t\ge4`$ and all $`n\ge n_0(t)`$

```math
2^{\,c\,t\,n}\;\le\;u_t(n)\;\le\;2^{\,C\,t(\log t)^{3/2}\,n}.
```

So the exponent grows linearly in $`t`$, up to a power of $`\log t`$. The lower bound also holds if the $`K_t`$-minor-free graph is only required to contain the $`K_t`$-minor-free $`n`$-vertex graphs of pathwidth less than $`2t`$.

We use that a $`K_t`$-minor-free graph with $`N`$ vertices has at most $`d_tN`$ edges, where $`d_t=O(t\sqrt{\log t})`$ ([Kostochka](https://doi.org/10.1007/BF02579141), [Thomason](https://doi.org/10.1017/S0305004100061521)). So every such graph has a vertex of degree at most $`2d_t`$. By removing such vertices one by one we see that the graph has at most $`D_tN`$ cliques, where $`D_t=2^{2d_t}`$. (A clique is a nonempty set of pairwise adjacent vertices.)

## 1. Proof of Theorem 1

Put $`k=t-2\ge2`$. For a word $`u=(u_1,\dots,u_{n-k-1})`$ over the alphabet $`\{1,\dots,k\}`$ we define a graph $`G_u`$ with vertices $`v_0,\dots,v_{n-1}`$. The set $`Z_0=\{v_0,\dots,v_k\}`$ is a clique. Let $`s\ge1`$ and suppose that the clique $`Z_{s-1}`$ is defined, that it has $`k+1`$ elements and that $`v_{k+s-1}`$ is its element with the largest index. Order the other $`k`$ elements by index and let $`z`$ be the $`u_s`$-th of them. The new vertex $`v_{k+s}`$ is adjacent to the $`k`$ vertices of $`Z_{s-1}\setminus\{z\}`$ and to no other earlier vertex, and $`Z_s=(Z_{s-1}\setminus\{z\})\cup\{v_{k+s}\}`$.

The sets $`Z_0,Z_1,\dots`$ are the bags of a path-decomposition of $`G_u`$ of width $`k`$. Each $`v_{k+s}`$ with $`s\ge1`$ is adjacent to $`v_{k+s-1}`$, since $`v_{k+s-1}`$ is not the removed vertex. So for every $`s\ge1`$ the set $`\{v_{k+s},v_{k+s+1},\dots,v_{n-1}\}`$ is connected.

Let $`U`$ be a $`K_{k+2}`$-minor-free graph that contains all graphs $`G_u`$. For every $`u`$ choose an injective map $`\varphi_u:V(G_u)\to V(U)`$ that maps edges to edges.

**Claim.** If $`\varphi_u(v_i)=\varphi_{u'}(v_i)`$ for $`i=0,\dots,k`$ and for $`i=n-1`$, then $`u=u'`$.

*Proof.* Write $`\varphi=\varphi_u`$ and $`\varphi'=\varphi_{u'}`$. Suppose that $`u\ne u'`$. Then there is a least $`s\ge1`$ with $`u_s\neq u'_s`$ or $`\varphi(v_{k+s})\ne\varphi'(v_{k+s})`$. By the choice of $`s`$ the two constructions agree up to step $`s-1`$, and $`Q:=\varphi(Z_{s-1})=\varphi'(Z_{s-1})`$ is a clique with $`k+1`$ elements. Let $`x=\varphi(v_{k+s})`$ and $`x'=\varphi'(v_{k+s})`$, and let

```math
W=\varphi(\{v_{k+s},\dots,v_{n-1}\})\cup\varphi'(\{v_{k+s},\dots,v_{n-1}\}).
```

Both sets in this union are connected and contain the vertex $`\varphi(v_{n-1})=\varphi'(v_{n-1})`$. So $`W`$ is connected. It is disjoint from $`Q`$, because $`\varphi`$ and $`\varphi'`$ are injective.

If $`u_s\ne u'_s`$, then there are two different vertices $`z,z'\in Q`$ such that $`x`$ is adjacent to all vertices of $`Q\setminus\{z\}`$ and $`x'`$ is adjacent to all vertices of $`Q\setminus\{z'\}`$. So every vertex of $`Q`$ has a neighbour in $`W`$. The set $`W`$ and the $`k+1`$ single vertices of $`Q`$ form a model of $`K_{k+2}`$. This is a contradiction.

If $`u_s=u'_s`$, then $`x\ne x'`$, and there is one vertex $`z\in Q`$ such that $`x`$ and $`x'`$ are both adjacent to all vertices of $`Q\setminus\{z\}`$. Take a spanning tree of the graph induced by $`W`$ and remove an edge of the path between $`x`$ and $`x'`$ in this tree. We obtain a partition of $`W`$ into two connected sets with an edge between them, one of which contains $`x`$ and the other $`x'`$. With the $`k`$ single vertices of $`Q\setminus\{z\}`$ they form a model of $`K_{k+2}`$. This is a contradiction. ∎

Let $`N=|V(U)|`$. There are at most $`(k+1)!\,D_tN`$ choices for the sequence $`\varphi_u(v_0),\dots,\varphi_u(v_k)`$, since its elements form a clique, and at most $`N`$ choices for $`\varphi_u(v_{n-1})`$. By the claim the number of words satisfies

```math
(t-2)^{n-t+1}=k^{n-k-1}\le(t-1)!\,D_tN^2 .
```

This proves Theorem 1 with $`C_t=((t-1)!\,D_t)^{1/2}`$. ∎

## 2. Setting for the lower bound in Theorem 2

If $`4\le t\lt t_0`$ for a constant $`t_0`$, then the lower bound in Theorem 2 follows from Theorem 1 with $`c\le 1/(4t_0)`$. So we may assume that $`t`$ is larger than a suitable constant. Put

```math
\kappa=\left\lceil\frac{3t}{\log t}\right\rceil,\qquad q=t-\kappa,\qquad a=\lceil3\log t\rceil,\qquad \beta=\left\lfloor\frac{q}{4\kappa}\right\rfloor,\qquad \varepsilon=2^{-16}.
```

Then $`\kappa`$ and $`a`$ are $`o(q)`$ and $`a=o(\kappa)`$ as $`t\to\infty`$, and $`q/(4\kappa)=(1-o(1))\frac{\log t}{12}`$. We use several inequalities between these numbers which hold when $`t`$ is large.

For a matrix $`M\in\{0,1\}^{q\times q}`$ let $`B(M)`$ be the graph that consists of two disjoint cliques $`P=\{p_1,\dots,p_q\}`$ and $`R=\{r_1,\dots,r_q\}`$ and the edges $`p_xr_y`$ for all $`(x,y)`$ with $`M(x,y)=1`$. Let $`\Sigma`$ be the set of all $`M\in\{0,1\}^{q\times q}`$ with the following properties.

1. $`B(M)`$ is $`K_t`$-minor-free.
2. If $`|X|\ge a`$ and $`|Y|\ge a`$ for sets $`X`$ of rows and $`Y`$ of columns, then $`M(x,y)=1`$ for some $`x\in X`$ and $`y\in Y`$.
3. Every row and every column of $`M`$ has at least $`2q/5`$ ones.

**Lemma 3.** If $`t`$ is large, then $`|\Sigma|\ge2^{q^2-1}`$.

*Proof.* Let $`M`$ be uniformly random. We show that each property fails with probability $`o(1)`$. For property 3 this follows from Chernoff's inequality. The expected number of pairs $`(X,Y)`$ with $`|X|=|Y|=a`$ that violate property 2 is at most $`q^{2a}2^{-a^2}\le2^{a(2\log t-a)}\le 2^{-a\log t}=o(1)`$.

Suppose that $`B(M)`$ has a model of $`K_t`$. Let $`h`$ be the number of branch sets that meet both $`P`$ and $`R`$. Let $`X_1,\dots,X_b`$ be the branch sets contained in $`P`$, and let $`Y_1,\dots,Y_{b'}`$ be the branch sets contained in $`R`$. Then $`h+b+b'=t=q+\kappa`$, and $`h+\sum_i|X_i|\le q`$. Suppose first that $`b\ge b'`$. We obtain

```math
b'=q+\kappa-h-b\;\ge\;\kappa+\sum_{i=1}^{b}(|X_i|-1)\;\ge\;\kappa+b-b_1,
```

where $`b_1`$ is the number of $`i`$ with $`|X_i|=1`$. So $`b'\ge\kappa`$ and $`b_1\ge\kappa+b-b'\ge\kappa`$. Hence there are a set $`A\subseteq P`$ with $`|A|=\kappa`$ and disjoint nonempty sets $`Y_1,\dots,Y_\kappa\subseteq R`$ such that every vertex of $`A`$ has a neighbour in each $`Y_j`$. For fixed sets $`A,Y_1,\dots,Y_\kappa`$ the probability of this is

```math
\prod_{j=1}^{\kappa}\left(1-2^{-|Y_j|}\right)^{\kappa}\le\exp\Big(-\kappa\sum_{j=1}^{\kappa}2^{-|Y_j|}\Big)\le\exp\left(-\kappa^2\,2^{-q/\kappa}\right),
```

by convexity and $`\sum_j|Y_j|\le q`$. We have $`q/\kappa\le\frac13\log t`$, so the last term is at most $`\exp(-\kappa^2t^{-1/3})\le\exp(-9t^{5/3}/(\log t)^2)`$. There are at most $`2^q(\kappa+1)^q\le 2^{2t\log t}`$ choices for $`A`$ and the sets $`Y_j`$. So the probability that such sets exist is $`o(1)`$. The case $`b'\ge b`$ is the same with rows and columns exchanged. So property 1 fails with probability $`o(1)`$ too. ∎

Let $`m\ge2`$. For a word $`w=(M_1,\dots,M_m)\in\Sigma^m`$ let $`G_w`$ be the graph whose vertex set is the union of $`m+1`$ disjoint cliques $`A_0,\dots,A_m`$ with $`A_i=\{\alpha_{i,1},\dots,\alpha_{i,q}\}`$, and whose other edges are the edges $`\alpha_{i-1,x}\alpha_{i,y}`$ with $`1\le i\le m`$ and $`M_i(x,y)=1`$.

This graph has $`q(m+1)`$ vertices. It has pathwidth at most $`2q-1`$, with bags $`A_{i-1}\cup A_i`$. It is $`K_t`$-minor-free. Indeed, if $`V(G_1)\cap V(G_2)`$ is a clique in both of the graphs $`G_1`$ and $`G_2`$ and $`G_1\cup G_2`$ has a $`K_t`$ minor, then $`G_1`$ or $`G_2`$ has a $`K_t`$ minor. The graph $`G_w`$ is obtained from copies of $`B(M_1),\dots,B(M_m)`$ by $`m-1`$ such unions along the cliques $`A_1,\dots,A_{m-1}`$.

In Sections 3 to 5, $`U`$ is a $`K_t`$-minor-free graph with $`N`$ vertices that contains $`G_w`$ for every $`w\in\Sigma^m`$. For every $`w`$ we fix an injective map $`\varphi_w:V(G_w)\to V(U)`$ that maps edges to edges, and we write $`Q_i^w=\varphi_w(A_i)`$. These are $`m+1`$ disjoint cliques with $`q`$ vertices.

The following consequence of property 2 is used often. If $`X\subseteq Q_{i-1}^w`$ and $`|X|\ge a`$, then fewer than $`a`$ vertices of $`Q_i^w`$ have no neighbour in $`X`$. The same holds with $`Q^w_{i-1}`$ and $`Q^w_i`$ exchanged.

## 3. Two lemmas on complete minors

**Lemma 4.** If $`t`$ is large, then for every $`w\in\Sigma^m`$ and $`1\le i\le m`$ there are at most $`(1-\varepsilon)q^2`$ edges of $`U`$ between $`Q_{i-1}^w`$ and $`Q_i^w`$.

*Proof.* Write $`P=Q_{i-1}^w`$ and $`R=Q_i^w`$, and suppose that fewer than $`\varepsilon q^2`$ of the pairs in $`P\times R`$ are not edges of $`U`$. Call $`p\in P`$ *bad* if it has more than $`4\varepsilon q`$ non-neighbours in $`R`$. There are fewer than $`q/4`$ bad vertices.

Choose disjoint sets $`S_1,\dots,S_\kappa\subseteq R`$ with $`\beta`$ elements each, uniformly at random. This is possible, since $`\kappa\beta\le q/4`$. The probability that a fixed vertex $`p\in P`$ that is not bad has no neighbour in a fixed $`S_j`$ is at most $`(4\varepsilon)^\beta=2^{-14\beta}`$. For large $`t`$ we have $`\beta\ge\frac{\log t}{13}`$, so $`2^{-14\beta}\le t^{-14/13}`$ and $`\kappa\,2^{-14\beta}\le\frac18`$. So the expected number of vertices $`p`$ that are not bad and have no neighbour in at least one of the sets $`S_j`$ is at most $`q/8`$. Fix a choice of $`S_1,\dots,S_\kappa`$ for which there are at most $`q/8`$ such vertices $`p`$. Let $`F`$ be the set that consists of these vertices and of all bad vertices. So $`|F|\le 3q/8`$, and every vertex of $`P\setminus F`$ has a neighbour in each $`S_j`$.

Let $`O=R\setminus(S_1\cup\dots\cup S_\kappa)`$. Then $`|O|\ge3q/4`$. We show with Hall's theorem that there is a matching in $`U`$ between $`F`$ and $`O`$ that covers $`F`$. Let $`\emptyset\ne F'\subseteq F`$. If $`|F'|\ge a`$, then fewer than $`a`$ vertices of $`O`$ have no neighbour in $`F'`$, so $`F'`$ has at least $`3q/4-a\ge3q/8\ge|F'|`$ neighbours in $`O`$. If $`|F'|\lt a`$, then one vertex of $`F'`$ already has at least $`2q/5-q/4\ge a`$ neighbours in $`O`$ by property 3.

For $`p\in F`$ let $`o(p)`$ be the vertex that is matched with $`p`$. The $`q+\kappa=t`$ sets

```math
S_1,\dots,S_\kappa,\qquad \{p\}\ \ (p\in P\setminus F),\qquad \{p,o(p)\}\ \ (p\in F)
```

are disjoint and connected. Any two of them have an edge between them. For two sets that meet $`P`$, and for two sets that meet $`R`$, this holds because $`P`$ and $`R`$ are cliques. The remaining pairs are $`\{p\}`$ and $`S_j`$ with $`p\in P\setminus F`$, where it holds by the definition of $`F`$. So $`U`$ has a $`K_t`$ minor, a contradiction. ∎

**Lemma 5.** Let $`t`$ be large, $`w\in\Sigma^m`$, $`Q_l=Q_l^w`$ for all $`l`$, and $`1\le i\le m-1`$. Put $`X=Q_0\cup\dots\cup Q_{i-1}`$ and $`Y=Q_{i+1}\cup\dots\cup Q_m`$. There is a set $`J\subseteq V(U)\setminus Q_i`$ with $`|J|\lt\kappa`$ such that every path in $`U`$ from $`X`$ to $`Y`$ meets $`Q_i\cup J`$.

*Proof.* If not, then by Menger's theorem there are $`\kappa`$ disjoint paths from $`X`$ to $`Y`$ in $`U-Q_i`$. We shorten them so that they have no inner vertices in $`X\cup Y`$. Let $`J_1,\dots,J_\kappa`$ be these paths, and let $`x_j\in X`$ and $`y_j\in Y`$ be the ends of $`J_j`$.

We claim that the graph $`H=\varphi_w(G_w[A_0\cup\dots\cup A_{i-1}])`$, which has the vertex set $`X`$, has $`\kappa`$ disjoint paths from $`\{x_1,\dots,x_\kappa\}`$ to $`Q_{i-1}`$. Otherwise there is a set $`S`$ with $`|S|\lt\kappa`$ that meets all such paths. Some $`x_j`$ is not in $`S`$. Let $`x_j\in Q_l`$. Each of the cliques $`Q_l\setminus S,Q_{l+1}\setminus S,\dots,Q_{i-1}\setminus S`$ has more than $`q-\kappa\ge a`$ vertices, and by property 2 there is an edge of $`H`$ between any two consecutive ones. So there is a path from $`x_j`$ to $`Q_{i-1}`$ in $`H-S`$, a contradiction.

We shorten the $`\kappa`$ paths in $`H`$ so that each of them has only its last vertex in $`Q_{i-1}`$. In the same way there are $`\kappa`$ disjoint paths in $`\varphi_w(G_w[A_{i+1}\cup\dots\cup A_m])`$ from $`\{y_1,\dots,y_\kappa\}`$ to $`Q_{i+1}`$, each with only its last vertex in $`Q_{i+1}`$. For every $`j`$ let $`\hat J_j`$ be the union of the vertex sets of $`J_j`$ and of the two paths that start in $`x_j`$ and $`y_j`$. The sets $`\hat J_1,\dots,\hat J_\kappa`$ are disjoint, connected and disjoint from $`Q_i`$. Each of them contains exactly one vertex of $`Q_{i-1}`$ and exactly one vertex of $`Q_{i+1}`$. Let $`P^*`$ and $`R^*`$ be the sets of the $`q-\kappa`$ vertices of $`Q_{i-1}`$ and of $`Q_{i+1}`$, respectively, that are in none of the sets $`\hat J_j`$.

There is a matching between $`R^*`$ and $`Q_i`$ that covers $`R^*`$. Indeed, let $`\emptyset\ne F'\subseteq R^*`$. If $`|F'|\ge a`$, then $`F'`$ has more than $`q-a\ge q-\kappa\ge|F'|`$ neighbours in $`Q_i`$. If $`|F'|\lt a`$, then it has at least $`2q/5\ge a`$ neighbours in $`Q_i`$. So Hall's theorem applies. Let $`D`$ be the set of the $`\kappa`$ vertices of $`Q_i`$ that are not in this matching. There is also a matching between $`D`$ and $`P^*`$ that covers $`D`$. If $`\emptyset\ne F'\subseteq D`$ and $`|F'|\ge a`$, then $`F'`$ has at least $`q-\kappa-a\ge\kappa\ge|F'|`$ neighbours in $`P^*`$. If $`|F'|\lt a`$, then it has at least $`2q/5-\kappa\ge a`$ neighbours in $`P^*`$.

Now we have $`\kappa`$ sets $`\hat J_j`$, the $`q-\kappa`$ pairs $`\{y,z\}`$ of the first matching with $`y\in R^*`$ and $`z\in Q_i`$, and the $`\kappa`$ pairs $`\{z,x\}`$ of the second matching with $`z\in D`$ and $`x\in P^*`$. These $`q+\kappa=t`$ sets are disjoint and connected. Any two of the pairs are joined by an edge, since every pair meets the clique $`Q_i`$. A set $`\hat J_j`$ and a pair of the first matching both meet the clique $`Q_{i+1}`$. A set $`\hat J_j`$ and a pair of the second matching both meet the clique $`Q_{i-1}`$, and so do two sets $`\hat J_j`$. So $`U`$ has a $`K_t`$ minor, a contradiction. ∎

## 4. Two embeddings with the same ends

**Lemma 6.** Let $`t`$ be large, and let $`w,w'\in\Sigma^m`$ with $`Q_0^w=Q_0^{w'}`$ and $`Q_m^w=Q_m^{w'}`$. Then $`|Q_i^w\cap Q_i^{w'}|\ge q-\kappa-a`$ for $`0\le i\le m`$.

*Proof.* Write $`Q_i=Q_i^w`$ and $`Q'_i=Q_i^{w'}`$. For $`1\le i\le m-1`$ let $`J`$ be the set from Lemma 5 for $`w`$ and $`i`$, and let $`S_i=Q_i\cup J`$. So $`|S_i\setminus Q_i|\lt\kappa`$. Let $`L_i`$ be the union of $`S_i`$ and of all components of $`U-S_i`$ that meet $`X_i=Q_0\cup\dots\cup Q_{i-1}`$, and let $`R_i`$ be the union of $`S_i`$ and of all other components of $`U-S_i`$. Then $`L_i\cup R_i=V(U)`$, $`L_i\cap R_i=S_i`$, and there is no edge between $`L_i\setminus S_i`$ and $`R_i\setminus S_i`$. We have $`X_i\subseteq L_i`$ and $`Q_{i+1}\cup\dots\cup Q_m\subseteq R_i`$. Every clique of $`U`$ is contained in $`L_i`$ or in $`R_i`$.

*Step 1. If $`Q'_j\subseteq L_i`$ and $`Q'_{j+1}\subseteq R_i`$, or $`Q'_j\subseteq R_i`$ and $`Q'_{j+1}\subseteq L_i`$, then one of the sets $`Q'_j`$ and $`Q'_{j+1}`$ has more than $`q-\kappa-a+1`$ vertices in $`Q_i`$.* There is no edge between $`Q'_j\setminus S_i`$ and $`Q'_{j+1}\setminus S_i`$. By property 2 one of these two sets has fewer than $`a`$ elements. So one of the sets $`Q'_j`$ and $`Q'_{j+1}`$ has more than $`q-a`$ vertices in $`S_i`$. At most $`\kappa-1`$ of them are not in $`Q_i`$.

*Step 2. For every $`i\in\{0,\dots,m\}`$ there is a unique index $`j(i)`$ with $`|Q'_{j(i)}\cap Q_i|\ge q-\kappa-a`$, and $`i\mapsto j(i)`$ is a bijection from $`\{0,\dots,m\}`$ to itself with $`j(0)=0`$ and $`j(m)=m`$.* There is at most one such index, because $`q-\kappa-a\gt q/2`$ and the sets $`Q'_j`$ are disjoint. We can take $`j(0)=0`$ and $`j(m)=m`$. Let $`1\le i\le m-1`$. We have $`Q'_0=Q_0\subseteq L_i`$. The set $`Q'_m=Q_m`$ is contained in $`R_i`$. It is not contained in $`L_i`$, since it is disjoint from $`Q_i`$ and has more than $`\kappa`$ elements. Let $`j`$ be the largest index with $`Q'_j\subseteq L_i`$. Then $`j\lt m`$ and $`Q'_{j+1}\subseteq R_i`$, and Step 1 gives the index $`j(i)`$. The map is injective, because the sets $`Q_i`$ are disjoint and each $`Q'_{j(i)}`$ has more than half of its vertices in $`Q_i`$.

*Step 3. If $`1\le i\le m-1`$ and $`j\gt j(i)`$, then $`Q'_j\subseteq R_i`$.* This holds for $`j=m`$. If it holds for $`j+1`$ and $`j\gt j(i)`$, but not for $`j`$, then $`Q'_j\subseteq L_i`$ and $`Q'_{j+1}\subseteq R_i`$. By Step 1 one of the indices $`j`$ and $`j+1`$ is equal to $`j(i)`$, a contradiction.

*Step 4. The map $`i\mapsto j(i)`$ is the identity.* It is enough to show that it is increasing. Let $`0\le i\lt i'\le m`$. If $`i'=m`$, then $`j(i)\le m=j(i')`$. Let $`i'\le m-1`$. The set $`Q'_{j(i)}`$ contains at least $`q-\kappa-a`$ vertices of $`Q_i\subseteq L_{i'}`$. Fewer than $`\kappa`$ of them are in $`S_{i'}`$, since $`Q_i`$ and $`Q_{i'}`$ are disjoint. So $`Q'_{j(i)}`$ meets $`L_{i'}\setminus S_{i'}`$, and it is not contained in $`R_{i'}`$. By Step 3 we have $`j(i)\le j(i')`$. The map is injective, so $`j(i)\lt j(i')`$. ∎

## 5. Proof of the lower bound in Theorem 2

Consider the words $`w'\in\Sigma^m`$ for which the pair $`(Q_0^{w'},Q_m^{w'})`$ is a given pair of cliques of $`U`$. If there are such words, let $`w`$ be one of them and $`Q_i=Q_i^w`$. We count all words $`w'=(M'_1,\dots,M'_m)`$ of this kind.

For $`0\le i\le m`$ let $`f_i`$ be the partial map from $`\{1,\dots,q\}`$ to $`Q_i`$ with $`f_i(x)=\varphi_{w'}(\alpha_{i,x})`$ if this vertex is in $`Q_i`$, and with $`f_i(x)`$ undefined otherwise. It is injective, and by Lemma 6 it is undefined for at most $`\kappa+a`$ elements $`x`$. There are at most $`(q+1)^{q(m+1)}`$ possibilities for $`(f_0,\dots,f_m)`$.

Suppose that these maps are given. If $`M'_i(x,y)=1`$ and $`f_{i-1}(x)`$ and $`f_i(y)`$ are defined, then $`f_{i-1}(x)f_i(y)`$ is an edge of $`U`$ between $`Q_{i-1}`$ and $`Q_i`$. By Lemma 4 there are at most $`(1-\varepsilon)q^2`$ pairs $`(x,y)`$ for which this is the case. There are at most $`2(\kappa+a)q`$ pairs $`(x,y)`$ for which $`f_{i-1}(x)`$ or $`f_i(y)`$ is not defined. All other entries of $`M'_i`$ are $`0`$. So there are at most $`2^{(1-\varepsilon)q^2+2(\kappa+a)q}`$ possibilities for $`M'_i`$.

The graph $`U`$ has at most $`D_tN`$ cliques, so there are at most $`(D_tN)^2`$ pairs $`(Q_0^{w'},Q_m^{w'})`$. With Lemma 3 we get

```math
2^{(q^2-1)m}\le|\Sigma|^m\le(D_tN)^2\,(q+1)^{q(m+1)}\,2^{((1-\varepsilon)q^2+2(\kappa+a)q)m},
```

and since $`m+1\le2m`$,

```math
2\log(D_tN)\;\ge\;\left(\varepsilon q^2-1-2(\kappa+a)q-2q\log(q+1)\right)m\;\ge\;\tfrac12\varepsilon q^2m
```

if $`t`$ is large, because $`\kappa+a+\log(q+1)=o(q)`$.

Now let $`n\ge3q`$ and $`m=\lfloor n/q\rfloor-1\ge2`$. Every graph $`G_w`$ with $`w\in\Sigma^m`$ has at most $`n`$ vertices. If we add isolated vertices, we obtain a $`K_t`$-minor-free graph with exactly $`n`$ vertices and the same pathwidth. So a $`K_t`$-minor-free graph $`U`$ that contains all $`K_t`$-minor-free $`n`$-vertex graphs of pathwidth less than $`2t`$ contains all graphs $`G_w`$. We have $`qm\ge n-2q`$ and $`q\ge t/2`$. Therefore

```math
\log|V(U)|\;\ge\;\tfrac14\varepsilon q(n-2q)-\log D_t\;\ge\;\tfrac1{16}\,\varepsilon\,t\,n
```

for all $`n\ge n_0(t)`$. This is the lower bound with $`c=2^{-20}`$ for all large $`t`$. ∎

## 6. Proof of the upper bound in Theorem 2

A $`K_t`$-minor-free graph is $`K_{t'}`$-minor-free for all $`t'\ge t`$. The upper bound below comes from the number of graphs in the class, so it is enough to prove it for large $`t`$. For small $`t`$ we adjust the constant $`C`$.

Let $`g(n)`$ be the number of $`K_t`$-minor-free graphs with $`n`$ vertices up to isomorphism. The disjoint union of all these graphs is $`K_t`$-minor-free, has $`n\,g(n)`$ vertices and contains each of them. So $`u_t(n)\le n\,g(n)`$. It is known that $`g(n)\le2^{O_t(n)}`$ ([Bonnet, Nešetřil, Ossona de Mendez, Siebertz and Thomassé](https://arxiv.org/abs/2102.06880), see also [Norine, Seymour, Thomas and Wollan](https://doi.org/10.1016/j.jctb.2006.01.006)). We need the dependence on $`t`$.

**Lemma 7.** There is a constant $`C_1`$ such that for every large $`t`$ and every $`n\ge1`$ we have $`\log g(n)\le\lambda n-n^{3/4}`$ with $`\lambda=C_1t(\log t)^{3/2}`$.

*Proof.* A $`K_t`$-minor-free graph with $`n`$ vertices has at most $`d_tn`$ edges. So $`g(n)\le(n^2+1)^{d_tn}`$. For $`n\le t^{40}`$ this gives $`\log g(n)\le 81\,d_tn\log t`$ if $`t`$ is large. We choose $`C_1`$ so that the right-hand side is at most $`(\lambda-1)n`$. This proves the lemma for $`n\le t^{40}`$.

Let $`n\gt t^{40}`$ and suppose that the bound holds for all smaller numbers. Let $`G`$ be a $`K_t`$-minor-free graph with $`n`$ vertices. By the separator theorem of [Alon, Seymour and Thomas](https://doi.org/10.1090/S0894-0347-1990-1065053-0) there are sets $`A\cup B=V(G)`$ with no edge between $`A\setminus B`$ and $`B\setminus A`$ such that $`|A\cap B|\le s:=t^{3/2}\sqrt n`$ and $`|A\setminus B|,|B\setminus A|\le 2n/3`$. Let $`n_1=|A|`$ and $`n_2=|B|`$. The graph $`G`$ is determined up to isomorphism by the isomorphism types of $`G[A]`$ and $`G[B]`$ and by a partial injective map with at most $`s`$ elements between the vertex sets of two fixed graphs of these types. There are at most $`(n^2+1)^s`$ such maps and at most $`n^2`$ pairs $`(n_1,n_2)`$. So for some pair $`(n_1,n_2)`$ of this kind

```math
\log g(n)\le\log g(n_1)+\log g(n_2)+(2s+3)\log(n+1).
```

We have $`n\le n_1+n_2\le n+s`$ and $`n_1,n_2\le\frac23n+s\le\frac34n`$, because $`s\le n/12`$. So $`n_1,n_2\ge\frac14n`$. The function $`z\mapsto z^{3/4}`$ is concave and increasing, so $`n_1^{3/4}+n_2^{3/4}\ge\left((1/4)^{3/4}+(3/4)^{3/4}\right)n^{3/4}\ge1.15\,n^{3/4}`$. By the induction hypothesis

```math
\log g(n)\le\lambda(n+s)-1.15\,n^{3/4}+(2s+3)\log(n+1)\le\lambda n-n^{3/4}.
```

The last inequality holds for large $`t`$, because $`s=t^{3/2}\sqrt n`$, $`\lambda\le t^2`$ and $`n^{1/4}\gt t^{10}`$. ∎

So $`u_t(n)\le n\,2^{\lambda n}\le2^{(\lambda+1)n}`$. This proves the upper bound in Theorem 2. ∎

## Remarks

Bastide and coauthors proved that a graph of treewidth at most $`k`$ that contains all $`n`$-vertex graphs of pathwidth at most $`k`$ has at least $`k^{(n-2k-2)/2}`$ vertices ([Corollary 4.4](https://arxiv.org/pdf/2504.19582#page=19)). For the weaker condition that there is no $`K_{k+2}`$ minor they have the bound $`2^{(n-k-4)/k}`$ (Theorem 4.6). Theorem 1 gives $`k^{n/2}`$, up to a factor that depends only on $`k`$, under the weaker condition too. For the class of graphs of pathwidth at most $`k`$ they show that the logarithm of the smallest order of a faithful universal graph has the order $`n\log k`$ if $`n`$ is large. Theorem 2 shows that for $`K_t`$-minor-free graphs this logarithm is much larger, at least linear in $`t`$.

We do not know the right power of $`\log t`$ in the exponent, and we did not try to find good constants.
