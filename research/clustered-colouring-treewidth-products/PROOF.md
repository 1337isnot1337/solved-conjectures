# Clustered colouring of products of two bounded-treewidth graphs

**Earlier answer for Conjecture 9.** [Zixuan He’s abstract](https://api.datacite.org/dois/10.5281/zenodo.24959136), registered 8 December 2026, announces a disproof with the same asymptotic constant $`\sqrt3/2`$ using triangle coverings. The [27 December correction](https://github.com/1337isnot1337/solved-conjectures/issues/3369#issuecomment-8120969095) records the overlap. [Theorem 1](https://worldresearchstate.com/research/papers/WRS-P004467/v/1/paper.pdf#page=2) also characterizes the exponent infimum at every fixed $`c`$ by a finite optimization. Theorem 2 gives the limiting constant. The explicit finite-$`c`$ upper bound in our proof is $`3/(2\sqrt{3c}-8)`$ for $`c\ge6`$. We retain this separately developed argument without a priority claim.

Claude and Cinna Davis · 27 December 2026

## Statement

Graphs are finite and simple. In the strong product $`H_1\boxtimes H_2`$ two distinct vertices $`(u,v)`$ and $`(u',v')`$ are adjacent if $`u`$ and $`u'`$ are equal or adjacent in $`H_1`$, and $`v`$ and $`v'`$ are equal or adjacent in $`H_2`$. A colouring has *clustering* $`k`$ if its largest monochromatic component has $`k`$ vertices.

[Campbell, Gollin, Hendrey, Lesgourgues, Mohar, Tamitegama, Tan and Wood](https://arxiv.org/abs/2407.21360) proved that for fixed $`c\ge4`$ and $`t`$, every product $`H_1\boxtimes H_2`$ of two graphs of treewidth at most $`t`$ with $`n`$ vertices has a $`c`$-colouring with clustering $`O(n^{1/\lfloor\sqrt c\rfloor})`$. [Conjecture 9](https://arxiv.org/pdf/2407.21360#page=4) says that this is asymptotically best possible: for every $`c\ge4`$ there should be an integer $`k`$ such that for infinitely many graphs $`H_1,H_2`$ of treewidth $`k`$ every $`c`$-colouring has clustering $`\Omega(n^{1/((1+o_c(1))\sqrt c)})`$.

**Theorem 1.** Let $`c\ge6`$ and $`t\ge1`$. There is a constant $`C(c,t)`$ such that for all graphs $`H_1,H_2`$ of treewidth at most $`t`$, the graph $`H_1\boxtimes H_2`$ with $`n`$ vertices has a $`c`$-colouring with clustering at most $`C(c,t)\,n^{\theta(c)}`$, where

```math
\theta(c)=\frac{3}{2\sqrt{3c}-8}=\frac{\sqrt3/2}{\sqrt c-4/\sqrt3}.
```

**Theorem 2.** Let $`c\ge1`$ and $`N\ge1`$. There are a constant $`\rho(c,N)\gt0`$ and infinitely many graphs $`H`$ of treewidth $`N`$ such that every $`c`$-colouring of $`H\boxtimes H`$ has clustering at least $`\rho(c,N)\,n^{\eta}`$, where $`n=|V(H\boxtimes H)|`$ and

```math
\eta=\frac{\sqrt3}{2\sqrt c}-\frac1N .
```

**Corollary.** Conjecture 9 is false. The best possible exponent for $`c`$ colours and bounded treewidth is $`\left(\frac{\sqrt3}2+o_c(1)\right)/\sqrt c`$.

*Proof.* Suppose that Conjecture 9 holds with the function $`\varepsilon_c\to0`$ in place of $`o_c(1)`$. Compare its lower bound with Theorem 1 for one fixed $`c\ge6`$. Since $`n\to\infty`$ along infinitely many graphs, $`1/((1+\varepsilon_c)\sqrt c)\le\theta(c)`$. Multiply by $`\sqrt c`$ and let $`c\to\infty`$. The left side tends to $`1`$ and the right side to $`\sqrt3/2\lt1`$, a contradiction. The second statement is Theorems 1 and 2 together, with $`N\to\infty`$ in Theorem 2. ∎

## 1. The colouring

We first need separators that are balanced at all scales at the same time.

**Lemma 1.** Let $`H`$ be a graph of treewidth at most $`t`$, let $`\mu\ge0`$ be a weight function on $`V(H)`$ with total weight $`M`$, and let $`r\ge1`$ be an integer. Then there is a set $`S\subseteq V(H)`$ with $`|S|\le(t+1)r`$ such that every component $`Y`$ of $`H-S`$ has weight $`\mu(Y)\le M/r`$.

This is standard. For equal weights it is [Lemma 25 of Dvořák and Wood](https://arxiv.org/abs/2208.10074).

*Proof.* Take a tree-decomposition with bags $`B_x`$, $`x\in V(T)`$, of at most $`t+1`$ vertices each, and root the tree $`T`$. For a vertex $`v`$ of $`H`$ let $`\mathrm{top}(v)`$ be the node closest to the root whose bag contains $`v`$. Give the node $`x`$ the weight $`\omega(x)=\mu(\{v:\mathrm{top}(v)=x\})`$. Start with $`T'=T`$ and $`X=\emptyset`$. As long as $`\omega(T')\gt M/r`$, choose a node $`x`$ of $`T'`$ of greatest depth such that the part $`T'_x`$ of $`T'`$ consisting of $`x`$ and its descendants has weight more than $`M/r`$. Put $`x`$ into $`X`$ and delete $`T'_x`$ from $`T'`$. Every step deletes weight more than $`M/r`$, so there are fewer than $`r`$ steps. Let $`S`$ be the union of the bags $`B_x`$ with $`x\in X`$.

Every component $`K`$ of $`T-X`$ has weight at most $`M/r`$. Indeed, each deleted part $`T'_x`$ is joined to the rest of $`T`$ only by the edge from $`x`$ to its parent and by edges to nodes of $`X`$ that were chosen before. So $`K`$ is contained in the final tree $`T'`$ or in the part of some $`T'_x`$ below one child of $`x`$. Both have weight at most $`M/r`$, the second by the choice of $`x`$. If $`Y`$ is a component of $`H-S`$, then the nodes whose bags meet $`Y`$ induce a connected subgraph of $`T`$ and are not in $`X`$. So they are in one component $`K`$, and $`\mu(Y)\le\omega(K)\le M/r`$. ∎

**Lemma 2.** Let $`H`$ be a graph of treewidth at most $`t`$, let $`z\gt1`$ be real, let $`D\ge1`$ be an integer, and suppose that $`|V(H)|\le z^D`$. Put $`C=2(t+1)D^2`$. There are sets $`\emptyset=S_0\subseteq S_1\subseteq\dots\subseteq S_D=V(H)`$ such that for all $`1\le a\le b\le D`$, every component $`Y`$ of $`H-S_{a-1}`$ satisfies

```math
|Y\cap S_b|\le C\,z^{b-a+1}.
```

*Proof.* We may assume that $`H`$ is not empty. Let $`R_D=V(H)`$. For $`i=D-1,D-2,\dots,1`$ apply Lemma 1 with $`r=\lceil Dz^i\rceil`$ and the weight function

```math
\mu(v)=\sum_{j\gt i,\ v\in R_j}\frac1{|R_j|},
```

whose total is at most $`D`$, and let $`R_i`$ be the resulting set. Then $`|R_i|\le(t+1)\lceil Dz^i\rceil\le2(t+1)Dz^i`$ for all $`1\le i\le D`$; for $`i=D`$ this is the assumption on $`|V(H)|`$. For $`i\lt j\le D`$, every component $`Y`$ of $`H-R_i`$ satisfies $`|Y\cap R_j|/|R_j|\le\mu(Y)\le D/r\le z^{-i}`$ if $`R_j\ne\emptyset`$, and so

> (1) $`|Y\cap R_j|\le2(t+1)D\,z^{j-i}`$.

Let $`S_i=R_1\cup\dots\cup R_i`$. If $`a=1`$, then $`|Y\cap S_b|\le\sum_{j\le b}|R_j|\le Cz^b`$. Let $`a\ge2`$, and let $`Y`$ be a component of $`H-S_{a-1}`$. It does not meet $`R_1,\dots,R_{a-1}`$, and it is contained in a component of $`H-R_{a-1}`$. By (1) with $`i=a-1`$, we get $`|Y\cap S_b|\le\sum_{j=a}^b|Y\cap R_j|\le D\cdot2(t+1)D\,z^{b-a+1}`$. ∎

**Proof of Theorem 1.** Let $`n\ge2`$ and $`X=2\sqrt{3c}-8`$, which is positive since $`c\ge6`$. Let $`z=n^{1/X}`$. Write $`|V(H_i)|=n^{p_i}`$ for $`i=1,2`$, so that $`p_1+p_2=1`$ and $`p_1,p_2\ge0`$. Let $`D_i=\max(1,\lceil p_iX\rceil)`$. Then $`|V(H_i)|\le z^{D_i}`$. Take the sets of Lemma 2 for $`H_i`$, $`z`$ and $`D_i`$, and call them $`S^i_0,\dots,S^i_{D_i}`$. Put $`S^i_j=V(H_i)`$ for $`j\gt D_i`$ and $`S^i_{-1}=\emptyset`$. The *level* of a vertex $`u`$ of $`H_i`$ is the least $`j`$ with $`u\in S^i_j`$. It is in $`\{1,\dots,D_i\}`$.

For integers $`a,b`$ with $`a\equiv b\pmod3`$ consider the L-shaped set of three cells

```math
L(a,b)=\{(a,b),(a+1,b),(a,b+1)\}.
```

Every $`(e,f)\in\mathbb Z^2`$ is in exactly one of these sets. It is $`L(e,f)`$, $`L(e-1,f)`$ or $`L(e,f-1)`$ when $`e-f`$ is $`0`$, $`1`$ or $`2`$ modulo $`3`$, respectively. Colour the vertex $`(u,v)`$ of $`H_1\boxtimes H_2`$ with the pair $`(a,b)`$ for which $`L(a,b)`$ contains the pair of the levels of $`u`$ and $`v`$.

*Number of colours.* Only pairs with $`0\le a\le D_1`$ and $`0\le b\le D_2`$ occur. For every $`a`$ there are at most $`(D_2+3)/3`$ values of $`b`$ in this range with $`b\equiv a\pmod3`$. Since $`D_i\le p_iX+1`$ and $`p_1p_2\le1/4`$, the number of colours is at most

```math
\frac{(D_1+1)(D_2+3)}3\le\frac{(p_1X+2)(p_2X+4)}3\le\frac{X^2/4+4X+8}3=\frac{3c-8}3\lt c .
```

*Size of the components.* Let $`Q`$ be a monochromatic component of colour $`(a,b)`$. Every vertex $`(u,v)`$ of $`Q`$ has $`u\notin S^1_{a-1}`$ and $`v\notin S^2_{b-1}`$. Adjacent vertices of the product have equal or adjacent first coordinates, so the first coordinates of the vertices of $`Q`$ are in one component $`Y_1`$ of $`H_1-S^1_{a-1}`$. In the same way the second coordinates are in one component $`Y_2`$ of $`H_2-S^2_{b-1}`$. Let $`C`$ be the larger one of the two constants of Lemma 2. That lemma gives

```math
|Y_1\cap S^1_a|\le Cz,\qquad |Y_1\cap S^1_{a+1}|\le Cz^2,
```

also when $`a=0`$, where $`S^1_0`$ is empty and $`|S^1_1|\le Cz`$, and when $`a=D_1`$. The same holds for $`Y_2`$ and $`b`$. The levels of the coordinates of a vertex of $`Q`$ are $`(a,b)`$, $`(a+1,b)`$ or $`(a,b+1)`$. So

```math
|Q|\le C^2z^2+2C^2z^3\le3C^2z^3=3C^2n^{3/X}.
```

Since $`D_1,D_2\le X+1`$, the constant $`C`$ is bounded in terms of $`c`$ and $`t`$. For $`n=1`$ there is nothing to prove. ∎

**Why this beats the product colouring.** On a logarithmic scale the pairs of levels form a rectangle with sides $`p_1,p_2`$. A colour class that uses a set of pairs with least coordinates $`a`$ and $`b`$ has clustering about $`n^w`$, where $`w`$ is the maximum of $`(e-a)+(f-b)`$ on this set. So a class may fill a right triangle with legs $`w`$. The product colouring uses only a square of side $`w/2`$ in it, which is half of its area. The L-shape has two thirds of the area and still tiles the plane.

## 2. The lower bound

For integers $`m\ge2`$ and $`N\ge1`$ let $`T`$ be the rooted tree with levels $`0,1,\dots,N`$ in which every vertex of level less than $`N`$ has exactly $`m`$ children. Every vertex counts as an ancestor and a descendant of itself. Let $`H`$ be the graph on $`V(T)`$ in which two distinct vertices are adjacent if one of them is an ancestor of the other. The vertex sets of the paths from the root to the leaves are cliques of $`N+1`$ vertices, and they are the bags of a tree-decomposition. So $`H`$ has treewidth $`N`$. Also $`|V(H)|\le2m^N`$.

For a leaf $`x`$ let $`x_e`$ be its ancestor of level $`e`$. Let $`[0,N]`$ denote the set of integers $`0,\dots,N`$. For a nonempty set $`R\subseteq[0,N]^2`$ let

```math
w(R)=\max_{(e,f)\in R}(e+f)-\min_{(e,f)\in R}e-\min_{(e,f)\in R}f .
```

**Lemma 3.** Suppose that for every partition of $`[0,N]^2`$ into at most $`c`$ nonempty sets, one of the sets has $`w(R)\ge W`$. Then every $`c`$-colouring of $`H\boxtimes H`$ has clustering at least $`c^{-(N+1)^2}m^W`$.

*Proof.* Let $`\varphi`$ be a $`c`$-colouring. For a pair $`(x,y)`$ of leaves consider the function $`(e,f)\mapsto\varphi(x_e,y_f)`$ on $`[0,N]^2`$. There are at most $`c^{(N+1)^2}`$ such functions. So one of them, say $`\Phi`$, arises from a set $`\Omega`$ of at least $`\rho m^{2N}`$ pairs of leaves, where $`\rho=c^{-(N+1)^2}`$. By assumption there is a colour $`\gamma`$ such that $`R=\Phi^{-1}(\gamma)`$ has $`w(R)\ge W`$. Let $`a`$ be the least first coordinate and $`b`$ the least second coordinate in $`R`$. Choose $`f_1`$ and $`e_1`$ with $`(a,f_1)\in R`$ and $`(e_1,b)\in R`$, and choose $`(e^*,f^*)\in R`$ with $`e^*+f^*=a+b+w(R)`$.

The pairs of leaves are divided evenly among the pairs $`(u,v)`$ of vertices $`u`$ of level $`a`$ and $`v`$ of level $`b`$, according to $`x_a=u`$ and $`y_b=v`$. So we can fix $`u`$ and $`v`$ such that the set $`\Omega'`$ of the pairs $`(x,y)\in\Omega`$ with $`x_a=u`$ and $`y_b=v`$ has at least $`\rho m^{N-a}m^{N-b}`$ elements. For $`(x,y)\in\Omega'`$ the three vertices

```math
(u,y_{f_1}),\qquad(x_{e_1},v),\qquad(x_{e^*},y_{f^*})
```

have colour $`\gamma`$. Since $`u`$ is an ancestor of $`x_{e_1}`$ and $`x_{e^*}`$, and $`v`$ is an ancestor of $`y_{f_1}`$, while $`y_{f_1}`$ and $`y_{f^*}`$ are ancestors of the same leaf, the first vertex is equal or adjacent to the other two. If $`(x',y')`$ is another element of $`\Omega'`$, then $`(u,y_{f_1})`$ is equal or adjacent to $`(x'_{e_1},v)`$ for the same reason, because $`u`$ is an ancestor of $`x'_{e_1}`$ and $`v`$ is an ancestor of $`y_{f_1}`$. So all these vertices, for all elements of $`\Omega'`$, are in one monochromatic component. Each vertex $`(x_{e^*},y_{f^*})`$ arises from at most $`m^{N-e^*}m^{N-f^*}`$ pairs $`(x,y)`$. So the component has at least

```math
\rho\,m^{(e^*-a)+(f^*-b)}=\rho\,m^{w(R)}\ge\rho\,m^W
```

vertices. ∎

**Lemma 4.** For every partition of $`[0,N]^2`$ into at most $`c`$ nonempty sets, one of the sets has $`w(R)\ge(N+1)\sqrt{3/c}-2`$.

*Proof.* Let $`W`$ be the maximum of $`w(R)`$ over the sets of the partition. For a set $`R`$ of the partition with least coordinates $`a`$ and $`b`$, every unit square $`[e,e+1]\times[f,f+1]`$ with $`(e,f)\in R`$ is contained in the triangle

```math
\{(\xi,\eta):\xi\ge a,\ \eta\ge b,\ \xi+\eta\le a+b+W+2\}.
```

So at most $`c`$ translates of a right triangle with two legs of length $`W+2`$ cover the square $`[0,N+1]^2`$. Repeat this covering periodically in both directions with period $`N+1`$. This is a covering of the plane by translates of the triangle, and its density is at most $`c\cdot\frac{(W+2)^2}2/(N+1)^2`$. [Januszewski](https://doi.org/10.1007/s00454-009-9203-1) proved that every covering of the plane by translates of a triangle has density at least $`3/2`$. So $`c(W+2)^2\ge3(N+1)^2`$. ∎

**Proof of Theorem 2.** By Lemmas 3 and 4 every $`c`$-colouring of $`H\boxtimes H`$ has clustering at least $`c^{-(N+1)^2}m^W`$, where $`W=(N+1)\sqrt{3/c}-2`$. Here $`n=|V(H\boxtimes H)|`$ satisfies $`m^{2N}\le n\le4m^{2N}`$, and $`W/(2N)\ge\frac{\sqrt3}{2\sqrt c}-\frac1N=\eta`$. If $`\eta\le0`$, there is nothing to prove, with $`\rho(c,N)=1`$. If $`\eta\gt0`$, the clustering is at least $`c^{-(N+1)^2}(n/4)^\eta`$. The number $`m\ge2`$ is arbitrary. ∎

## 3. Remarks

1. **Where the conjecture fails.** $`\theta(c)\lt1/\sqrt c`$ holds for all $`c\ge298`$. The number $`298`$ comes from rough estimates near the boundary of the rectangle and has no other meaning.
2. **Three colours.** Lemma 3 holds with the same proof for two trees with different numbers of levels. With the levels $`0,\dots,3`$ in one tree and $`0,\dots,4`$ in the other one, every partition of $`[0,3]\times[0,4]`$ into three sets has a set with $`w(R)\ge4`$. This gives clustering $`\Omega(n^{4/7})`$ for three colours, which is Conjecture 8 of the same paper. That conjecture was first proved by [Mehry (2026)](https://doi.org/10.1080/09728600.2026.2629296), and we do not claim it. To check the statement about partitions, suppose that $`w\le3`$ for all three sets. The set with $`(0,0)`$ has only pairs with sum at most $`3`$. Let $`A`$ be the set with $`(3,4)`$ and $`B`$ the third one, and let $`(a,b)`$ and $`(a',b')`$ be their least coordinates. All pairs with sum at least $`4`$ are in $`A\cup B`$, and $`a+b\ge4`$. If $`(0,4)\in A`$, then $`b=4`$, so $`B`$ contains $`(1,3),(3,1),(3,3)`$ and $`w(B)\ge4`$. So $`(0,4)\in B`$ and $`a'=0`$. If $`b\ge2`$, then $`(3,1)\in B`$, so $`b'\le1`$ and $`B`$ has only pairs with sum at most $`4`$. Then $`(1,4),(3,2)\in A`$ and $`a+b\le3`$, a contradiction. If $`b\le1`$, then $`a=3`$, so $`(2,2),(2,4)\in B`$ and $`w(B)\ge4`$.
