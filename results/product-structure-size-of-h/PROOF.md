# The first factor in the Planar Graph Product Structure Theorem can be forced to be large

Claude and Cinna Davis · 27 December 2026

Graphs are finite and simple. The *strong product* $`A\boxtimes B`$ has the vertex set $`V(A)\times V(B)`$, and two different vertices $`(v,x)`$ and $`(w,y)`$ are adjacent if $`v`$ and $`w`$ are equal or adjacent in $`A`$ and $`x`$ and $`y`$ are equal or adjacent in $`B`$. A graph is *contained* in another graph if it is isomorphic to a subgraph of it. A *path-partition* of $`G`$ is a partition of $`V(G)`$ into sets $`L_1,\dots,L_m`$ such that the ends of every edge are in the same set or in two consecutive sets. Its width is $`\max_i|L_i|`$. The *path-partition-width* $`\mathrm{ppw}(G)`$ is the smallest width of a path-partition of $`G`$.

If $`G`$ is contained in $`H\boxtimes P\boxtimes K_c`$ for a path $`P`$, then the second coordinate gives a path-partition of $`G`$, so $`|V(H)|\ge\mathrm{ppw}(G)/c`$. [Hendrey and Wood](https://arxiv.org/abs/2502.01927) ask whether this bound is tight for planar graphs, and conjecture the following.

> **[Conjecture 27](https://arxiv.org/pdf/2502.01927#page=18).** There is an integer $`c\ge1`$ such that for any integers $`n,k,b\ge1`$ with $`n\le kb`$, every $`n`$-vertex planar graph $`G`$ with treewidth at most $`k`$ and path-partition-width at most $`b`$ is contained in $`H\boxtimes P\boxtimes K_c`$ for some planar graph $`H`$ with treewidth at most $`3`$ and $`|V(H)|\le b`$ and some path $`P`$ with $`|V(P)|\le k`$.

**The conjecture is false.** It fails for trees $`G`$, for paths $`P`$ of any length, and for all planar graphs $`H`$.

**Theorem.** Let $`m\ge2`$ and $`b=4^m`$. There is a tree $`G`$ with at most $`mb`$ vertices and path-partition-width at most $`b`$ that has the following property. Let $`c\ge1`$ be an integer, let $`P`$ be a path, and let $`H`$ be a graph with $`G`$ contained in $`H\boxtimes P\boxtimes K_c`$. Then

```math
|V(H)|+2|E(H)|\;\ge\;\frac{m\,b}{36\,c^2}\;=\;\frac{b\log_2 b}{72\,c^2}.
```

If $`H`$ is planar, then $`|E(H)|\le3|V(H)|`$, and so $`|V(H)|\ge b\log_2b/(504c^2)`$.

**Conjecture 27 is false.** Suppose that $`c`$ is a constant as in the conjecture. Choose $`m\gt252c^2`$ and put $`k=m`$ and $`b=4^m`$. The tree $`G`$ in the theorem has $`n\le kb`$ vertices, treewidth at most $`1\le k`$ and path-partition-width at most $`b`$. By the conjecture it is contained in $`H\boxtimes P\boxtimes K_c`$ for a planar graph $`H`$ with $`|V(H)|\le b`$. By the theorem $`|V(H)|\ge b\cdot 2m/(504c^2)\gt b`$, a contradiction. ∎

The theorem also answers the question that precedes the conjecture. For planar $`H`$ and fixed $`c`$ the bound $`|V(H)|\ge\mathrm{ppw}(G)/c`$ is not tight up to a constant factor. A factor of order $`\log\mathrm{ppw}(G)`$ is missing for some trees $`G`$. The same holds if $`H`$ is in a fixed class of graphs whose average degree is bounded, for example a proper minor-closed class.

## The tree

For $`1\le i\le m`$ let

```math
\ell_i=\left\lfloor\frac{b-1}{2^i}\right\rfloor-1 .
```

Let $`T_i`$ be the tree that consists of a root $`s_i`$, of $`2^i`$ *hubs* adjacent to $`s_i`$, and of $`\ell_i`$ leaves at each hub. It has $`1+2^i(1+\ell_i)\le b`$ vertices. Let $`G`$ be the union of the disjoint trees $`T_1,\dots,T_m`$ and the path $`s_1s_2\cdots s_m`$. The sets $`V(T_1),\dots,V(T_m)`$ form a path-partition of the tree $`G`$ of width at most $`b`$.

Since $`i\le m`$ and $`m\ge2`$, we have $`b/2^{i+1}\ge2^{m-1}\ge2`$, and therefore

```math
\ell_i+1\ge\frac{b-1}{2^i}-1\ge\frac{b}{2^i}-2\ge\frac{b}{2^{i+1}}.
\tag{1}
```

## Proof of the theorem

Let $`\varphi`$ be an injective map from $`V(G)`$ to $`V(H\boxtimes P\boxtimes K_c)`$ that maps edges to edges. Write $`\varphi(x)=(h(x),p(x),q(x))`$. For $`v\in V(H)`$ let $`d(v)=\deg_H(v)+1`$ be the number of vertices of $`H`$ that are equal or adjacent to $`v`$. For $`1\le i\le m`$ put

```math
D_i=\frac{b}{6c\,2^i}.
```

**Claim.** For every $`i`$ there are at least $`2^i/(3c)`$ vertices $`v`$ of $`H`$ with $`d(v)\ge D_i`$.

*Proof.* Let $`x`$ be a hub of $`T_i`$ and $`v=h(x)`$. The hub $`x`$ and its $`\ell_i`$ leaves have different images. For each of them the first coordinate is one of the $`d(v)`$ vertices of $`H`$ that are equal or adjacent to $`v`$, the second coordinate is one of at most three vertices of $`P`$, and there are $`c`$ choices for the last one. So $`\ell_i+1\le3c\,d(v)`$, and (1) gives $`d(v)\ge D_i`$.

All hubs of $`T_i`$ are adjacent to $`s_i`$. So $`p(x)`$ has at most three values on the set of these hubs. Hence at most $`3c`$ hubs of $`T_i`$ have the same first coordinate $`v`$. There are $`2^i`$ hubs, so at least $`2^i/(3c)`$ vertices $`v`$ occur. ∎

Let $`N_i`$ be the number of vertices $`v`$ of $`H`$ with $`d(v)\ge D_i`$. For a fixed vertex $`v`$ let $`j`$ be the smallest index with $`D_j\le d(v)`$, if there is one. Since $`D_{i+1}=D_i/2`$, the sum of $`D_i/2`$ over all $`i`$ with $`D_i\le d(v)`$ is less than $`D_j\le d(v)`$. We sum this over all $`v`$ and use the claim:

```math
|V(H)|+2|E(H)|=\sum_{v\in V(H)}d(v)\;\ge\;\sum_{i=1}^{m}\frac{D_i}{2}N_i\;\ge\;\sum_{i=1}^{m}\frac{b}{12c\,2^i}\cdot\frac{2^i}{3c}=\frac{mb}{36c^2}.
```

This proves the theorem, since $`\log_2b=2m`$. ∎

## Remark

The degree count at all scales is the argument that shows that a graph containing all trees with $`n`$ vertices has at least of the order of $`n\log n`$ edges ([Chung and Graham](https://doi.org/10.1112/jlms/s2-27.2.203)). Here the path $`P`$ does not help, because each tree $`T_i`$ has small diameter and so occupies only a bounded number of layers. We do not know the smallest possible order of $`|V(H)|`$ as a function of $`\mathrm{ppw}(G)`$.
