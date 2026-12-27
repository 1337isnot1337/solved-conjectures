# Girth and homomorphisms into graphs without an infinite clique

Write $`G\to H`$ if there is a homomorphism from $`G`$ to $`H`$. All graphs are simple and may have any cardinality. The girth of a forest is infinite. $`K_\omega`$ is the countably infinite complete graph.

**[Problem 10.1](https://danieltsoukup.github.io/academic/norwich_handout.pdf#page=4)** (L. Soukup, in D. T. Soukup, *Open problems around uncountable graphs*, 2015). Is it true that for every non-bipartite $`H`$ without $`K_\omega`$ and every $`l\in\omega`$ there is a graph $`G`$ of girth bigger than $`l`$ with $`G\not\to H`$?

**Answer.** It is true for $`l\le 5`$ and false for every $`l\ge 6`$.

**Theorem 1.** There is one countable graph $`H_0`$ without $`K_\omega`$ such that every graph of girth at least $`7`$, of any cardinality, has a homomorphism to $`H_0`$.

**Theorem 2.** For every graph $`H`$ without $`K_\omega`$ there is a graph $`G`$ of girth at least $`6`$ with $`G\not\to H`$.

The seven-cycle maps to $`H_0`$, so $`H_0`$ is not bipartite. Theorem 1 therefore refutes the statement for every $`l\ge6`$ with a single $`H`$.

**Theorem 3.** Every graph of girth at least $`13`$ has a homomorphism to Henson's countable universal triangle-free graph $`R`$. For every triangle-free graph $`H`$ there is a graph of girth $`12`$ with no homomorphism to $`H`$.

## 1. Convex sets

Let $`G`$ have girth greater than $`2n`$. Two distinct paths of length at most $`n`$ with the same ends contain a cycle of length at most $`2n`$. So any two vertices are joined by at most one path of length at most $`n`$. Call $`A\subseteq V(G)`$ *$`n`$-convex in $`G`$* if every path of length at most $`n`$ in $`G`$ with both ends in $`A`$ has all its vertices in $`A`$. Adding the unique short paths $`\omega`$ times puts any set $`A`$ inside an $`n`$-convex set of size at most $`|A|+\aleph_0`$. The union of a chain of $`n`$-convex sets is $`n`$-convex.

Hence, if $`|V(G)|=\kappa`$ is uncountable, there is a **filtration** $`(A_\alpha)_{\alpha\lt \kappa}`$. It is increasing, $`A_0=\varnothing`$, $`A_\delta=\bigcup_{\alpha\lt \delta}A_\alpha`$ for limit $`\delta`$, the union is $`V(G)`$, each $`A_\alpha`$ is $`n`$-convex in $`G`$, and $`|A_\alpha|\le|\alpha|+\aleph_0\lt \kappa`$. To see this, enumerate $`V(G)`$ as $`(v_\alpha)_{\alpha\lt \kappa}`$ and let $`A_{\alpha+1}`$ be a small $`n`$-convex set containing $`A_\alpha\cup\{v_\alpha\}`$. The sets $`A_{\alpha+1}\setminus A_\alpha`$ partition $`V(G)`$, and each has size less than $`\kappa`$.

## 2. Proof of Theorem 1

Let $`G`$ have girth at least $`7`$. We use $`n=3`$.

**Cells.** $`V(G)`$ is a cell. For every uncountable cell $`L`$ fix a filtration $`(A^L_\alpha)`$ of the induced graph $`G[L]`$ into $`3`$-convex sets. The nonempty sets $`L_\alpha=A^L_{\alpha+1}\setminus A^L_\alpha`$ are the *children* of $`L`$, and they are cells. Countable cells have no children and are called *terminal*. Cardinals of nested cells strictly decrease, so each vertex $`x`$ lies in a finite sequence of cells

```math
V(G)=C_0(x)\supset C_1(x)\supset\dots\supset C_{D(x)}(x)
```

where $`C_{i+1}(x)`$ is a child of $`C_i(x)`$ and $`C_{D(x)}(x)`$ is terminal.

Let $`xy`$ be an edge. If $`x,y`$ lie in the same terminal cell, call $`xy`$ *terminal*. Otherwise there is a least $`i\ge1`$ with $`C_i(x)\ne C_i(y)`$. Both cells exist, because $`L=C_{i-1}(x)=C_{i-1}(y)`$ is uncountable. Call $`i`$ the *level* of $`xy`$. We have $`C_i(x)=L_\alpha`$ and $`C_i(y)=L_\beta`$ with $`\alpha\ne\beta`$. Write $`x\to y`$ if $`\beta\lt \alpha`$. Then $`y\in A^L_\alpha`$ and $`x\notin A^L_\alpha`$. Clearly $`i\le D(x)`$ and $`i\le D(y)`$.

**(2.1)** For each $`x`$ and $`i`$ there is at most one $`y`$ such that $`x\to y`$ has level $`i`$.

Proof. If $`y\ne y'`$ were two, then with $`L=C_{i-1}(x)`$ and $`C_i(x)=L_\alpha`$ the path $`y\,x\,y'`$ of $`G[L]`$ would have its ends in $`A^L_\alpha`$ and its middle outside, contrary to convexity.

**(2.2)** There are no $`x,y,w,z`$ and $`i\lt i'`$ such that $`x\to y`$ has level $`i'`$, $`x\to w`$ has level $`i`$ and $`y\to z`$ has level $`i`$.

Proof. Suppose there are. Let $`L=C_{i-1}(x)`$ and $`C_i(x)=L_\alpha`$. Then $`w\in A^L_\alpha`$. The edge $`xy`$ has level $`i'\gt i`$, so $`C_i(y)=C_i(x)=L_\alpha`$. Therefore $`y\in L_\alpha`$, and $`z\in L`$ lies in $`A^L_\alpha`$ because $`y\to z`$ has level $`i`$. If $`z=w`$ then $`x,y,z`$ is a triangle. Otherwise $`z\,y\,x\,w`$ is a path of length $`3`$ in $`G[L]`$ with its ends in $`A^L_\alpha`$ and with $`x,y\notin A^L_\alpha`$, contrary to convexity.

**A proper colouring.** Enumerate each terminal cell in order type at most $`\omega`$. Order $`V(G)`$ by putting $`y`$ before $`x`$ if they lie in the same terminal cell and $`y`$ is enumerated first, or if at the least $`i`$ with $`C_i(x)\ne C_i(y)`$ we have $`C_i(y)=L_\beta`$, $`C_i(x)=L_\alpha`$, $`\beta\lt \alpha`$. This is a well-order. Indeed, in a strictly decreasing infinite sequence the first index $`\alpha`$ is eventually constant, so a tail of the sequence lies in one cell $`C_1`$. Repeating this gives a tail in a cell $`C_2`$, and so on. The cardinals decrease, so some tail lies in a terminal cell, which is impossible. By (2.1) each $`x`$ has at most $`D(x)`$ earlier neighbours outside its terminal cell, and it has finitely many inside. So every vertex has finitely many earlier neighbours, and a greedy choice gives a proper colouring $`\rho:V(G)\to\omega`$.

**Labels.** Let $`R`$ be Henson's countable triangle-free graph, which contains every countable triangle-free graph as an induced subgraph [1]. For each terminal cell $`C`$ fix an injective homomorphism $`G[C]\to R`$, and let $`e:V(G)\to V(R)`$ be the union of these maps. Let $`S(x)`$ be the finite set of levels $`i`$ such that some $`x\to y`$ has level $`i`$. For $`i\in S(x)`$ this $`y`$ is unique, and we write $`\rho_i(x)=\rho(y)`$. Put

```math
f(x)=\bigl(D(x),\ \rho(x),\ e(x),\ (\rho_i(x))_{i\in S(x)}\bigr).
```

All values lie in one fixed countable set $`\Lambda`$ that does not depend on $`G`$. For $`a\in\Lambda`$ we write $`D(a),\rho(a),e(a),S(a),\rho_i(a)`$ for the corresponding entries.

**The target.** $`H_0`$ has vertex set $`\Lambda`$. Two elements $`a,b`$ are adjacent if some graph $`G`$ of girth at least $`7`$, with some choice of the data above, has an edge $`xy`$ with $`f(x)=a`$ and $`f(y)=b`$. Since $`\rho`$ is proper, adjacent labels satisfy $`\rho(a)\ne\rho(b)`$, so $`H_0`$ has no loops. By definition $`f:G\to H_0`$ is a homomorphism for every $`G`$ of girth at least $`7`$.

**No infinite clique.** Suppose that $`a_0,a_1,\dots`$ are distinct and pairwise adjacent. The numbers $`\rho(a_j)`$ are pairwise distinct. For each pair $`i\lt j`$ choose an edge that realises it, in some graph with some data. By Ramsey's theorem we may assume that one of the following holds for all $`i\lt j`$.

**Case (a).** The edge is terminal. Then $`e(a_i)e(a_j)`$ is an edge of $`R`$ for all $`i\lt j`$, and $`R`$ contains a triangle, a contradiction.

**Case (b).** The edge has the form $`x\to y`$ with $`f(x)=a_i`$ and $`f(y)=a_j`$. For $`i=0`$ this gives $`\rho(a_j)\in\{\rho_k(a_0):k\in S(a_0)\}`$ for all $`j\ge1`$. This is a finite set, a contradiction.

**Case (c).** The edge has the form $`x\to y`$ with $`f(x)=a_j`$ and $`f(y)=a_i`$. Let $`d(j,i)`$ be its level. Then $`d(j,i)\in S(a_j)`$, $`\rho_{d(j,i)}(a_j)=\rho(a_i)`$, and $`1\le d(j,i)\le D(a_i)`$. For fixed $`i`$ there are only finitely many possible values. Choosing infinite subsequences successively, we may assume that $`d(j,i)=\delta_i`$ for all $`i\lt j`$. If $`i\lt i'\lt j`$ then $`\rho_{\delta_i}(a_j)=\rho(a_i)\ne\rho(a_{i'})=\rho_{\delta_{i'}}(a_j)`$, so $`\delta_i\ne\delta_{i'}`$. Thus $`(\delta_i)`$ is an injective sequence of positive integers. It is not decreasing, so there are $`i\lt i'`$ with $`\delta_i\lt \delta_{i'}`$. Take $`j\gt i'`$ and the chosen edge $`x\to y`$ for the pair $`i'\lt j`$. Here $`f(x)=a_j`$, $`f(y)=a_{i'}`$ and the level is $`\delta_{i'}`$. Since $`\delta_i=d(j,i)\in S(a_j)=S(x)`$, there is $`x\to w`$ of level $`\delta_i`$. Since $`\delta_i=d(i',i)\in S(a_{i'})=S(y)`$, there is $`y\to z`$ of level $`\delta_i`$. This contradicts (2.2). $`\square`$

## 3. Proof of Theorem 2

For a graph $`H`$ without $`K_\omega`$ define an ordinal

```math
\mathrm{rk}(H)=\sup\{\mathrm{rk}(H[N(c)])+1:c\in V(H)\},\qquad \mathrm{rk}(\varnothing)=0 .
```

This is a definition by recursion along the finite cliques of $`H`$ under end extension. The recursion is well-founded, because an infinite branch would be an infinite clique. If $`H'`$ is an induced subgraph of $`H`$, then $`\mathrm{rk}(H')\le\mathrm{rk}(H)`$.

Fix an infinite cardinal $`\mu`$. By recursion on $`\xi`$ we construct graphs $`G_\xi`$ of girth at least $`6`$ such that

**(3.1)** if $`H`$ has no $`K_\omega`$, $`|V(H)|\le\mu`$ and $`G_\xi\to H`$, then $`\mathrm{rk}(H)\ge\xi`$.

Let $`G_0`$ be the empty graph. For a limit $`\xi`$ let $`G_\xi`$ be the disjoint union of the $`G_\eta`$, $`\eta\lt \xi`$. Given $`G_\xi`$, let $`X`$ be a set of size $`(\mu+|V(G_\xi)|)^+`$. For every injection $`h:V(G_\xi)\to X`$ take a new copy $`G^h=\{v^h:v\in V(G_\xi)\}`$ of $`G_\xi`$ and join $`v^h`$ to $`h(v)`$ for every $`v`$. The result, on $`X\cup\bigcup_hV(G^h)`$, is $`G_{\xi+1}`$. The set $`X`$ is independent, and there are no edges between different copies.

*Girth.* A cycle of $`G_{\xi+1}`$ that misses $`X`$ lies in one copy, so its length is at least $`6`$. Let a cycle meet $`X`$ in $`m\ge1`$ vertices. They cut it into $`m`$ segments, each inside one copy. A segment in $`G^h`$ from $`v^h`$ to $`w^h`$ is entered from $`h(v)`$ and left to $`h(w)`$. If $`v=w`$, then the cycle passes $`h(v),v^h,h(v)`$, which is impossible. So $`v\ne w`$, and $`h(v)\ne h(w)`$ since $`h`$ is injective. Therefore $`m\ge2`$, every segment has at least two vertices, and the length is at least $`3m\ge6`$.

*Property (3.1).* It is clear for $`\xi=0`$, and for limits it follows from the smaller cases. For $`\xi+1`$ let $`f:G_{\xi+1}\to H`$ be a homomorphism with $`|V(H)|\le\mu`$. Some $`c\in V(H)`$ has $`|f^{-1}(c)\cap X|\ge|V(G_\xi)|`$. Choose an injection $`h`$ from $`V(G_\xi)`$ into this set. Every $`v^h`$ is adjacent to a vertex of colour $`c`$, so $`v\mapsto f(v^h)`$ is a homomorphism from $`G_\xi`$ to $`H[N(c)]`$. Hence $`\mathrm{rk}(H[N(c)])\ge\xi`$ and $`\mathrm{rk}(H)\ge\xi+1`$.

Given $`H`$ without $`K_\omega`$, let $`\mu=|V(H)|+\aleph_0`$ and $`\xi=\mathrm{rk}(H)+1`$. Then $`G_\xi\not\to H`$ by (3.1). $`\square`$

## 4. Proof of Theorem 3

**Lemma.** Let $`G`$ have girth at least $`13`$. For a well-order of $`V(G)`$ and a vertex $`u`$ let $`W(u)`$ be the set of all $`v`$ for which some path of length at most $`3`$ from $`u`$ to $`v`$ has $`v`$ as its least vertex. There is a well-order for which every $`W(u)`$ is finite.

*Proof.* Induction on $`|V(G)|`$. If $`V(G)`$ is countable, use an order of type at most $`\omega`$. Let $`V(G)`$ be uncountable. Take a filtration into $`6`$-convex sets $`A_\alpha`$. Order each $`G[A_{\alpha+1}\setminus A_\alpha]`$ by the induction hypothesis, and put these pieces one after another.

First, for $`u\notin A_\alpha`$ there is at most one $`p\in A_\alpha`$ that is joined to $`u`$ by a path of length at most $`3`$ meeting $`A_\alpha`$ only in $`p`$. Suppose $`P`$ and $`P'`$ are such paths to $`p\ne p'`$. Then $`P\cup P'`$ contains a path $`Q`$ from $`p`$ to $`p'`$ of length at most $`6`$. Since $`p\notin P'`$, the first edge of $`Q`$ is the edge of $`P`$ at $`p`$. Its other end is not in $`A_\alpha`$. This contradicts convexity.

We show by induction along the order that $`W(u)`$ is finite. Let $`u\in A_{\alpha+1}\setminus A_\alpha`$, and let $`P`$ be a path of length at most $`3`$ from $`u`$ to $`v=\min P`$. If $`v\notin A_\alpha`$, then no vertex of $`P`$ is in $`A_\alpha`$, and $`P\subseteq A_{\alpha+1}`$ by convexity. So $`P`$ lies in $`G[A_{\alpha+1}\setminus A_\alpha]`$, and there are finitely many such $`v`$ by the choice of the order there. If $`v\in A_\alpha`$, let $`p`$ be the first vertex of $`P`$ in $`A_\alpha`$. It is determined by $`u`$, and $`v\in W(p)`$. Since $`p\lt u`$, the set $`W(p)`$ is finite. $`\square`$

Let $`G`$ have girth at least $`13`$, with a well-order as in the Lemma. Choose $`r:V(G)\to\omega`$ greedily so that $`r(u)\ne r(v)`$ whenever $`v\in W(u)`$, $`v\ne u`$. Then

**(4.1)** on every path $`P`$ of length at most $`3`$ the colour $`r(\min P)`$ occurs only at $`\min P`$.

Write $`x\to y`$ if $`xy`$ is an edge and $`y\lt x`$. Each $`x`$ has finitely many $`y`$ with $`x\to y`$, since $`y\in W(x)`$. Let $`r'(x)=\{r(y):x\to y\}`$ and

```math
f(x)=\bigl(r(x),\{(r(y),r'(y)):x\to y\}\bigr).
```

There are countably many values. Let $`G/f`$ have the values of $`f`$ as vertices and the pairs $`f(x)f(y)`$, $`xy\in E(G)`$, as edges. Adjacent vertices of $`G`$ have different $`r`$, so there are no loops and $`f`$ is a homomorphism. We show that $`G/f`$ is triangle-free. As a countable triangle-free graph it then embeds in $`R`$, which proves the first part.

Let $`a,b,c`$ be a triangle in $`G/f`$. Write $`a\to b`$ if some $`x\to y`$ has $`f(x)=a`$ and $`f(y)=b`$. Every two of $`a,b,c`$ are related in at least one direction. Hence, after renaming, $`a\to b\to c`$ and either $`a\to c`$ or $`c\to a`$. The values $`r(a),r(b),r(c)`$ are pairwise distinct. Fix $`x\to y`$ with $`f(x)=a`$ and $`f(y)=b`$.

* If $`a\to c`$, then $`f(x)=a`$ gives $`x\to w`$ with $`r(w)=r(c)`$, and $`f(y)=b`$ gives $`y\to z`$ with $`r(z)=r(c)`$. Here $`w\ne y`$, and $`w\ne z`$ since $`G`$ has no triangle. So $`w\,x\,y\,z`$ is a path. Its least vertex is $`w`$ or $`z`$, and these have the same colour, contrary to (4.1).
* If $`c\to a`$, then $`r(a)\in r'(z')`$ for every $`z'`$ with $`f(z')=c`$. So $`f(y)=b`$ gives $`y\to z`$ with $`r(z)=r(c)`$ and $`r(a)\in r'(z)`$, that is, $`z\to w`$ with $`r(w)=r(a)`$. Then $`x\gt y\gt z\gt w`$ is a path with least vertex $`w`$, and $`r(w)=r(x)`$, contrary to (4.1).

For the second part, let $`H`$ be triangle-free. Let $`\Gamma`$ be a triangle-free graph with chromatic number greater than $`|V(H)|+\aleph_0`$ [2], and replace each edge of $`\Gamma`$ by a path of length $`3`$. A graph of uncountable chromatic number contains a cycle of length $`4`$ [3], so the new graph $`G`$ has girth exactly $`12`$. If $`f:G\to H`$ is a homomorphism, some edge $`uv`$ of $`\Gamma`$ has $`f(u)=f(v)`$. The path $`u\,x\,y\,v`$ then gives a triangle $`f(u),f(x),f(y)`$ in $`H`$, a contradiction. $`\square`$

## 5. Remarks

**The constants.** Theorems 1 and 2 leave no gap. Girth $`6`$ is not enough for a common target without $`K_\omega`$, and girth $`7`$ is enough. In the construction of Theorem 2 two copies that are attached at both ends of the same edge give a cycle of length $`6`$. In the proof of Theorem 1 exactly this is excluded by (2.2).

**The clique condition.** If $`H\supseteq K_\omega`$, then every graph without a four-cycle maps to $`H`$, because its chromatic number is countable [3]. So for $`l\ge4`$ the condition that $`H`$ has no $`K_\omega`$ is necessary in Problem 10.1.

**Choice.** The proofs use the axiom of choice and no other hypothesis beyond ZF.

## References

1. C. W. Henson, *A family of countable homogeneous graphs*, Pacific J. Math. 38 (1971), 69–83.
2. P. Erdős and R. Rado, *A construction of graphs without triangles having pre-assigned order and chromatic number*, J. London Math. Soc. 35 (1960), 445–448.
3. P. Erdős and A. Hajnal, *On chromatic number of graphs and set-systems*, Acta Math. Acad. Sci. Hungar. 17 (1966), 61–99.
