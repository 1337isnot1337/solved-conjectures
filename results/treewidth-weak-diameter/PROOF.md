# Two-colorings of graphs of bounded treewidth with quadratic weak diameter

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3323)

Graphs are finite and simple. The distance $`d(u,v)`$ is taken in the whole graph $`G`$ and is $`\infty`$ if $`u`$ and $`v`$ lie in different components. A coloring need not be proper. A path is *monochromatic* if all its vertices have the same color.

**Theorem 1.** Let $`k\ge1`$. The vertices of every graph $`G`$ of treewidth at most $`k`$ can be colored with two colors such that any two vertices joined by a monochromatic path are at distance at most $`4k^2+3k-2`$ in $`G`$.

Dvořák and Norin proved this with some function $`f(k)`$ in place of the quadratic bound, in [Lemma 10](https://arxiv.org/pdf/2202.07293) of their paper on intersection graphs. Their proof gives $`f(k)\le k^{O(k)}`$. In [Problem 28 of the 2026 Barbados Graph Theory Workshop list](https://web.math.princeton.edu/~pds/barbados26/problems2.pdf), Michał Pilipczuk asked for a better bound, ideally one that is polynomial in $`k`$.

The lemma of Dvořák and Norin is stated for a larger class. A tree decomposition is *$`k`$-dominated* if every bag $`\beta(t)`$ has a set of at most $`k`$ vertices that dominates $`G[\beta(t)]`$.

**Theorem 2.** Let $`k\ge1`$. Every graph with a $`k`$-dominated tree decomposition has a 2-coloring in which any two vertices joined by a monochromatic path are at distance at most $`8k^2+k-1`$.

The third version concerns all scales. In a weighted graph the edges have positive lengths and $`d`$ is the resulting distance.

**Theorem 3.** Let $`k\ge1`$, let $`G`$ be a weighted graph of treewidth at most $`k`$, and let $`r>0`$. There is a 2-coloring of $`V(G)`$ with the following property. If $`x_0,\dots,x_m`$ have the same color and $`d(x_{i-1},x_i)\le r`$ for all $`i`$, then $`d(x_0,x_m)\le(14k^2+13k)\,r`$.

In other words, weighted graphs of treewidth at most $`k`$ have Assouad–Nagata dimension at most 1 with the control function $`(14k^2+13k)\,r`$. That the dimension is at most 1 was known, with a constant depending on $`k`$ in an unspecified way ([Liu](https://arxiv.org/abs/2308.12273), [Distel](https://arxiv.org/abs/2308.10377)).

**Idea.** Go through the tree decomposition from the root. Give each new vertex an integer label such that labels change by at most the distance, and color by parity. The label of a new vertex is as large as this rule allows, but at most one more than the largest label in its bag. Then a new vertex far from the rest of its bag starts a new component, and the older components in the bag are closed off by rings of vertices with intermediate labels. The rings around an old vertex could become large if it stays in the bags for a long time. To prevent this, gaps between the labels in a bag are closed at each step without changing parities. Then the labels in a bag span only $`O(k)`$ integers, and this bounds how far a component can move away from the bag in which it starts.

## 1. Introducing vertices one at a time

A *rooted structure* for $`G`$ is a rooted forest on the vertex set $`V(G)`$ together with a set $`S(v)`$ for each vertex $`v`$. The set $`S(v)`$ consists of proper ancestors of $`v`$. With $`B(v)=S(v)\cup\{v\}`$, two conditions hold.

* (D1) If $`v`$ is a root, then $`S(v)=\emptyset`$. Otherwise $`S(v)\subseteq B(p)`$ for the parent $`p`$ of $`v`$.
* (D2) If $`uv`$ is an edge of $`G`$, then $`u\in S(v)`$ or $`v\in S(u)`$.

Here $`G`$ need not contain the edges of the forest. We say *below* for "is a descendant of or equal to", and *strictly below* for "is a proper descendant of".

**Lemma 1.** If $`G`$ has a tree decomposition $`(T,\beta)`$, then it has a rooted structure in which each $`B(v)`$ is contained in a bag of $`(T,\beta)`$. If $`G`$ has treewidth at most $`k`$, it has a rooted structure with $`|S(v)|\le k`$ for all $`v`$.

*Proof.* Root $`T`$. For a vertex $`v`$ let $`t(v)`$ be the highest node whose bag contains $`v`$. For a node $`t`$ let $`N(t)`$ be the set of vertices $`v`$ with $`t(v)=t`$, and order $`N(t)`$ linearly. Let $`S(v)`$ consist of the vertices of $`\beta(t(v))`$ that are not in $`N(t(v))`$ or come before $`v`$ in $`N(t(v))`$. The parent of $`v`$ is the vertex before $`v`$ in $`N(t(v))`$. If $`v`$ is the first vertex of $`N(t(v))`$, its parent is the last vertex of $`N(t')`$ for the nearest proper ancestor $`t'`$ of $`t(v)`$ with $`N(t')\neq\emptyset`$, and $`v`$ is a root if there is none.

If $`u\in\beta(t)`$, then $`t(u)`$ is an ancestor of $`t`$ or equal to $`t`$. So $`S(v)`$ consists of proper ancestors of $`v`$. If $`v`$ has a predecessor $`p`$ in $`N(t(v))`$, then $`S(v)=B(p)`$. Let $`v`$ be the first vertex of $`N(t)`$, $`t=t(v)`$. Then $`S(v)`$ is empty if $`t`$ is the root of $`T`$, and otherwise it is contained in the bag of the parent of $`t`$. Bags of nodes with $`N=\emptyset`$ are contained in the bag of their parent, or are empty at the root. So $`S(v)\subseteq\beta(t')`$ if $`t'`$ exists, and $`\beta(t')=B(p)`$ for the last vertex $`p`$ of $`N(t')`$. If $`t'`$ does not exist, then $`S(v)=\emptyset`$. This proves (D1).

For (D2) let $`uv`$ be an edge and $`t`$ a node with $`u,v\in\beta(t)`$. Then $`t(u)`$ and $`t(v)`$ are on the path from the root to $`t`$. We may assume that $`t(u)`$ is higher than $`t(v)`$, or that they are equal and $`u`$ comes before $`v`$. Since $`t(v)`$ is on the path from $`t(u)`$ to $`t`$, we have $`u\in\beta(t(v))`$, and so $`u\in S(v)`$. The last statement holds because $`B(v)\subseteq\beta(t(v))`$. $`\square`$

Fix a rooted structure. We use three consequences.

* (A) If $`u\in B(w)`$, then $`u\in B(w')`$ for every $`w'`$ on the path from $`u`$ to $`w`$. This follows by applying (D1) repeatedly, starting from $`w`$.
* (B) Every connected subgraph $`F`$ of $`G`$ contains a vertex $`t`$ such that all vertices of $`F`$ are below $`t`$. We call $`t`$ the *top* of $`F`$. To see this, note that adjacent vertices are comparable in the forest by (D2). Let $`t`$ be a vertex of $`F`$ of least depth. The vertices of a path starting at $`t`$ in $`F`$ are all below $`t`$: if $`x`$ is below $`t`$ and $`y\in F`$ is adjacent to $`x`$, then $`y`$ is below $`x`$ or an ancestor of $`x`$, and in the second case it is comparable with $`t`$ and not strictly above it.
* (C) Let $`P`$ be a path in $`G`$ that starts at a vertex below $`w`$ and ends at a vertex not below $`w`$. Let $`q`$ be its first vertex not below $`w`$. Then $`q\in S(w)`$. Indeed the vertex $`z`$ before $`q`$ is below $`w`$ and adjacent to $`q`$, so $`q`$ is a proper ancestor of $`w`$, and $`q\in S(z)`$ by (D2). By (A), $`q\in B(w)`$.

## 2. The coloring

We define labels $`\ell_v:B(v)\to\mathbb Z`$ for all $`v`$, from the roots downwards. If $`S(v)=\emptyset`$, let $`\ell_v(v)=0`$. Otherwise let $`p`$ be the parent of $`v`$, and let $`a_1<\dots<a_m`$ be the distinct values of $`\ell_p`$ on $`S(v)`$. Define $`\varphi=\varphi_v`$ on these values by $`\varphi(a_1)=a_1`$ and

```math
\varphi(a_{i+1})-\varphi(a_i)=\begin{cases}1&\text{if }a_{i+1}-a_i\text{ is odd,}\\2&\text{if }a_{i+1}-a_i\text{ is even.}\end{cases}
```

Put

```math
\ell_v(u)=\varphi(\ell_p(u))\quad(u\in S(v)),\qquad M_v=\max_{S(v)}\ell_v,\qquad \ell_v(v)=\min\Bigl(M_v+1,\ \min_{u\in S(v)}\bigl(\ell_v(u)+d(u,v)\bigr)\Bigr).
```

Color $`v`$ by the parity of $`\ell_v(v)`$.

The map $`\varphi`$ is strictly increasing, preserves parity, and satisfies $`\varphi(b)-\varphi(a)\le b-a`$ for $`a<b`$. $`(1)`$

**Lemma 2.** Let $`u,u'\in B(v)`$.

(a) $`|\ell_v(u)-\ell_v(u')|\le d(u,u')`$.

(b) The color of $`u`$ is the parity of $`\ell_v(u)`$.

(c) If $`u`$ and $`u'`$ are adjacent and have the same color, then $`\ell_v(u)=\ell_v(u')`$.

(d) If $`u,u'\in B(w)`$ for some $`w`$ below $`v`$, then $`\ell_v(u)-\ell_v(u')`$ and $`\ell_w(u)-\ell_w(u')`$ have the same sign or are both 0.

*Proof.* (b) and (d) follow from (1) and (A). We prove (a) by induction from the root. For $`u,u'\in S(v)`$ it follows from (1) and the statement for the parent. Let $`u\in S(v)`$ and $`u'=v`$. Then $`\ell_v(v)\le\ell_v(u)+d(u,v)`$ by definition. If $`\ell_v(v)=M_v+1`$, then $`\ell_v(u)<\ell_v(v)`$. Otherwise $`\ell_v(v)=\ell_v(u'')+d(u'',v)`$ for some $`u''\in S(v)`$, and $`\ell_v(u'')\ge\ell_v(u)-d(u,u'')\ge\ell_v(u)-d(u,v)-d(v,u'')`$, so $`\ell_v(v)\ge\ell_v(u)-d(u,v)`$. Part (c) follows from (a) and (b). $`\square`$

## 3. Monochromatic subgraphs

Let $`F`$ be a connected subgraph of $`G`$ all of whose vertices have the same color, and let $`t`$ be its top.

**Lemma 3.** For every vertex $`w`$ of the forest, $`\ell_w`$ is constant on $`F\cap B(w)`$.

*Proof.* First let $`p,q\in F\cap B(w)`$, and let $`P`$ be a path in $`F`$ from $`p`$ to $`q`$ whose interior vertices are all strictly below $`w`$. We show $`\ell_w(p)=\ell_w(q)`$ by induction on the length of $`P`$. If $`P`$ has no interior vertices, this is Lemma 2(c), or $`p=q`$. Otherwise let $`u`$ be the top of the interior of $`P`$, and let $`y`$ be the interior vertex next to $`p`$. Since $`p\in B(w)`$, the vertex $`p`$ is a proper ancestor of $`y`$, and $`p\in S(y)`$ by (D2). As $`u`$ is on the path from $`p`$ to $`y`$ in the forest, $`p\in B(u)`$ by (A). In the same way $`q\in B(u)`$. The interior vertices of the subpaths $`P[p,u]`$ and $`P[u,q]`$ are strictly below $`u`$, and both subpaths are shorter than $`P`$. By induction $`\ell_u(p)=\ell_u(u)=\ell_u(q)`$. Lemma 2(d) gives $`\ell_w(p)=\ell_w(q)`$.

Now let $`w`$ be arbitrary. If $`F\cap B(w)`$ contains a vertex $`f`$, then $`w`$ is below $`f`$, which is below $`t`$. So we may assume that $`w`$ is below $`t`$, and we use induction along the path from $`t`$ to $`w`$. We have $`F\cap B(t)=\{t\}`$, because the other elements of $`B(t)`$ are proper ancestors of $`t`$. Let $`w\neq t`$, with parent $`p`$. Then $`F\cap S(w)\subseteq F\cap B(p)`$, so $`\ell_p`$ is constant on $`F\cap S(w)`$, and so is $`\ell_w`$. If $`w\in F`$, take a path in $`F`$ from $`w`$ to $`t`$ and let $`q`$ be its first vertex not below $`w`$. By (C), $`q\in S(w)`$, and the first part of the proof, applied to the subpath from $`w`$ to $`q`$, gives $`\ell_w(w)=\ell_w(q)`$. $`\square`$

If $`f\in F`$ and $`w`$ is on the path from $`t`$ to $`f`$ in the forest, $`w\ne t`$, then $`F\cap S(w)\neq\emptyset`$. $`(2)`$

This follows from (C), applied to a path in $`F`$ from $`f`$ to $`t`$. So for every such $`w`$, and for $`w=t`$, the set $`F\cap B(w)`$ is not empty. Let $`\lambda_w`$ be the value of $`\ell_w`$ on it.

**Lemma 4.** Let $`R=\ell_t(t)-\min_{B(t)}\ell_t`$. Let $`f\in F`$, let $`w`$ be on the path from $`t`$ to $`f`$ in the forest, and let $`y\in B(w)`$ with $`\ell_w(y)\le\lambda_w`$. Then some vertex of $`B(t)`$ has distance at most $`R-(\lambda_w-\ell_w(y))`$ from $`y`$.

*Proof.* We use induction along the path. For $`w=t`$ we have $`y\in B(t)`$ and $`R-(\ell_t(t)-\ell_t(y))\ge0`$. Let $`w\neq t`$, let $`p`$ be its parent, and take $`g\in F\cap S(w)`$ by (2). Then $`\lambda_p=\ell_p(g)`$ and $`\lambda_w=\ell_w(g)`$.

If $`y\in S(w)`$, then $`\ell_p(y)\le\lambda_p`$ and $`\lambda_w-\ell_w(y)\le\lambda_p-\ell_p(y)`$ by (1). The statement for $`p`$ gives the claim.

Let $`y=w`$. Since $`\ell_w(w)\le\lambda_w=\ell_w(g)\le M_w`$, the definition of $`\ell_w(w)`$ gives $`\ell_w(w)=\ell_w(u)+d(u,w)`$ for some $`u\in S(w)`$. Here $`\ell_w(u)<\lambda_w`$, so by the case already proved some vertex of $`B(t)`$ has distance at most $`R-(\lambda_w-\ell_w(u))`$ from $`u`$. Its distance from $`w`$ is at most

```math
R-(\lambda_w-\ell_w(u))+\ell_w(w)-\ell_w(u)=R-(\lambda_w-\ell_w(w)).\qquad\square
```

With $`w=y=f`$ this shows that **every vertex of $`F`$ has distance at most $`R`$ from $`B(t)`$**.

**Lemma 5.** Let $`D`$ be a set of at most $`n\ge1`$ vertices and let every vertex of $`F`$ have distance at most $`a`$ from $`D`$. Then any two vertices of $`F`$ have distance at most $`2a+(n-1)(2a+1)`$.

*Proof.* For $`f\in F`$ choose $`c(f)\in D`$ with $`d(f,c(f))\le a`$. If $`f`$ and $`f'`$ are adjacent, then $`d(c(f),c(f'))\le2a+1`$. Join two elements of $`D`$ if their distance is at most $`2a+1`$. For $`f,f'\in F`$ there is a path from $`c(f)`$ to $`c(f')`$ in this graph on $`D`$, because $`F`$ is connected, and hence there is one with at most $`n-1`$ edges. $`\square`$

*Proof of Theorem 1.* Take a rooted structure with $`|S(v)|\le k`$ and the coloring of Section 2. Let $`F`$ be a monochromatic path with top $`t`$. If $`S(t)=\emptyset`$, then $`R=0`$. Otherwise $`\ell_t`$ has at most $`k`$ values on $`S(t)`$, and consecutive ones differ by at most 2. So $`M_t-\min_{S(t)}\ell_t\le2(k-1)`$. Since $`\ell_t(t)\le M_t+1`$ and $`\ell_t(t)>\min_{S(t)}\ell_t`$, we get $`R\le2k-1`$. By Lemma 5 with $`D=B(t)`$, $`n=k+1`$ and $`a=2k-1`$, the ends of $`F`$ have distance at most

```math
2(2k-1)+k(4k-1)=4k^2+3k-2.\qquad\square
```

*Proof of Theorem 2.* Take the rooted structure of Lemma 1 for a $`k`$-dominated tree decomposition. Let $`F`$ and $`t`$ be as before. The set $`B(t)`$ is contained in a bag, so there is a set $`D`$ of at most $`k`$ vertices such that every vertex of $`B(t)`$ is in $`D`$ or adjacent to a vertex of $`D`$. So $`S(t)`$ is a union of at most $`k`$ sets in which distances are at most 2. By Lemma 2(a), the labels $`\ell_t`$ on each of them lie in an interval of length 2. Since consecutive values of $`\ell_t`$ on $`S(t)`$ differ by at most 2, all values lie in an interval of length at most $`2k+2(k-1)=4k-2`$. Hence $`R\le4k-1`$, and every vertex of $`F`$ has distance at most $`4k`$ from $`D`$. By Lemma 5 with $`n=k`$ and $`a=4k`$, the ends of $`F`$ have distance at most $`8k+(k-1)(8k+1)=8k^2+k-1`$. $`\square`$

## 4. Weighted graphs and larger scales

*Proof of Theorem 3.* We may assume $`r=1`$. Subdivide the edges so that all edges have length at most $`\frac12`$. Distances between old vertices do not change. The treewidth is still at most $`k`$: for $`k=1`$ the graph is a forest, and for $`k\ge2`$ an edge $`uv`$ replaced by a path $`u,y_1,\dots,y_m,v`$ needs only the additional bags $`\{u,v,y_1\},\{v,y_1,y_2\},\dots,\{v,y_{m-1},y_m\}`$. It suffices to color the new graph, which we call $`G`$ again. Take a rooted structure with $`|S(v)|\le k`$.

**Coloring.** Labels are now real numbers. Define $`\ell_v`$ as in Section 2, with two changes. First, $`\varphi(a_{i+1})-\varphi(a_i)=a_{i+1}-a_i`$ if this difference is less than 7. If it is at least 7, subtract a multiple of 4 such that the result is in $`[3,7)`$. Second, $`M_v+1`$ is replaced by $`M_v+3`$. Color $`v`$ black if $`\ell_v(v)`$ is modulo 4 in $`[0,2)`$, and white if it is in $`[2,4)`$.

Again $`\varphi`$ is strictly increasing, $`\varphi(a)\equiv a`$ modulo 4, and $`\varphi(b)-\varphi(a)\le b-a`$ for $`a<b`$. Moreover, if $`b-a<3`$ or $`\varphi(b)-\varphi(a)<3`$, then $`\varphi(b)-\varphi(a)=b-a`$. $`(3)`$ For if some difference between $`a`$ and $`b`$ is changed, then it was at least 7 and is at least 3 afterwards.

Lemma 2(a) holds with the same proof. The residue of $`\ell_v(u)`$ modulo 4 does not depend on $`v`$. We write $`\rho(u)`$ for it.

**The subgraph $`F`$.** Let $`x_0,\dots,x_m`$ be as in the theorem. We may assume that they are black. For white, subtract 2 from all residues in the definition of $`\lambda`$ below; this changes nothing else, because only differences of values of $`\lambda`$ and differences $`\ell_w-\lambda`$ up to a constant are used. Let $`F`$ be the union of shortest paths from $`x_{i-1}`$ to $`x_i`$ for $`i=1,\dots,m`$, or the single vertex $`x_0`$ if $`m=0`$. It is connected. If $`y`$ and $`y'`$ are adjacent, then they are in a common set $`B(v)`$ by (D2), and $`|\ell_v(y)-\ell_v(y')|\le d(y,y')`$. Every vertex $`y`$ of $`F`$ is joined to some $`x_i`$ by a path of length at most $`\frac12`$. So the circular distance modulo 4 between $`\rho(y)`$ and $`\rho(x_i)\in[0,2)`$ is at most $`\frac12`$, and there is a unique

```math
\lambda(y)\in[-\tfrac12,\tfrac52)\quad\text{with}\quad\lambda(y)\equiv\rho(y)\pmod4 .
```

**Lemma 3′.** For every $`w`$, the function $`\ell_w-\lambda`$ is constant on $`F\cap B(w)`$.

*Proof.* Let $`p,q\in F\cap B(w)`$ be adjacent. Then $`(\ell_w(p)-\ell_w(q))-(\lambda(p)-\lambda(q))`$ is a multiple of 4 and has absolute value less than $`\frac12+3`$. So it is 0. Next let $`p,q\in F\cap B(w)\cap B(u)`$, where $`u`$ is below $`w`$. Since $`|\lambda(p)-\lambda(q)|<3`$, it follows from (3) and (A) that $`\ell_w(p)-\ell_w(q)=\lambda(p)-\lambda(q)`$ holds if and only if $`\ell_u(p)-\ell_u(q)=\lambda(p)-\lambda(q)`$. With these two facts in place of Lemma 2(c) and (d), the proof of Lemma 3 applies with $`\ell_w-\lambda`$ in place of $`\ell_w`$. $`\square`$

Let $`t`$ be the top of $`F`$. Statement (2) holds as before. For $`w`$ on a path in the forest from $`t`$ to a vertex of $`F`$ let $`c_w`$ be the value of $`\ell_w-\lambda`$ on $`F\cap B(w)`$, and let $`U_w=c_w+\frac52`$. Since $`-\frac12\le\lambda<\frac52`$ on $`F`$,

```math
\ell_w(g)\lt U_w\le\ell_w(g)+3\qquad\text{for all }g\in F\cap B(w). \tag{4}
```

**Lemma 4′.** Let $`R=U_t-\min_{B(t)}\ell_t`$. Let $`w`$ be on the path from $`t`$ to a vertex of $`F`$ in the forest, and let $`y\in B(w)`$ with $`\ell_w(y)<U_w`$. Then some vertex of $`B(t)`$ has distance at most $`R-(U_w-\ell_w(y))`$ from $`y`$.

*Proof.* For $`w=t`$ we have $`y\in B(t)`$ and $`R-(U_t-\ell_t(y))\ge0`$. Let $`w\ne t`$ with parent $`p`$, and take $`g\in F\cap S(w)`$.

Let $`y\in S(w)`$. Put $`\alpha=\ell_w(y)-\ell_w(g)`$ and $`\alpha'=\ell_p(y)-\ell_p(g)`$. By (4), $`\alpha<U_w-\ell_w(g)\le3`$. If $`\alpha>0`$, then $`\alpha'=\alpha`$ by (3). If $`\alpha\le0`$, then $`\alpha'\le\alpha`$. So $`\alpha'\le\alpha`$ in both cases. Since $`U_w-\ell_w(g)=\frac52-\lambda(g)=U_p-\ell_p(g)`$, we get

```math
U_p-\ell_p(y)=\tfrac52-\lambda(g)-\alpha'\ge\tfrac52-\lambda(g)-\alpha=U_w-\ell_w(y)>0 ,
```

and the statement for $`p`$ gives the claim.

Let $`y=w`$. By (4), $`\ell_w(w)<U_w\le\ell_w(g)+3\le M_w+3`$. So $`\ell_w(w)=\ell_w(u)+d(u,w)`$ for some $`u\in S(w)`$, and $`\ell_w(u)<U_w`$. The claim follows as in Lemma 4. $`\square`$

By (4) and Lemma 4′ with $`y=w=f`$, every vertex $`f`$ of $`F`$ has distance at most $`R`$ from $`B(t)`$.

**Conclusion.** If $`S(t)=\emptyset`$, or if $`\ell_t(t)`$ is the least value of $`\ell_t`$ on $`B(t)`$, then $`R\le3`$ by (4). Otherwise the at most $`k`$ values of $`\ell_t`$ on $`S(t)`$ have consecutive differences less than 7, so $`M_t-\min_{B(t)}\ell_t\le7(k-1)`$, and $`U_t\le\ell_t(t)+3\le M_t+6`$. In all cases $`R\le7k-1`$. Edges of $`F`$ have length at most $`\frac12`$. The argument of Lemma 5 with $`D=B(t)`$ gives

```math
d(x_0,x_m)\le2R+k\bigl(2R+\tfrac12\bigr)\le(2k+2)(7k-1)+\tfrac k2\le14k^2+13k .\qquad\square
```

## 5. Remarks

1. **Lower bound.** Let $`f(k)`$ be the least value that is possible in Theorem 1. Then $`f(k)\ge k-2`$ for $`k\ge2`$. Take an $`m\times m`$ grid with one diagonal in each square, all in the same direction, and $`m=k-1`$. Processing it column by column shows that its treewidth is at most $`m+1`$. In every 2-coloring there is a path in the first color from the left to the right side or a path in the second color from the top to the bottom (the Hex theorem of Gale). Its ends have distance at least $`m-1`$. So $`f`$ grows at least linearly and at most quadratically. We do not know the right order.
2. **Infinite graphs.** Theorem 1 holds for infinite graphs of treewidth at most $`k`$. The proof uses only that $`d`$ is a metric with integer values, possibly infinite, in which adjacent vertices have distance 1. So for each finite subgraph $`H`$ of $`G`$ it gives a 2-coloring of $`H`$ that has the property with the distance of $`G`$, and a compactness argument finishes the proof.
3. **Tree covers.** By [Theorem 3.1 of Le, Pham, Than and Tran](https://arxiv.org/pdf/2608.13508), a finite metric space with a 1-dimensional control function $`cr`$, $`c`$ constant, has a tree cover with two trees and stretch $`12(3c+2)^2`$. With Theorem 3, connected graphs of treewidth at most $`k`$ have tree covers with two trees and stretch $`O(k^4)`$. Their Theorem 1.2 states this with an unspecified constant depending on $`k`$.
4. **Algorithm.** Given a tree decomposition and the distances in $`G`$, the coloring is computed in one pass.
