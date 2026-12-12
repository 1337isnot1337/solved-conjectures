# Finiteness of locally strongly regular graphs

**Theorem.** Let $`G`$ be a connected simple graph. Suppose that for every vertex $`x`$ the open neighborhood induces a connected noncomplete strongly regular graph $`H_x`$ of fixed finite parameters $`(v,k,\lambda,\mu)`$. Then $`G`$ is finite.

The local graphs may be nonisomorphic. Since a connected noncomplete graph has a pair at distance two, $`\mu\ge1`$. The theorem answers [Weetman's conjecture](https://doi.org/10.1112/jlms/50.2.209) in the form of [Chen, Conjecture 1.14](https://arxiv.org/pdf/2610.36620v2#page=7). Chen's Theorem 1.15 proves it for $`\mu>1`$, and the case $`\mu=1`$, $`\lambda=0`$ follows from Weetman, as recorded there. We prove the outstanding case $`\mu=1`$, $`\lambda>0`$. The proof works conditionally on the local parameters, without deciding which local graphs exist.

## Strategy

For the remaining case fix a root and write $`q=\lambda+1`$. A geodesic step gives a matching inside the link of its middle vertex. The matching controls all but one clique on each edge. We discount the largest contribution from a single clique and count how many ways a step can preserve the resulting integer along successive steps. This gives an upper bound $`(q-1)(k-q)/2`$ for the exponential growth of the spheres.

If $`G`$ were infinite, this growth bound would allow a square-summable radial test function. The positive nonprincipal eigenvalue of the links bounds the norm of the ambient adjacency operator. A second use of the links, to count the neighbors of a predecessor set, shows that the test function violates the norm bound. The contradiction is uniform in the parameters.

## 1. Lines and a matching

A link $`H=H_x`$ has $`v`$ vertices and degree $`k`$. Adjacent vertices have $`q-1`$ common neighbors, and distinct nonadjacent vertices have one. Counting paths of length two from a vertex to its nonneighbors gives

```math
T=k-q,\qquad v=1+k+kT.
```

The neighborhood of a vertex in $`H`$ is a union of disjoint cliques. Indeed, an induced path on three vertices there would give its endpoints two common neighbors. Each clique has size $`q`$ by regularity inside the neighborhood. Thus $`k=rq`$, where $`r`$ is the number of these cliques, and every edge of $`H`$ lies in a unique maximal clique, of size $`q+1`$, called a **line**. Any cycle of length four in $`H`$ is contained in one line. Both diagonals must be present by uniqueness of a common neighbor for nonadjacent pairs.

In $`G`$, each triangle therefore belongs to one maximal clique, of size $`q+2`$, which we call a **block**. On an edge $`xy`$, the blocks cut the $`k`$ common neighbors into $`r`$ disjoint cliques of size $`q`$, with no edges between cliques. This description follows by looking at the lines through $`y`$ in $`H_x`$. In particular it gives the same partition at either endpoint.

**Matching lemma.** In $`H`$ let $`p,y`$ be nonadjacent with common neighbor $`w`$. Adjacency matches the neighbors of $`p`$ outside the line $`pw`$ bijectively to the neighbors of $`y`$ outside the line $`yw`$.

Indeed, such a neighbor $`a`$ of $`p`$ is nonadjacent to both $`y`$ and $`w`$. Let $`b`$ be the unique common neighbor of $`a,y`$. It cannot be $`w`$. If it were elsewhere on $`yw`$, the pair $`a,w`$ would have two common neighbors $`p,b`$. Thus $`b`$ belongs to the second set. The reverse construction gives the inverse.

The $`q`$ points other than $`p`$ on any other line through $`p`$ match into distinct lines through $`y`$. Two images on one line would give a four-cycle, hence a single line containing the two input points and the two images. This is impossible since the line through the inputs contains $`p`$, and each image is nonadjacent to $`p`$. There are only $`r-1`$ available output lines. Consequently

```math
r\ge q+1,\qquad k\ge q(q+1).\qquad (1)
```

## 2. An upper bound on sphere growth

Take a root $`o`$ in $`G`$ and let $`S_i`$ consist of the vertices at distance $`i`$ from $`o`$. Write $`x\to y`$ if $`x,y`$ are adjacent and $`y`$ is one layer farther out. A predecessor of $`y`$ is any such $`x`$.

For $`e=(x\to y)`$, the common neighbors are in the layers of $`x`$ and $`y`$. Call those in the layer of $`x`$ lower. On each block $`B`$ through $`e`$, let $`b_B(e)`$ count the lower common neighbors in that block. Put

```math
R(e)=\sum_B b_B(e),\qquad m(e)=\max_B b_B(e),\qquad h(e)=R(e)-m(e).
```

For $`p\to x\to y`$ the vertices $`p,y`$ are nonadjacent in $`H_x`$. Their common neighbor $`w`$ there must lie in the layer of $`x`$. In particular $`m(xy)\ge1`$ whenever $`x\ne o`$. Let $`I,J`$ be the blocks on the triangles $`pxw,xyw`$, respectively. The matching lemma in $`H_x`$ pairs common neighbors on $`px`$ outside $`I`$ with those on $`xy`$ outside $`J`$. Each lower input maps to a lower output by the distance inequality. Hence

```math
h(px)\ \le\ R(px)-b_I(px)\ \le\ R(xy)-b_J(xy).\qquad (2)
```

We count **pairs** $`(e,B)`$ with $`b_B(e)=m(e)`$. If several blocks tie for the maximum, we count all of them. For an outward edge we abbreviate $`(x\to y)`$ to $`xy`$. Let $`N_{i,d}`$ count these pairs with the tail of $`e`$ in $`S_i`$ and $`h(e)=d`$.

Fix a pair $`(xy,B)`$ at $`i\ge2`$, of value $`d`$. First suppose that every predecessor $`p`$ of $`x`$ has $`h(px)\ge d`$. There is a predecessor whose witness $`w`$ lies in $`B`$. Otherwise, take any $`p`$. Each lower input outside $`I`$ in the matching is itself a predecessor of $`x`$. Its image is its own witness with $`y`$, so every such image avoids $`B`$. The witness $`w`$ also avoids $`B`$ and is distinct from the images, which avoid $`J`$. This gives at least $`h(px)+1`$ lower points outside $`B`$, contrary to the definition of $`d`$.

For a predecessor with $`w\in B`$, we have $`J=B`$. Equality in (2) follows, so $`h(px)=d`$ and $`I`$ is maximizing on $`px`$. Every vertex $`p'`$ in $`I`$ in the layer of $`p`$ also has witness $`w`$ with $`y`$ in $`H_x`$. The same conclusion holds with $`p'`$ in place of $`p`$. There are $`m(px)+1`$ such vertices, including $`p`$, and $`m(p'x)=m(px)`$ for all of them.

For each transition from a pair $`(px,I)`$ of value $`d`$ to a pair $`(xy,B)`$ of value $`d`$ with these witness blocks, give weight $`1/(m(px)+1)`$. We have just shown that the incoming weight for the specified output is at least one. For a fixed input there are at most $`q-m(px)`$ choices of $`w`$ on $`I`$, since it must be in the upper layer. For each such choice there are at most $`T`$ choices of $`y`$, the neighbors of $`w`$ off the line $`pw`$ in $`H_x`$. This determines $`B`$. Since $`m(px)\ge1`$, the total outgoing weight is at most

```math
\frac{q-m(px)}{m(px)+1}\,T\ \le\ L,\qquad L=\frac{(q-1)T}{2}.
```

The remaining outputs have a predecessor edge with smaller value. Each such predecessor edge accounts for at most $`vr`$ outputs, allowing all choices of $`y`$ and of a block on $`xy`$. We conclude that

```math
N_{i,d}\le L N_{i-1,d}+vr\sum_{j\lt d}N_{i-1,j}\qquad(i\ge2).\qquad (3)
```

There are only the values $`0\le d\le k`$. For every $`s>\sqrt L`$, induction in $`d`$ gives $`\sum_{i\ge1}N_{i,d}s^{-2i}<\infty`$ by summing (3) over finite initial segments and using $`L/s^2<1`$. Each vertex in $`S_{i+1}`$ has at least one incoming edge, each with a maximizing block. Thus

```math
\sum_{i\ge0}|S_i|s^{-2i}<\infty\qquad(s>\sqrt L).\qquad (4)
```

## 3. Expansion of a set inside a link

Write $`\mathrm{Id}`$ for the identity matrix. The adjacency matrix $`A_H`$ of a link satisfies

```math
A_H^2=(k-1)\mathrm{Id}+(q-2)A_H+\mathbf J,
```

where $`\mathbf J`$ is the all-ones matrix. On the orthogonal complement of constants the possible eigenvalues are the roots $`\theta>0>\eta`$ of

```math
t^2-(q-2)t-(k-1)=0.\qquad (5)
```

For $`q=2`$ these roots are $`\pm\sqrt{k-1}`$. Since the trace is zero, $`k`$ would be an integer multiple of $`\sqrt{k-1}`$. This forces $`\sqrt{k-1}`$ to be an integer dividing both $`k`$ and $`k-1`$, impossible by (1). Hence $`q\ge3`$. In particular $`\theta\ge|\eta|`$. Write $`\varphi=(1+\sqrt5)/2`$. Then $`\theta\le\varphi\sqrt k`$ by (1) and (5).

**Expansion lemma.** For a set $`P`$ of $`c`$ vertices of $`H`$, let $`D`$ be the size of its closed neighborhood, including $`P`$. Then, with $`M=31/32`$,

```math
Mkc\le D\left(1+\frac{4c}{k}\right).\qquad (6)
```

We may take $`c>0`$. For each line meeting $`P`$ let $`j`$ be its number of points in $`P`$, and put $`F=\sum(j-1)`$. On the points in each intersection choose a tree. The union of these trees is a simple graph on $`P`$ with $`F`$ edges and girth at least five, since any triangle or four-cycle in $`H`$ is contained in one line. From a vertex of this union, the paths of lengths one and two without immediate reversal have distinct endpoints other than the starting vertex. Summing over starts gives $`\sum_{u\in P}\deg(u)^2\le c(c-1)`$ for the degrees in the union. Thus $`F\le c\sqrt{c-1}/2`$.

There are $`rc-F`$ lines meeting $`P`$ since $`\sum j=rc`$. They cover the closed neighborhood. They have the following number of incidences with points outside $`P`$

```math
\sum(q+1-j)=kc-(q+1)F.
```

To count distinct outside points, a point on $`l`$ such lines costs $`l-1`$ repetitions, at most $`\binom l2`$ for $`l\ge1`$. Each pair of those lines gives a nonadjacent pair in $`P`$, by taking one point from each. Such pairs cannot recur at another outside point because their common neighbor is unique, or at the same point from two different line pairs. If $`e(P)`$ counts edges spanned by $`P`$ in $`H`$, we have $`e(P)\ge F`$. It follows that

```math
D\ge c+kc-(q+1)F-\binom c2+e(P)
\ge kc-\frac{q c\sqrt c+c^2}{2}.
```

With $`u=\sqrt{c/k}`$ and $`q\le\sqrt k`$, this yields $`D/(kc)\ge 1-(u+u^2)/2`$.

We also have a bound effective for larger sets. The vector $`A_H\mathbf 1_P`$ has support of size at most $`D`$, sum $`kc`$, and squared norm at most $`k^2c^2/v+\theta^2(c-c^2/v)`$ by (5). Cauchy–Schwarz gives

```math
\frac{kc}{D}
\le \frac{\theta^2}{k}+\frac{k^2-\theta^2}{v}u^2
\le \frac{21}{8}+\frac65 u^2 .
```

Here $`\varphi^2<21/8`$ and $`v/k^2\ge1-(q-1)/k\ge5/6`$ by (1).

For $`u\ge3/4`$, the ratio $`(1+4u^2)/(21/8+6u^2/5)`$ is increasing and starts at $`65/66>M`$. For $`0\le u\le3/4`$ use the line bound instead, giving the factor

```math
(1+4u^2)\left(1-\frac{u+u^2}{2}\right)
=1-\frac u2+u^2\left(\frac72-2u-2u^2\right).
```

Up to $`u=1/2`$ this is at least $`1-u/2+2u^2\ge M`$. On $`[1/2,3/4]`$ the polynomial is concave and exceeds one at both endpoints. This proves (6).

## 4. What an infinite extension would require

Suppose $`G`$ is infinite and write $`A`$ for its adjacency operator on $`\ell^2(V(G))`$. Define

```math
\ell=\frac{\theta}{k-\theta},\qquad \rho=v\ell.
```

We have $`\theta\lt k/2`$ since $`\theta\le\varphi\sqrt k`$ and $`k\ge12`$. In particular $`\rho\lt v`$.

**Adjacency bound.** We claim $`\|A\|\le\rho`$. For a real finitely supported function $`f`$ let $`f_x`$ be its restriction to the link at $`x`$. Each edge lies in $`k`$ links. Projecting each $`f_x`$ onto constants and their orthogonal complement gives

```math
\begin{aligned}
k\langle Af,f\rangle
&=\sum_x\langle A_{H_x}f_x,f_x\rangle\\ &\le\theta v\|f\|^2+\frac{k-\theta}{v}\|Af\|^2.
\end{aligned}
```

Indeed, the sum of $`f_x`$ is $`(Af)(x)`$ and $`\sum_x\|f_x\|^2=v\|f\|^2`$. By density and the spectral theorem, every spectral value $`t`$ satisfies $`(t-\rho)(t-v)\ge0`$. Since $`\|A\|\le v`$, the only possible spectral point above $`\rho`$ is the isolated point $`v`$. It would be an eigenvalue. The identity

```math
\langle(v\,\mathrm{Id}-A)f,f\rangle
=\sum_{\{x,y\}\in E(G)} |f(x)-f(y)|^2
```

would make such an eigenfunction constant, impossible on this infinite connected graph. Finally $`|\langle Af,f\rangle|\le\langle A|f|,|f|\rangle`$, proving the norm bound.

**Radial test.** Use $`s>\sqrt L>1`$ and $`f(x)=s^{-i}`$ on $`S_i`$. By (4) it belongs to $`\ell^2`$. Write $`\mathbb E`$ for averaging over vertices with weights $`f(x)^2/\|f\|^2`$. At $`x\in S_i`$, denote the numbers of neighbors in the preceding, same and following layers by $`c,a,b`$, respectively, with $`c=0`$ at $`o`$. Put $`U=a+c=v-b`$. In the link at $`x`$ there is no edge from a predecessor to a successor. Apply (6) to the predecessor set there to obtain

```math
Mkc\le U+\frac4k Uc.\qquad (7)
```

Counting each outward edge at both ends gives $`\mathbb E c=s^{-2}\mathbb E b`$. The ratio

```math
Z=\frac{Af}{f}=U+(s-1)c+b/s
```

satisfies $`\mathbb E Z\le\rho`$ and $`\mathbb E Z^2\le\rho^2`$. Since $`\mathbb E Z=v-(1-1/s)^2\mathbb E b`$,

```math
\mathbb E b\ge\frac{v-\rho}{(1-1/s)^2}.\qquad (8)
```

Also $`4(s-1)Uc\le Z^2`$ by the arithmetic-geometric mean inequality. Averaging (7) and using $`\mathbb E U=\mathbb E Z-(2/s-1/s^2)\mathbb E b`$ gives

```math
\frac{Mk+2s-1}{s^2}\mathbb E b\le\rho+\frac{\rho^2}{k(s-1)}.
```

Substitute (8) and divide by $`v`$ to get

```math
(Mk+2s-1)(1-\ell)
\le \ell(s-1)^2+\frac{\ell^2 v}{k}(s-1).
```

The scalar inequality persists at $`s=\sqrt L`$ by continuity. This passage to the limit uses only the scalar inequality. After rearrangement it reads

```math
M\le
\ell\left(M+\frac{s^2}{k}\right)
+\left(\frac{\ell^2v}{k}-2\right)\frac{s-1}{k}
-\frac1k,\qquad
s=\sqrt{\frac{(q-1)(k-q)}{2}}.\qquad (9)
```

## 5. The numerical contradiction

We bound the right side of (9) uniformly for $`q\ge3`$ and $`k\ge k_0=q(q+1)`$. For fixed $`q`$, each of

```math
\ell,\qquad \ell s^2/k,\qquad \ell^2 v/k,\qquad (s-1)/k
```

is nonincreasing in $`k`$ on this interval. Here are details.

* Equation (5) gives $`k=\theta^2-(q-2)\theta+1`$ and $`\theta_0=\varphi q-1`$ at $`k=k_0`$. The ratio $`\theta^2/k`$ decreases since $`(q-2)\theta>2`$. Thus $`\theta/k`$, $`\ell`$, and $`\sqrt{k}\,\ell=(\theta/\sqrt{k})/(1-\theta/k)`$ all decrease. The factor $`(1-q/k)/\sqrt k`$ is nonincreasing for $`k\ge3q`$, giving the second assertion.
* By (5), $`v=(k-\theta)(k-\eta)`$. Hence $`\ell^2 v/k=(\theta^2/k)(1-\eta/k)/(1-\theta/k)`$. For $`t=-\eta>1`$, $`k=t^2+(q-2)t+1`$ and $`t/k`$ decreases, proving the third assertion.
* Differentiating $`(s-1)/k`$ shows its derivative is nonpositive if $`s(1-q/(k-q))\ge2`$. This holds already at $`k_0`$, where the left side is $`(q-1)\sqrt{(q-1)/2}`$, and it increases thereafter.

At $`k_0`$ we have $`s_0=q\sqrt{(q-1)/2}`$ and

```math
\ell_0=\frac{\varphi}{q}
\left(1-\frac{1}{q^2-(\varphi-1)q+1}\right)
\le\frac{\varphi q}{q^2+1}.
```

As $`v_0/k_0=q^2+1+1/k_0`$, it follows that $`\ell^2 v/k\le\varphi^2`$. For the first term in (9) we get

```math
\begin{aligned}
\ell\left(M+\frac{s^2}{k}\right)
&\le\frac{\varphi q}{q^2+1}\left(\frac{31}{32}+\frac{q(q-1)}{2(q+1)}\right)\\ &=\frac{\varphi}{2}\left(1+\frac{(q-1)/(q+1)-q/16}{q^2+1}\right)
\le \frac{33\varphi}{64}.
\end{aligned}
```

The last inequality is $`(q+1)^3-32(q-1)=(q-3)(q^2+6q-11)\ge0`$.

Finally $`(s_0-1)/k_0\le21/100`$, since

```math
(100+21k_0)^2-10000s_0^2
=q^2(441q^2-4118q+9641)+4200q+10000>0
```

by the negative discriminant of the quadratic in parentheses. Using $`\varphi<81/50`$ and $`\varphi^2-2=\varphi-1`$ in (9) now gives

```math
\frac{31}{32}
\le\frac{33}{64}\frac{81}{50}+\frac{31}{50}\frac{21}{100}
=\frac{77241}{80000}<\frac{31}{32}.
```

This contradiction rules out an infinite extension and proves the theorem.
