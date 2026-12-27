# The linear removal threshold takes infinitely many values for every chromatic number at least four

## Statement

Let $`\delta_{\text{lin-rem}}(H)`$ be the linear removal threshold of a graph $`H`$. Fox and Wigderson ([*Minimum degree and the graph removal lemma*, Question 4.10](https://arxiv.org/pdf/2105.09194#page=16)) ask:

> Is it the case that for each r ≥ 3, there exists a finite set Δ_r ⊂ [0, 1] such that δ_poly-rem(H) ∈ Δ_r for every graph H with χ(H) = r? What if we replace δ_poly-rem(H) by δ_lin-rem(H), by δ_pop-edge(H), or by δ_hom(H)?

Gishboliner, Jin and Sudakov ([Theorem 1.3](https://arxiv.org/pdf/2301.13789#page=2)) showed that $`\delta_{\text{lin-rem}}`$ takes exactly three values on 3-chromatic graphs. For chromatic number at least four its determination is [Problem 5.6 in the survey of Huang and Liu](https://arxiv.org/pdf/2610.39759#page=19). We show that the answer for $`\delta_{\text{lin-rem}}`$ is no for every $`r\ge4`$. Write $`\lambda_r=\frac{2r-5}{2r-3}`$.

**Theorem 1.** For every $`r\ge4`$ there are $`r`$-chromatic graphs $`H_2,H_3,\dots`$ such that $`\delta_{\text{lin-rem}}(H_i)>\lambda_r`$ for all $`i`$ and $`\delta_{\text{lin-rem}}(H_i)\to\lambda_r`$. In particular $`\delta_{\text{lin-rem}}`$ takes infinitely many values on $`r`$-chromatic graphs.

Each $`H_i`$ has a critical edge, that is, an edge whose deletion lowers the chromatic number.

Gishboliner, Jin and Sudakov also ask ([Section 6](https://arxiv.org/pdf/2301.13789#page=12)) whether $`\delta_{\text{poly-rem}}`$ and $`\delta_{\text{lin-rem}}`$ are monotone, “in the sense that they do not increase when passing to a subgraph”. For $`\delta_{\text{lin-rem}}`$ the answer is no.

**Theorem 9.** For every $`r\ge4`$ there are $`r`$-chromatic graphs $`H'\subset H`$ with $`\delta_{\text{lin-rem}}(H')>\lambda_r\ge\delta_{\text{lin-rem}}(H)`$.

## Definitions and results used

Graphs are finite and simple. Copies of a graph are labelled and need not be induced. $`A\to B`$ means that there is a homomorphism from $`A`$ to $`B`$. $`A\vee B`$ is the join. $`A[s]`$ is the blow-up in which every vertex becomes an independent set of size $`s`$. In the product $`A\times K_3`$ the vertices are the pairs $`(v,c)`$ with $`v\in V(A)`$ and $`c\in\{1,2,3\}`$, and $`(v,c)\sim(v',c')`$ if $`v\sim v'`$ and $`c\ne c'`$.

**Removal threshold** ([Definition 1.4](https://arxiv.org/pdf/2105.09194#page=3)). Let $`h=|V(H)|`$. Write $`\delta(\varepsilon,H;\gamma)`$ for the largest $`\delta`$ such that every $`n`$-vertex graph with minimum degree at least $`\gamma n`$ and at most $`\delta n^h`$ copies of $`H`$ can be made $`H`$-free by deleting at most $`\varepsilon n^2`$ edges. Then $`\delta_{\text{lin-rem}}(H)`$ is the infimum of the $`\gamma\in[0,1]`$ for which some $`\mu>0`$ has $`\delta(\varepsilon,H;\gamma)\ge\mu\varepsilon`$ for all $`\varepsilon\in(0,1)`$.

**Theorem A** (Fox and Wigderson, [Lemma 2.3](https://arxiv.org/pdf/2105.09194#page=4)). Let $`r\ge3`$ and $`\alpha>0`$. If $`G`$ has $`n`$ vertices and minimum degree at least $`(\lambda_r+\alpha)n`$, then every $`K_r`$ in $`G`$ contains an edge that lies in at least $`c_r\alpha n^{r-2}`$ copies of $`K_r`$, where $`c_r>0`$ depends only on $`r`$.

**Theorem B** (Goddard and Lyle, [*Dense graphs with small clique number*](https://doi.org/10.1002/jgt.20505)). Every $`K_r`$-free graph on $`n`$ vertices with minimum degree greater than $`\lambda_rn`$ is homomorphic to $`K_{r-3}\vee T`$ for some triangle-free graph $`T`$.

**Theorem C** (Łuczak, [*On the structure of triangle-free graphs of large minimum degree*](https://doi.org/10.1007/s00493-006-0028-8)). For every $`\beta>0`$ there is $`M(\beta)`$ such that every triangle-free graph on $`n`$ vertices with minimum degree at least $`(\frac13+\beta)n`$ is homomorphic to a triangle-free graph with at most $`M(\beta)`$ vertices.

**Lemma D** (supersaturation, [Gishboliner, Jin and Sudakov, Lemma 2.1](https://arxiv.org/pdf/2301.13789#page=2)). Let $`s_1,\dots,s_k\ge1`$ and $`\rho>0`$. There is $`c>0`$ such that the following holds. If $`G`$ has $`n`$ vertices, $`V_1,\dots,V_k\subseteq V(G)`$, and $`G`$ contains at least $`\rho n^k`$ copies of $`K_k`$ whose $`i`$-th vertex is in $`V_i`$, then $`G`$ contains at least $`cn^{s_1+\dots+s_k}`$ copies of the complete $`k`$-partite graph with parts $`S_i\subseteq V_i`$ of size $`s_i`$.

## 1. The Vega graphs

Let $`i\ge2`$. The graph $`\Upsilon_i`$ has the $`3i-1`$ vertices $`1,\dots,3i-1`$ and eight further vertices $`x,y,a,b,c,u,v,w`$. Its edges are as follows.

- The *Andrásfai part* $`\Gamma_i`$: we have $`j\sim j+d`$ modulo $`3i-1`$ for $`i\le d\le2i-1`$.
- The edge $`xy`$, the edges from $`x`$ to $`a,b,c`$ and the edges from $`y`$ to $`u,v,w`$.
- The six-cycle $`a\,v\,c\,u\,b\,w`$.
- With $`B_1=\{1,\dots,i\}`$, $`B_2=\{i+1,\dots,2i\}`$, $`B_3=\{2i+1,\dots,3i-1\}`$: all edges from $`\{a,u\}`$ to $`B_1`$, from $`\{b,v\}`$ to $`B_2`$ and from $`\{c,w\}`$ to $`B_3`$.

These are graphs from the work of Brandt and Thomassé on dense triangle-free graphs. We only use the following facts and prove them here.

**Lemma 2.** The graph $`\Upsilon_i`$ is triangle-free. Any two different nonadjacent vertices have a common neighbour. Different vertices have different neighbourhoods. It is connected and contains a five-cycle.

*Proof.* In $`\Gamma_i`$ the neighbourhood of $`j`$ is the interval $`j+i,\dots,j+2i-1`$ of $`i`$ consecutive residues. Differences inside such an interval are at most $`i-1`$ in absolute value, so an interval of $`i`$ consecutive residues is independent, and $`\Gamma_i`$ is triangle-free. A triangle with exactly one vertex outside $`\Gamma_i`$ would need an edge inside some $`B_k`$. A triangle with exactly two vertices outside $`\Gamma_i`$ would need two adjacent vertices of the six-cycle that are joined to the same $`B_k`$. But the vertices joined to the same $`B_k`$ are $`a,u`$ or $`b,v`$ or $`c,w`$, which are opposite on the cycle. Among the eight further vertices there is no triangle, because $`\{a,b,c\}`$ and $`\{u,v,w\}`$ are independent and $`x,y`$ have no common neighbour.

*Common neighbours.* If $`j,j'`$ are nonadjacent in $`\Gamma_i`$, then after exchanging them $`j'=j+d`$ with $`1\le d\le i-1`$, and their neighbourhoods share $`i-d`$ vertices. For a vertex of the six-cycle and a nonadjacent $`j`$, a neighbour on the cycle works: $`a`$ is adjacent to $`v,w`$, which are joined to $`B_2,B_3`$, and the vertex $`u`$ is adjacent to $`b,c`$. The vertices $`b`$ and $`v`$ are adjacent to $`u,w`$ and to $`a,c`$, which are joined to $`B_1,B_3`$. The vertices $`c`$ and $`w`$ are adjacent to $`u,v`$ and to $`a,b`$, which are joined to $`B_1,B_2`$. For $`x`$ and $`j`$ one of $`a,b,c`$ works, and for $`y`$ and $`j`$ one of $`u,v,w`$. Opposite vertices of the cycle share a nonempty set $`B_k`$. The vertices $`a,b,c`$ share $`x`$, and $`u,v,w`$ share $`y`$. The pairs $`xu,xv,xw`$ have the common neighbours $`b,a,a`$, and the pairs $`ya,yb,yc`$ have $`v,u,u`$.

*Neighbourhoods.* Different vertices of $`\Gamma_i`$ have different neighbourhoods in $`\Gamma_i`$, and none of them is adjacent to $`x`$ or $`y`$. Each of the other eight vertices is adjacent to $`x`$ or $`y`$. Among these, only $`x`$ and $`y`$ have no neighbour in $`\Gamma_i`$, and $`x\sim y`$ gives $`N(x)\ne N(y)`$. The vertices $`a,b,c`$ are adjacent to $`x`$ and not to $`y`$, and their neighbours on the cycle are $`\{v,w\},\{u,w\},\{u,v\}`$. The vertices $`u,v,w`$ are adjacent to $`y`$ and not to $`x`$, and their neighbours on the cycle are $`\{b,c\},\{a,c\},\{a,b\}`$.

Two nonadjacent vertices have a common neighbour, so the graph is connected. The vertices $`a,v,c,u,1`$ form a five-cycle. $`\square`$

**Lemma 3.** Put $`D_i=27i-16`$. Give the vertices of $`\Upsilon_i`$ the following weights: $`1`$ for the vertices $`1`$ and $`2i`$, and $`3`$ for the other vertices of $`\Gamma_i`$; and

```math
\begin{array}{c|cccccccc}
\text{vertex}&x&y&a&b&c&u&v&w\\\hline
\text{weight}&0&2&3i-2&3i-2&3i-3&3i-1&3i-1&3i-2
\end{array}
```

Then the total weight is $`D_i`$ and every vertex, including $`x`$, has a neighbourhood of weight at least $`9i-5`$. Moreover $`t_i:=\frac{9i-5}{D_i}>\frac13`$.

*Proof.* The weights of $`B_1,B_2,B_3`$ are $`3i-2,3i-2,3i-3`$. The total is $`(9i-7)+2+(9i-7)+(9i-4)=27i-16`$. The neighbourhoods of the further vertices have the weights

- $`x`$: $`2+(9i-7)=9i-5`$, and $`y`$: $`0+(9i-4)=9i-4`$,
- $`a`$: $`0+(3i-1)+(3i-2)+(3i-2)=9i-5`$, and the same for $`b`$,
- $`c`$: $`0+2(3i-1)+(3i-3)=9i-5`$,
- $`u`$: $`2+(3i-2)+(3i-3)+(3i-2)=9i-5`$, and the same for $`v`$,
- $`w`$: $`2+2(3i-2)+(3i-3)=9i-5`$.

A vertex $`j`$ of $`\Gamma_i`$ has two neighbours on the six-cycle, with total weight $`6i-3`$ if $`j\in B_1\cup B_2`$ and $`6i-5`$ if $`j\in B_3`$. Its neighbourhood in $`\Gamma_i`$ is an interval of $`i`$ residues. The residues $`1`$ and $`2i`$ have the cyclic distance $`i`$, so the interval contains at most one of them and has weight at least $`3i-2`$. This gives $`9i-5`$ for $`j\in B_1\cup B_2`$. If $`j=2i+s`$ with $`1\le s\le i-1`$, the interval is $`s+1,\dots,s+i`$, which contains neither $`1`$ nor $`2i`$. Its weight is $`3i`$, and the sum is again $`9i-5`$. Finally $`3(9i-5)=D_i+1`$. $`\square`$

**Lemma 4.** Let $`F`$ be a graph without isolated vertices in which any two different nonadjacent vertices have a common neighbour and different vertices have different neighbourhoods. If $`F\times K_3\to Q`$ and $`Q`$ is triangle-free, then $`|V(Q)|\ge|V(F)|`$.

*Proof.* Let $`\psi`$ be the homomorphism. We claim that for all $`p,q\in V(F)`$

```math
p\sim q\iff\psi(p,1)\sim\psi(q,2).
```

If $`p\sim q`$, this is clear. If $`p\not\sim q`$, there is $`s`$ adjacent to both $`p`$ and $`q`$, also when $`p=q`$. Then $`(s,3)`$ is adjacent to $`(p,1)`$ and to $`(q,2)`$. So $`\psi(p,1)`$ and $`\psi(q,2)`$ have a common neighbour and are not adjacent, since $`Q`$ is triangle-free. This proves the claim. If $`\psi(p,1)=\psi(p',1)`$, the claim gives $`p`$ and $`p'`$ the same neighbourhood, so $`p=p'`$. So $`\psi(\cdot,1)`$ is injective. $`\square`$

## 2. A graph with a critical edge that remembers a 3-colourable graph

Let $`J`$ be a graph with a proper 3-colouring $`V(J)=C_1\cup C_2\cup C_3`$ such that any two of the classes are nonempty and induce a connected graph. Then every vertex of $`J`$ has a neighbour in each of the two other classes. Fix $`q\in C_1`$ and $`r\ge4`$. The graph $`H(J)`$ consists of $`J`$ and further vertices $`p,z_1,z_2,z_3`$ and a set $`Z`$ of $`r-4`$ vertices. The vertex $`z_k`$ is adjacent to $`V(J)\setminus C_k`$. The vertex $`p`$ is adjacent to $`q`$ and to $`C_2\cup C_3`$. The vertices of $`Z`$ are adjacent to each other and to all other vertices. There are no other edges.

**Lemma 5.**

- (a) $`\chi(H(J))=r`$ and $`\chi(H(J)-pq)=r-1`$.
- (b) If $`Q`$ is triangle-free and $`J\to Q`$, then $`H(J)\to K_{r-3}\vee Q`$.
- (c) If $`Q`$ is triangle-free, then every homomorphism $`H(J)\to K_{r-3}\vee Q`$ maps $`V(J)`$ into $`V(Q)`$.

*Proof.* Let $`H'=H(J)-Z`$. For (a) it is enough that $`\chi(H')=4`$ and $`\chi(H'-pq)=3`$. The colouring with colour classes $`C_1\cup\{z_1,p\}`$, $`C_2\cup\{z_2\}`$, $`C_3\cup\{z_3\}`$ is proper for $`H'-pq`$, and $`J`$ and $`z_1`$ contain a triangle. So $`\chi(H'-pq)=3`$ and $`\chi(H')\le4`$. Suppose that $`H'`$ has a proper 3-colouring. The vertex $`z_1`$ is adjacent to all of $`C_2\cup C_3`$, so only two colours appear there. As $`C_2\cup C_3`$ induces a connected graph, $`C_2`$ and $`C_3`$ are monochromatic with different colours. The same holds for the other pairs. So $`C_1,C_2,C_3`$ have three different colours, and $`p`$ has a neighbour in each of them, a contradiction.

For (b) map $`p,z_1,z_2,z_3`$ to one vertex of $`K_{r-3}`$ and $`Z`$ bijectively to the others.

(c) *Case $`r=4`$.* Let $`o`$ be the vertex of $`K_1`$, let $`U`$ be the set of vertices mapped to $`o`$, and $`S=U\cap V(J)`$. The set $`U`$ is independent, and $`H'-U`$ is triangle-free, because it is homomorphic to $`Q`$. If $`z_1,z_2,z_3\in U`$, then $`S=\varnothing`$, since every vertex of $`J`$ is adjacent to one of them. This is the assertion. Now suppose that some $`z_k\notin U`$, and let $`l,m`$ be the other two indices. No edge between $`C_l`$ and $`C_m`$ avoids $`S`$, because it would form a triangle with $`z_k`$ in $`H'-U`$. So every edge between $`C_l`$ and $`C_m`$ has exactly one end in the independent set $`S`$. As $`C_l\cup C_m`$ induces a connected graph, $`S`$ contains one of these two classes. Every vertex in the other two classes of $`J`$ has a neighbour in this class. So $`S`$ is equal to one of $`C_1,C_2,C_3`$.

- If $`S=C_1`$, then $`q\in U`$ and $`p\notin U`$. An edge between $`C_2`$ and $`C_3`$ forms a triangle with $`p`$ in $`H'-U`$, a contradiction.
- If $`S=C_2`$, then $`p\notin U`$, since $`p`$ is adjacent to $`C_2`$. The vertex $`q`$ has a neighbour $`q'\in C_3`$. Then $`p,q,q'`$ is a triangle in $`H'-U`$, a contradiction. The case $`S=C_3`$ is the same with $`q'\in C_2`$.

*Case $`r\ge5`$.* The images of the vertices of $`Z`$ are pairwise adjacent, and $`H'`$ is mapped into their common neighbourhood. Let $`k`$ be the number of vertices of $`Z`$ whose image is in $`Q`$. As $`Q`$ is triangle-free, $`k\le2`$. If $`k=1`$, the common neighbourhood induces the join of $`K_2`$ and an independent set. If $`k=2`$, it induces $`K_3`$. Both are 3-colourable, which contradicts $`\chi(H')=4`$. So $`k=0`$, the common neighbourhood induces $`K_1\vee Q`$, and the case $`r=4`$ applies to $`H'`$. $`\square`$

**Definition of $`H_i`$.** Let $`J_i=(\Upsilon_i\times K_3)[3]`$ with the 3-colouring given by the factor $`K_3`$. Two of its colour classes induce $`(\Upsilon_i\times K_2)[3]`$. This is connected, because $`\Upsilon_i`$ is connected and not bipartite. Let $`H_i=H(J_i)`$.

By Lemma 5 (a), $`\chi(H_i)=r`$ and $`pq`$ is a critical edge. By Lemma 5 (b), $`H_i\to K_{r-3}\vee\Upsilon_i`$.

## 3. The lower bound

**Proposition 6.** We have $`\delta_{\text{lin-rem}}(H_i)\ge\rho_i:=1-\dfrac{1}{\frac1{1-t_i}+r-3}>\lambda_r`$.

*Proof.* Since $`t_i>\frac13`$, we have $`\frac1{1-t_i}>\frac32`$ and $`\rho_i>1-\frac{2}{2r-3}=\lambda_r`$. Put $`\kappa=1-\rho_i`$ and $`\tau=\frac{\kappa}{1-t_i}`$. Then $`(r-3)\kappa+\tau=1`$.

Fix $`\gamma<\rho_i`$, and let $`\omega>0`$ be a small rational number with $`\rho_i\ge\gamma(1+\omega)`$. For suitable large $`n`$ let $`G`$ be the following blow-up of $`K_{r-3}\vee\Upsilon_i`$. Each vertex of $`K_{r-3}`$ becomes an independent set of size $`\kappa n`$. Each vertex $`v\ne x`$ of $`\Upsilon_i`$ with weight $`\theta_v`$ in Lemma 3 becomes an independent set of size $`\frac{\theta_v}{D_i}\tau n`$. The vertex $`x`$ becomes an independent set $`X`$ of size $`\omega n`$. So $`G`$ has $`N=(1+\omega)n`$ vertices. Every weight except that of $`x`$ is positive, so for small $`\omega`$ all these sets have size at least $`\omega n`$.

*Minimum degree.* A vertex in a set that comes from $`K_{r-3}`$ has at least $`n-\kappa n=\rho_in`$ neighbours. By Lemma 3 every other vertex, including those in $`X`$, has at least

```math
(r-3)\kappa n+t_i\tau n=(1-\tau)n+t_i\tau n=(1-(1-t_i)\tau)n=(1-\kappa)n=\rho_in
```

neighbours. So the minimum degree is at least $`\rho_in\ge\gamma N`$.

*Every copy of $`H_i`$ in $`G`$ has at least three vertices in $`X`$.* A copy of $`H_i`$ gives a homomorphism $`\varphi:H_i\to K_{r-3}\vee\Upsilon_i`$, and its vertices in $`X`$ are those mapped to $`x`$. By Lemma 5 (c), $`\varphi`$ maps $`J_i`$ into $`\Upsilon_i`$. The graph $`J_i=(\Upsilon_i\times K_3)[3]`$ contains three disjoint copies of $`\Upsilon_i\times K_3`$. If at most two vertices of $`J_i`$ are mapped to $`x`$, then one of these copies is mapped to $`\Upsilon_i-x`$. This contradicts Lemma 4 with $`F=\Upsilon_i`$, which satisfies the hypotheses by Lemma 2.

*Few copies.* So $`G`$ has at most $`C\omega^3N^h`$ copies of $`H_i`$, where $`h=|V(H_i)|`$ and $`C`$ depends only on $`H_i`$.

*Far from $`H_i`$-free.* The graph $`G`$ contains the blow-up $`B`$ of $`K_{r-3}\vee\Upsilon_i`$ in which every part has size $`\omega n`$. Since $`H_i\to K_{r-3}\vee\Upsilon_i`$, the graph $`B`$ contains at least $`c(\omega n)^h`$ copies of $`H_i`$ for large $`n`$, and each edge of $`B`$ lies in at most $`C'(\omega n)^{h-2}`$ of them. Here $`c,C'>0`$ depend only on $`H_i`$ and $`r`$. So at least $`\frac{c}{C'}\omega^2n^2`$ edges must be deleted to make $`G`$ $`H_i`$-free.

*Conclusion.* With $`\varepsilon=c''\omega^2`$ for a small constant $`c''>0`$ we get $`\delta(\varepsilon,H_i;\gamma)\le C\omega^3=C'''\varepsilon^{3/2}`$. This holds for all small rational $`\omega`$, so $`\delta(\varepsilon,H_i;\gamma)\ge\mu\varepsilon`$ fails for every $`\mu>0`$. Therefore $`\delta_{\text{lin-rem}}(H_i)\ge\gamma`$ for every $`\gamma<\rho_i`$. $`\square`$

## 4. The upper bound

**Lemma 7.** For every $`r\ge4`$ and $`\alpha>0`$ there is $`M`$ such that every $`K_r`$-free graph $`L`$ with minimum degree at least $`(\lambda_r+\alpha)|V(L)|`$ is homomorphic to $`K_{r-3}\vee Q`$ for a triangle-free graph $`Q`$ with at most $`M`$ vertices.

*Proof.* Let $`n=|V(L)|`$. Add edges to $`L`$ until it is a maximal $`K_r`$-free graph $`L^+`$ on the same vertex set. By Theorem B, $`V(L^+)`$ is the disjoint union of independent sets $`I_1,\dots,I_{r-3}`$, some of which may be empty, and a set $`T`$ inducing a triangle-free graph. The join of $`I_1,\dots,I_{r-3}`$ and $`L^+[T]`$ contains $`L^+`$ and is $`K_r`$-free, so it is equal to $`L^+`$ by maximality. Every vertex has at most $`\left(\frac2{2r-3}-\alpha\right)n`$ non-neighbours, itself included. So $`|I_k|\le\frac{2n}{2r-3}`$ for each $`k`$ and $`|T|\ge n-\frac{2(r-3)n}{2r-3}=\frac{3n}{2r-3}`$. A vertex of $`T`$ has all its non-neighbours in $`T`$. So its degree in $`L^+[T]`$ is at least $`|T|-\frac{2n}{2r-3}+\alpha n\ge\frac13|T|+\alpha|T|`$. By Theorem C, $`L^+[T]\to Q`$ with $`Q`$ triangle-free and $`|V(Q)|\le M(\alpha)`$. $`\square`$

**Proposition 8.** Let $`r\ge4`$ and $`\alpha>0`$, and let $`M`$ be the number from Lemma 7 for $`\alpha/2`$. Let $`H`$ be an $`r`$-chromatic graph without isolated vertices and with a critical edge. If $`H\not\to K_{r-3}\vee Q`$ for every triangle-free $`Q`$ with at most $`M`$ vertices, then $`\delta_{\text{lin-rem}}(H)\le\lambda_r+\alpha`$.

*Proof.* Let $`xy`$ be a critical edge and $`h=|V(H)|`$. In a proper $`(r-1)`$-colouring of $`H-xy`$ with classes $`D_1,\dots,D_{r-1}`$ the vertices $`x,y`$ are in the same class, say $`D_1`$. In the following, $`c`$ denotes positive constants that depend only on $`H`$ and $`\alpha`$.

Let $`\varepsilon\in(0,1)`$, and let $`G`$ be a graph with $`n`$ vertices and minimum degree at least $`(\lambda_r+\alpha)n`$ that cannot be made $`H`$-free by deleting at most $`\varepsilon n^2`$ edges. We show that $`G`$ contains at least $`c\varepsilon n^h`$ copies of $`H`$. For $`n`$ below a bound that depends only on $`H`$ and $`\alpha`$ this holds because $`G`$ contains a copy of $`H`$. So let $`n`$ be large. Let $`\mathcal H`$ be a maximal family of edge-disjoint copies of $`H`$ in $`G`$. Deleting all their edges makes $`G`$ $`H`$-free, so $`m:=|\mathcal H|\ge\varepsilon n^2/e(H)`$.

Let $`\kappa=c_r\alpha`$ with $`c_r`$ from Theorem A, and $`\eta=\frac{\alpha\kappa}{4(r-1)}`$. An edge is *heavy* if it lies in at least $`\kappa n^{r-2}`$ copies of $`K_r`$, and otherwise *light*. A vertex is *rich* if it lies in at least $`\eta n^{r-1}`$ copies of $`K_r`$. Let $`Y`$ be the set of rich vertices.

*(1) A rich vertex $`v`$ lies in at least $`cn^{h-1}`$ copies of $`H`$.* Its neighbourhood contains at least $`cn^{r-1}`$ copies of $`K_{r-1}`$. By Lemma D it contains at least $`cn^{h-1}`$ complete $`(r-1)`$-partite graphs with parts of the sizes $`|D_1|-1,|D_2|,\dots,|D_{r-1}|`$. Each of them together with $`v`$ in the role of $`x`$ gives a copy of $`H`$.

*(2) A heavy edge $`e=v_1v_2`$ lies in at least $`cn^{h-2}`$ copies of $`H`$.* The common neighbourhood $`A`$ of $`v_1`$ and $`v_2`$ contains at least $`cn^{r-2}`$ copies of $`K_{r-2}`$. Any $`r-2`$ vertices of $`G`$ have at least $`n-(r-2)\frac{2n}{2r-3}=\frac n{2r-3}`$ common neighbours. So there are at least $`cn^{r-1}`$ copies of $`K_{r-1}`$ with one vertex in $`V(G)\setminus\{v_1,v_2\}`$ and the other $`r-2`$ in $`A`$. By Lemma D there are at least $`cn^{h-2}`$ complete $`(r-1)`$-partite graphs with a first part of size $`|D_1|-2`$ in $`V(G)\setminus\{v_1,v_2\}`$ and further parts of sizes $`|D_2|,\dots,|D_{r-1}|`$ in $`A`$. (If $`|D_1|=2`$, omit the first part.) With $`v_1,v_2`$ in the roles of $`x,y`$ each of them gives a copy of $`H`$.

*(3) If $`|Y|\ge\frac\alpha4n`$,* then by (1) there are at least $`cn^h`$ copies of $`H`$. So let $`|Y|<\frac\alpha4n`$.

*(4) If at least $`m/3`$ members of $`\mathcal H`$ contain a rich vertex,* then $`|Y|\ge\frac m{3n}`$, because every vertex lies in at most $`n`$ edge-disjoint copies of a graph without isolated vertices. By (1) there are at least $`\frac1h\cdot\frac{m}{3n}\cdot cn^{h-1}\ge c\varepsilon n^h`$ copies of $`H`$.

*(5) If at least $`m/3`$ members of $`\mathcal H`$ contain a heavy edge,* then $`G`$ has at least $`m/3`$ heavy edges, since the members are edge-disjoint. By (2) there are at least $`\frac1{e(H)}\cdot\frac m3\cdot cn^{h-2}\ge c\varepsilon n^h`$ copies of $`H`$.

*(6) Otherwise* some member $`H^*`$ of $`\mathcal H`$ has only light edges and no rich vertex. Let $`L`$ be the graph on $`V(G)\setminus Y`$ formed by the light edges. By Theorem A every $`K_r`$ in $`G`$ has a heavy edge, so $`L`$ is $`K_r`$-free. Let $`v\notin Y`$. Every heavy edge at $`v`$ lies in at least $`\kappa n^{r-2}`$ copies of $`K_r`$, and each copy of $`K_r`$ containing $`v`$ has $`r-1`$ edges at $`v`$. So $`v`$ is on at most $`(r-1)\eta n/\kappa=\frac\alpha4n`$ heavy edges. Therefore $`L`$ has minimum degree at least $`(\lambda_r+\alpha)n-\frac\alpha4n-\frac\alpha4n=(\lambda_r+\frac\alpha2)n`$. By Lemma 7, $`L\to K_{r-3}\vee Q`$ with $`Q`$ triangle-free and $`|V(Q)|\le M`$. Since $`H^*\subseteq L`$, this contradicts the assumption on $`H`$. So this case does not occur.

This proves $`\delta(\varepsilon,H;\lambda_r+\alpha)\ge c\varepsilon`$ for all $`\varepsilon\in(0,1)`$. $`\square`$

## 5. Proof of Theorem 1

By Proposition 6, $`\delta_{\text{lin-rem}}(H_i)>\lambda_r`$ for every $`i\ge2`$. Let $`\alpha>0`$, and let $`M`$ be the number in Proposition 8. Let $`3i+7>M`$. Suppose that $`H_i\to K_{r-3}\vee Q`$ with $`Q`$ triangle-free and $`|V(Q)|\le M`$. By Lemma 5 (c), $`J_i\to Q`$, and so $`\Upsilon_i\times K_3\to Q`$. By Lemmas 2 and 4, $`|V(Q)|\ge|V(\Upsilon_i)|=3i+7>M`$, a contradiction. The graph $`H_i`$ has a critical edge and no isolated vertex. So Proposition 8 gives $`\delta_{\text{lin-rem}}(H_i)\le\lambda_r+\alpha`$ for all large $`i`$.

So $`\delta_{\text{lin-rem}}(H_i)\to\lambda_r`$, and no term is equal to $`\lambda_r`$. Hence infinitely many different values occur. $`\square`$

## 6. Proof of Theorem 9

Let $`H'=H_2`$ be the graph from Section 2 with the critical edge $`pq`$. Form $`H`$ from $`H'`$ by adding $`r-2`$ new vertices that are adjacent to each other, to $`p`$ and to $`q`$, and to nothing else. So the new vertices form a $`K_r`$ together with $`p`$ and $`q`$, and $`\chi(H)\ge r`$. In a proper $`(r-1)`$-colouring of $`H'-pq`$ the vertices $`p,q`$ have the same colour, because $`\chi(H')=r`$. The new vertices can receive the other $`r-2`$ colours. So $`\chi(H-pq)=r-1`$, $`\chi(H)=r`$ and $`pq`$ is a critical edge of $`H`$.

If $`Q`$ is triangle-free, then $`K_{r-3}\vee Q`$ is $`K_r`$-free. As $`H`$ contains $`K_r`$, there is no homomorphism $`H\to K_{r-3}\vee Q`$. So Proposition 8 applies to $`H`$ for every $`\alpha>0`$ and gives $`\delta_{\text{lin-rem}}(H)\le\lambda_r`$. By Proposition 6, $`\delta_{\text{lin-rem}}(H')\ge\rho_2>\lambda_r`$. $`\square`$

## Scope

- The theorem answers Question 4.10 for $`\delta_{\text{lin-rem}}`$ and every $`r\ge4`$. The case $`r=3`$, where there are three values, is due to Gishboliner, Jin and Sudakov. They also settled the question for $`\delta_{\text{poly-rem}}`$ and $`r=3`$. Nothing is claimed here about the other thresholds. In particular, whether $`\delta_{\text{poly-rem}}`$ is monotone stays open.
- The exact values $`\delta_{\text{lin-rem}}(H_i)`$ are not determined. Proposition 6 gives $`\delta_{\text{lin-rem}}(H_2)\ge\frac{38}{63}`$ for $`r=4`$, where $`\lambda_4=\frac35`$.

## Finite checks

[check_vega.py](check_vega.py) checks Lemmas 2 and 3 exactly for $`2\le i\le40`$. For $`i=2,3`$ and $`r=4`$ it uses a SAT solver to confirm that $`\Upsilon_i\times K_3`$ is not homomorphic to $`\Upsilon_i-x`$, that $`H(\Upsilon_i\times K_3)`$ is homomorphic to $`K_1\vee\Upsilon_i`$ but not to $`K_1\vee(\Upsilon_i-x)`$, and that its chromatic number is 4 and drops to 3 without the edge $`pq`$. These checks are not part of the proof.
