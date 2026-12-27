# Characters that vanish along an ideal at every point

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3566](https://github.com/1337isnot1337/solved-conjectures/issues/3566)

## 1. The question

All ideals $`\mathcal I`$ on $`\mathbb N`$ contain the finite sets and are proper, that is, $`\mathbb N\notin\mathcal I`$. We write $`\mathbb T=\mathbb R/\mathbb Z`$ and $`\|t\|`$ for the distance of $`t\in\mathbb T`$ from $`0`$. Let $`G`$ be a compact Hausdorff abelian group with group $`\widehat G`$ of continuous characters $`G\to\mathbb T`$, written additively. For a sequence $`u=(u_n)`$ in $`\widehat G`$ let

```math
s^{\mathcal I}_u(G)=\{x\in G:\ \{n:\|u_n(x)\|\ge\varepsilon\}\in\mathcal I\ \text{ for every }\varepsilon>0\}.
```

If $`\{n:u_n\ne0\}\in\mathcal I`$, then clearly $`s^{\mathcal I}_u(G)=G`$. [Zhong, Tang and Zhao, Question 4.3](https://arxiv.org/pdf/2612.37061#page=11), ask whether the converse holds for every analytic P-ideal $`\mathcal I`$, every $`G`$ and every $`u`$. They prove it for the ideal of sets of asymptotic density zero.

**Theorem 1.** There is an analytic P-ideal $`\mathcal I`$, described in Section 2, such that every infinite compact abelian group $`G`$ has a sequence $`u`$ of nonzero characters with $`s^{\mathcal I}_u(G)=G`$.

So the answer is no for every infinite $`G`$. For finite $`G`$ the converse holds for every ideal. In that case $`\widehat G`$ is finite, $`\|u_n(x)\|\ge1/|G|`$ whenever $`u_n(x)\ne0`$, and $`\{n:u_n\ne0\}`$ is the union of the finitely many sets $`\{n:u_n(x)\ne0\}`$ with $`x\in G`$.

A *submeasure* is a function $`\varphi:\mathcal P(\mathbb N)\to[0,\infty)`$ with $`\varphi(\varnothing)=0`$ and $`\varphi(A)\le\varphi(A\cup B)\le\varphi(A)+\varphi(B)`$. It is *lower semicontinuous* if $`\varphi(A)=\lim_n\varphi(A\cap[1,n])`$ for all $`A`$. Put $`\mathrm{Exh}(\varphi)=\{A:\lim_n\varphi(A\setminus[1,n])=0\}`$. [Solecki](https://doi.org/10.1016/S0168-0072(98)00051-7) proved that the analytic P-ideals are exactly the ideals $`\mathrm{Exh}(\varphi)`$ with $`\varphi`$ lower semicontinuous. Call $`\varphi`$ *non-pathological* if for every finite set $`A`$ the number $`\varphi(A)`$ is the supremum of $`\mu(A)`$ over all measures $`\mu`$ on $`\mathbb N`$ with $`\mu\le\varphi`$.

**Theorem 2.** Let $`\varphi`$ be a non-pathological lower semicontinuous submeasure and $`\mathcal I=\mathrm{Exh}(\varphi)`$. Then for every compact abelian group $`G`$ and every sequence $`u`$ in $`\widehat G`$ we have $`s^{\mathcal I}_u(G)=G`$ if and only if $`\{n:u_n\ne0\}\in\mathcal I`$.

This covers the ideal of density zero, for which one may take $`\varphi(A)=\sup_n|A\cap[1,n]|/n`$, and the ideals of all $`A`$ with $`\sum_{n\in A}a_n\lt\infty`$ for fixed $`a_n\ge0`$ with infinite sum, for which one may take $`\varphi(A)=\min(1,\sum_{n\in A}a_n)`$. If $`A`$ is finite and $`s=\sum_{n\in A}a_n`$, then the measure $`B\mapsto\sum_{n\in A\cap B}a_n/\max(1,s)`$ is at most $`\varphi`$ and takes the value $`\varphi(A)`$ on $`A`$. The submeasure in Section 2 is pathological by Theorem 2.

## 2. The ideal

Let $`V_1,V_2,\ldots`$ be disjoint sets with $`|V_k|=2^k`$, and let $`E_k`$ be the set of all pairs $`\{v,w\}`$ of different elements of $`V_k`$. We enumerate $`E_1\cup E_2\cup\cdots`$ block after block and so identify it with $`\mathbb N`$. A set $`A\subseteq\mathbb N`$ is then a sequence of graphs $`A\cap E_k`$ on the vertex sets $`V_k`$. Let $`\chi(A\cap E_k)`$ be the chromatic number of this graph, which is $`1`$ if the graph has no edges. Define

```math
\varphi(A)=\sup_{k\ge1}\frac{\log_2\chi(A\cap E_k)}k,\qquad
\mathcal I=\mathrm{Exh}(\varphi)=\Bigl\{A:\ \lim_{k\to\infty}\frac{\log_2\chi(A\cap E_k)}k=0\Bigr\}.
```

The two descriptions of $`\mathcal I`$ agree because every $`\mathbb N\setminus[1,n]`$ contains all but finitely many of the blocks $`E_k`$, and because $`A\setminus[1,n]`$ misses any given block for large $`n`$.

**Lemma 3.** The function $`\varphi`$ is a lower semicontinuous submeasure with values in $`[0,1]`$, and $`\mathcal I`$ is an analytic P-ideal that contains the finite sets and does not contain $`\mathbb N`$.

*Proof.* A graph on $`2^k`$ vertices has chromatic number at most $`2^k`$, so $`\varphi\le1`$. Clearly $`\varphi(\varnothing)=0`$ and $`\varphi`$ is monotone. If two graphs on the same vertex set have proper colourings $`c`$ and $`c'`$, then $`(c,c')`$ is a proper colouring of their union. Hence $`\chi(B\cup B')\le\chi(B)\chi(B')`$, and $`\varphi`$ is subadditive. It is lower semicontinuous because $`\chi(A\cap E_k)`$ depends only on the finite set $`A\cap E_k`$. By Solecki's theorem $`\mathcal I`$ is an analytic P-ideal. It contains the finite sets by definition. The complete graph $`E_k`$ has chromatic number $`2^k`$, so $`\mathbb N\notin\mathcal I`$. ∎

## 3. Proof of Theorem 1

Let $`G`$ be an infinite compact abelian group. Then $`\widehat G`$ is infinite. For each $`k`$ choose an injective map $`f_k:V_k\to\widehat G`$ and a linear order on $`V_k`$, and for $`e=\{v,w\}\in E_k`$ with $`v\lt w`$ let

```math
u_e=f_k(v)-f_k(w).
```

These characters are all different from $`0`$.

Let $`x\in G`$ and $`\varepsilon>0`$. Choose an integer $`m\ge1/\varepsilon`$ and divide $`\mathbb T`$ into $`m`$ half-open arcs of length $`1/m`$. Colour each $`v\in V_k`$ by the arc that contains $`f_k(v)(x)`$. If $`v`$ and $`w`$ have the same colour, then $`\|u_{\{v,w\}}(x)\|\lt1/m\le\varepsilon`$. So this is a proper colouring with $`m`$ colours of the graph

```math
\{e\in E_k:\|u_e(x)\|\ge\varepsilon\}.
```

Its chromatic number is at most $`m`$ for every $`k`$, and $`\log_2(m)/k\to0`$. Hence $`\{e:\|u_e(x)\|\ge\varepsilon\}\in\mathcal I`$. This holds for all $`x`$ and $`\varepsilon`$, so $`s^{\mathcal I}_u(G)=G`$, while $`\{e:u_e\ne0\}=\mathbb N\notin\mathcal I`$. ∎

For the circle we may take $`V_k=\{1,\ldots,2^k\}`$ and $`f_k(v)=v`$. Then $`u_{\{v,w\}}`$ is multiplication by the integer $`v-w`$.

## 4. Proof of Theorem 2

One direction is clear. For the other, let $`S=\{n:u_n\ne0\}`$ and suppose that $`S\notin\mathcal I`$. We find $`x\in G`$ outside $`s^{\mathcal I}_u(G)`$.

The numbers $`\varphi(S\setminus[1,n])`$ decrease to a positive limit. Let $`\delta>0`$ be smaller than this limit. By lower semicontinuity there are finite sets $`B_1,B_2,\ldots\subseteq S`$ with $`\varphi(B_j)>\delta`$ and $`\max B_j\lt\min B_{j+1}`$. As $`\varphi`$ is non-pathological, there are measures $`\mu_j\le\varphi`$ with $`\mu_j(B_j)>\delta`$.

Let $`\lambda`$ be the Haar measure on $`G`$ with $`\lambda(G)=1`$, and let $`F_n=\{x\in G:\|u_n(x)\|\ge1/4\}`$. If $`n\in S`$, then $`u_n(G)`$ is a nontrivial closed subgroup of $`\mathbb T`$, and $`u_n`$ maps $`\lambda`$ to its Haar measure. If $`u_n(G)=\mathbb T`$, then $`\lambda(F_n)=1/2`$. If $`u_n(G)`$ is cyclic of order $`m\ge2`$, then $`\lambda(F_n)`$ is $`1/m`$ times the number of integers in $`[m/4,3m/4]`$, which is at least $`\lfloor m/2\rfloor/m\ge1/3`$. So $`\lambda(F_n)\ge1/3`$ for all $`n\in S`$.

Put

```math
g_j(x)=\frac{\mu_j(\{n\in B_j:x\in F_n\})}{\mu_j(B_j)}\in[0,1].
```

Then $`\int g_j\,d\lambda\ge1/3`$. The set $`X_j=\{x:g_j(x)\ge1/6\}`$ satisfies $`1/3\le\lambda(X_j)+\frac16(1-\lambda(X_j))`$, so $`\lambda(X_j)\ge1/5`$. The set of all $`x`$ that belong to infinitely many $`X_j`$ has measure at least $`1/5`$. Choose such an $`x`$. For every $`N`$ there is $`j`$ with $`x\in X_j`$ and $`\min B_j>N`$, and therefore

```math
\varphi(\{n:\|u_n(x)\|\ge\tfrac14\}\setminus[1,N])\ \ge\ \mu_j(\{n\in B_j:x\in F_n\})\ \ge\ \tfrac16\mu_j(B_j)\ >\ \tfrac\delta6 .
```

So $`\{n:\|u_n(x)\|\ge\frac14\}\notin\mathcal I`$ and $`x\notin s^{\mathcal I}_u(G)`$. ∎

## 5. Remarks

**Relation to earlier work.** [Filipów, Kwela, Leonetti and Tryba, Question 2.19](https://arxiv.org/pdf/2607.12192#page=8), ask for which ideals the converse holds on the circle. They prove it for a class of ideals defined through the Katětov order and show in Remark 2.20 that it fails for the ideal on the nonzero integers generated by the sets $`\{n:\|nx\|\ge\varepsilon\}`$. That ideal is an $`F_\sigma`$ set. The question of Zhong, Tang and Zhao concerns analytic P-ideals and all compact abelian groups.

**What the argument uses.** Section 3 only needs that $`\mathcal I`$ contains every $`A\subseteq\bigcup E_k`$ for which the numbers $`\chi(A\cap E_k)`$ are bounded. So the converse fails for every infinite $`G`$ and for every proper ideal with this property. The same colouring argument on one countably infinite vertex set $`V\subseteq\widehat G`$ applies to the ideal $`\mathcal G_{fc}`$ of all graphs on $`V`$ with finite chromatic number, a known $`F_\sigma`$ ideal studied by [Hrušák, Meza-Alcántara and Minami](https://www.matmor.unam.mx/~michael/reprints_files/hrusak-meza-minami.pdf). It is not a P-ideal.

**Question 3.15 of the same paper** asks whether every characterized subgroup $`\{x\in G:u_n(x)\to0\}`$ is of the form $`s^{\mathcal I}_v(G)`$ for every analytic P-ideal $`\mathcal I`$. The answer is yes, by the argument that Filipów, Kwela, Leonetti and Tryba gave for the circle and all meager ideals ([Corollary 2.7](https://arxiv.org/pdf/2607.12192#page=6)). There are consecutive intervals $`I_1,I_2,\ldots`$ of $`\mathbb N`$ such that no union of infinitely many of them is in $`\mathcal I`$. For $`n\in I_k`$ put $`v_n=u_k`$. We claim nothing new here.
