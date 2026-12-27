# Polynomial removal thresholds of 3-chromatic graphs are dense in [0, 1/3]

## 1. Statements

All graphs are finite and simple. The minimum degree of $`G`$ is written $`\delta(G)`$, and $`H\to F`$ means that there is a homomorphism from $`H`$ to $`F`$. A copy of $`H`$ in $`G`$ is an injective homomorphism $`H\to G`$.

For a graph $`H`$ with $`h`$ vertices, $`\varepsilon\in(0,1]`$ and $`\gamma\in[0,1]`$ let $`\delta(\varepsilon,H;\gamma)`$ be the largest $`\delta\in[0,1]`$ such that every $`n`$-vertex graph with minimum degree at least $`\gamma n`$ and with $`\varepsilon n^2`$ edge-disjoint copies of $`H`$ contains at least $`\delta n^h`$ copies of $`H`$. The *polynomial removal threshold* $`\delta_{\rm poly}(H)`$ is the infimum of all $`\gamma`$ for which there is $`\mu>0`$ with $`\delta(\varepsilon,H;\gamma)\ge\mu\varepsilon^{1/\mu}`$ for all $`\varepsilon\in(0,1]`$. This is the definition of Fox and Wigderson [FW], as stated in [GJS, Definition 1.1].

Gishboliner, Jin and Sudakov proved $`\delta_{\rm poly}(C_{2k+1})=\frac1{2k+1}`$ and asked in [GJS, Section 6]:

> Is there a graph $`H`$ with $`\frac15<\delta_{\rm poly}(H)<\frac13`$? Also, is it true that $`\delta_{\rm poly}(H)>\frac15`$ if $`H`$ is not homomorphic to $`C_5`$?

The first question, for 3-chromatic $`H`$, is repeated as Problem 5.5 of the survey [HL]: are there values other than $`\frac1{2k-1}`$, $`k\ge2`$?

For $`r\ge2`$ an *$`r`$-circular colouring* of $`H`$ is a map $`\theta:V(H)\to\mathbb R/\mathbb Z`$ such that $`\theta(u)`$ and $`\theta(v)`$ have circular distance at least $`1/r`$ for every edge $`uv`$. If $`H`$ has an edge, the *circular chromatic number* $`\chi_c(H)`$ is the least $`r\ge2`$ for which such a map exists; the minimum is attained by compactness. For coprime integers $`p\ge2q>0`$ let $`K_{p/q}`$ be the graph on $`\mathbb Z_p`$ in which $`x`$ and $`y`$ are adjacent when $`y-x\in\{q,q+1,\dots,p-q\}`$ modulo $`p`$. We use the following standard facts ([BH], [Z]): $`\chi(H)=\lceil\chi_c(H)\rceil`$, and $`H\to K_{p/q}`$ if and only if $`\chi_c(H)\le p/q`$. Note that $`K_{(2k+1)/k}=C_{2k+1}`$ and that $`\chi_c(H)>2`$ when $`H`$ is not bipartite.

**Theorem 1.** Every non-bipartite graph $`H`$ satisfies $`\delta_{\rm poly}(H)\ge1-\dfrac2{\chi_c(H)}`$.

**Theorem 2.** Let $`p,q`$ be coprime with $`2\lt p/q<3`$ and let $`c>0`$. There is an integer $`K`$ such that the following holds. If $`G`$ is an $`n`$-vertex graph with $`\delta(G)\ge(1-\frac{2q}p+c)n`$, and every subgraph of $`G`$ with at most $`K`$ vertices is homomorphic to $`K_{p/q}`$, then $`G`$ is homomorphic to $`K_{p/q}`$.

**Theorem 3.** Let $`p,q`$ be coprime with $`2\lt p/q<3`$ and let $`c>0`$. There is a graph $`H`$ with $`\chi(H)=3`$ and

```math
1-\frac{2q}p<\delta_{\rm poly}(H)\le1-\frac{2q}p+c .
```

**Corollary 4.** (a) The values $`\delta_{\rm poly}(H)`$ of 3-chromatic graphs $`H`$ are dense in $`[0,\frac13]`$. In particular there are infinitely many of them strictly between $`\frac15`$ and $`\frac13`$.

(b) If $`H`$ is not homomorphic to $`C_{2k+1}`$, where $`k\ge1`$, then $`\delta_{\rm poly}(H)>\frac1{2k+1}`$. In particular $`\delta_{\rm poly}(H)>\frac15`$ if $`H`$ is not homomorphic to $`C_5`$.

So both questions have the answer yes.

*Proof of Corollary 4.* (a) The numbers $`1-\frac{2q}p`$ with $`2\lt p/q<3`$ are exactly the rational numbers in $`(0,\frac13)`$. Theorem 3 gives a value of $`\delta_{\rm poly}`$ in $`(\rho,\rho+c]`$ for every such rational number $`\rho`$ and every $`c>0`$. (b) Such an $`H`$ is not bipartite, and $`\chi_c(H)>\frac{2k+1}k`$. Theorem 1 gives $`\delta_{\rm poly}(H)\ge1-\frac2{\chi_c(H)}>1-\frac{2k}{2k+1}`$. ∎

## 2. Theorem 3 follows from Theorems 1 and 2

Let $`\mathcal I_H`$ be the set of minimal graphs $`H'`$ with $`H\to H'`$, and let $`\delta_{\rm hom}(\mathcal I_H)`$ be its homomorphism threshold: the infimum of all $`\gamma`$ for which there is an $`\mathcal I_H`$-free graph $`F`$ such that every $`\mathcal I_H`$-free graph $`G`$ with $`\delta(G)\ge\gamma|V(G)|`$ is homomorphic to $`F`$. A graph $`G`$ is $`\mathcal I_H`$-free if and only if $`H\not\to G`$. We use two known results.

* By Theorem 1.4 of [GJS], $`\delta_{\rm poly}(H)\le\delta_{\rm hom}(\mathcal I_H)`$ for every graph $`H`$.
* Tardif [T]: the graphs $`K_{p/q}`$ with $`2\le p/q<4`$ are multiplicative. That is, if a categorical product $`A\times B`$ is homomorphic to $`K_{p/q}`$, then $`A`$ or $`B`$ is homomorphic to $`K_{p/q}`$. For odd cycles $`K_{(2k+1)/k}`$ this is due to Häggkvist, Hell, Miller and Neumann Lara [HHMN].

Let $`K`$ be the integer of Theorem 2 for $`p,q,c`$; we may take $`K\ge3`$. Let $`L_1,\dots,L_s`$ be all graphs, up to isomorphism, that have at most $`K`$ vertices and are not homomorphic to $`K_{p/q}`$. The triangle is one of them, because $`\chi_c(K_3)=3>p/q`$. Put $`H=L_1\times\dots\times L_s`$.

By multiplicativity $`H\not\to K_{p/q}`$. Hence $`\chi_c(H)>p/q>2`$, and Theorem 1 gives $`\delta_{\rm poly}(H)\ge1-\frac2{\chi_c(H)}>1-\frac{2q}p`$. The projections give $`H\to L_i`$ for every $`i`$. In particular $`H\to K_3`$, so $`\chi(H)=3`$.

Let $`G`$ be a graph with $`H\not\to G`$ and $`\delta(G)\ge(1-\frac{2q}p+c)|V(G)|`$. Then $`G`$ contains no $`L_i`$, since $`H\to L_i\subseteq G`$ is impossible. So every subgraph of $`G`$ with at most $`K`$ vertices is homomorphic to $`K_{p/q}`$, and Theorem 2 gives $`G\to K_{p/q}`$. The graph $`F=K_{p/q}`$ is $`\mathcal I_H`$-free, because $`H\not\to K_{p/q}`$. Hence $`\delta_{\rm hom}(\mathcal I_H)\le1-\frac{2q}p+c`$, and [GJS, Theorem 1.4] gives the upper bound. ∎

For the first question alone, the case $`p/q=\frac52`$ is enough. It gives values in $`(\frac15,\frac15+c]`$ for every $`c>0`$ and needs only the multiplicativity of $`C_5`$.

## 3. Proof of Theorem 1

Let $`H`$ be a non-bipartite graph with $`h`$ vertices and $`r=\chi_c(H)>2`$. For an $`r`$-circular colouring $`\theta`$ of $`H`$ let $`D_\theta`$ be the directed graph on $`V(H)`$ with an arc $`u\to v`$ whenever $`uv\in E(H)`$ and $`\theta(v)=\theta(u)+\frac1r`$.

**Lemma 5.** For every $`r`$-circular colouring $`\theta`$ of $`H`$ the directed graph $`D_\theta`$ has a directed cycle, and every directed cycle of $`D_\theta`$ has length at least 3.

*Proof.* The first part is well known ([Z]); here is the argument. Suppose that $`D_\theta`$ has no directed cycle. Let $`\ell(v)`$ be the length of a longest directed path ending at $`v`$, and put $`\theta'(v)=\theta(v)+t\ell(v)`$ with a small $`t>0`$. If $`u\to v`$ is an arc, then $`\ell(v)\ge\ell(u)+1`$, so the difference $`\theta'(v)-\theta'(u)`$ is $`\frac1r+t(\ell(v)-\ell(u))>\frac1r`$, and it is less than $`1-\frac1r`$ for small $`t`$ because $`\frac1r<1-\frac1r`$. An edge that is not an arc in either direction has ends at distance greater than $`\frac1r`$ under $`\theta`$, and this remains true for small $`t`$. So all edges have ends at distance greater than $`\frac1r`$ under $`\theta'`$. Then $`\theta'`$ is an $`r'`$-circular colouring for some $`r'\lt r`$ with $`r'\geq 2`$, which contradicts $`r=\chi_c(H)`$.

A directed cycle of length $`\ell`$ gives $`\frac\ell r\in\mathbb Z`$, so $`\ell\ge r>2`$. ∎

The *girth* of $`D_\theta`$ is the length of its shortest directed cycle. By Lemma 5 it lies between $`3`$ and $`h`$. Choose an $`r`$-circular colouring $`\theta`$ for which the girth is as large as possible, and let $`g`$ be this girth. Let $`\mathcal Z`$ be the set of directed cycles of length $`g`$ in $`D_\theta`$. For each $`Z\in\mathcal Z`$ write $`Z=(z_1\to z_2\to\dots\to z_g\to z_1)`$ with a fixed starting vertex, and fix an injective map $`\lambda_Z:V(H)\to\{1,\dots,h\}`$ with $`\lambda_Z(z_1)<\lambda_Z(z_2)<\dots<\lambda_Z(z_g)`$. Put $`k=|\mathcal Z|\ge1`$.

**Lemma 6** (Behrend, in the form used by Erdős, Frankl and Rödl and by Alon [A]). There is $`C=C(h)`$ such that for every $`m\ge2`$ there is a set $`X\subseteq\{1,\dots,m\}`$ with $`|X|\ge m\,e^{-C\sqrt{\log m}}`$ and the following property. If $`d_1,\dots,d_j`$ are positive integers with $`d=d_1+\dots+d_j\le h`$ and $`x_1,\dots,x_j,y\in X`$ satisfy $`d_1x_1+\dots+d_jx_j=dy`$, then $`x_1=\dots=x_j=y`$.

*Proof.* We may assume that $`m`$ is large, since $`X=\{1\}`$ works for bounded $`m`$ if $`C`$ is large. Let $`s=\lfloor\sqrt{\log m}\rfloor`$ and let $`b`$ be the largest integer with $`b^s\le m`$; then $`b\geq h`$ and $`b^s\ge m\,2^{-s}`$. Consider the integers $`1+\sum_{i\lt s}a_ib^i`$ with digits $`0\le a_i\lt b/h`$, where $`1`$ is added only to make them positive; they are at most $`m`$. There are at least $`(b/h)^s`$ of them, and $`\sum a_i^2`$ takes at most $`sb^2`$ values. So some value of $`\sum a_i^2`$ belongs to a set $`X`$ of at least $`(b/h)^s/(sb^2)`$ integers. Since $`\log b=O(\sqrt{\log m})`$, this is at least $`me^{-C\sqrt{\log m}}`$. In a relation $`\sum d_ix_i=dy`$ the added ones cancel, and no carries occur because $`d\le h`$. So the digit vector of $`y`$ is a weighted mean of the digit vectors of $`x_1,\dots,x_j`$, with positive weights. All these vectors lie on one sphere, and by strict convexity they are equal. ∎

**The graph $`J`$.** Let $`m`$ be a large integer, take $`X`$ from Lemma 6 and put $`M=(h+1)m`$. Let $`J`$ have the disjoint vertex classes $`J_v=\{1,\dots,M\}^{\mathcal Z}`$ for $`v\in V(H)`$. For every pair of vectors $`a\in\{1,\dots,m\}^{\mathcal Z}`$ and $`x\in X^{\mathcal Z}`$ we put into $`J`$ the copy $`H_{a,x}`$ of $`H`$ in which $`v`$ is represented by the vertex $`\big(a_Z+\lambda_Z(v)x_Z\big)_{Z\in\mathcal Z}`$ of $`J_v`$. There are no other edges. So all edges of $`J`$ lie between classes $`J_u,J_v`$ with $`uv\in E(H)`$.

(J1) *The $`(m|X|)^k`$ copies $`H_{a,x}`$ are pairwise edge-disjoint.* An edge of $`H_{a,x}`$ between $`y\in J_u`$ and $`y'\in J_v`$ satisfies $`y'_Z-y_Z=(\lambda_Z(v)-\lambda_Z(u))x_Z`$ for all $`Z`$. Since $`\lambda_Z(u)\ne\lambda_Z(v)`$, the edge determines $`x`$, and then $`a`$.

(J2) *For every $`Z=(z_1\to\dots\to z_g\to z_1)\in\mathcal Z`$ there are at most $`M^{gk-1}`$ tuples $`(y_1,\dots,y_g)`$ with $`y_i\in J_{z_i}`$ such that $`y_1y_2,\dots,y_{g-1}y_g,y_gy_1`$ are edges of $`J`$.* Look at the coordinate $`Z`$ and write $`\lambda=\lambda_Z`$. There are $`x_1,\dots,x_g\in X`$ with $`y_{i+1,Z}-y_{i,Z}=(\lambda(z_{i+1})-\lambda(z_i))x_i`$ for $`1\le i\lt g`$ and $`y_{g,Z}-y_{1,Z}=(\lambda(z_g)-\lambda(z_1))x_g`$. Hence

```math
\sum_{i=1}^{g-1}(\lambda(z_{i+1})-\lambda(z_i))\,x_i=(\lambda(z_g)-\lambda(z_1))\,x_g .
```

The coefficients on the left are positive integers with sum $`\lambda(z_g)-\lambda(z_1)\le h`$. By Lemma 6 all $`x_i`$ are equal. So the coordinates $`y_{1,Z},\dots,y_{g,Z}`$ are determined by $`y_{1,Z}`$ and $`x_1`$, which leaves at most $`M\cdot m\le M^2`$ possibilities. The other $`k-1`$ coordinates of the $`g`$ vertices have at most $`M^{g(k-1)}`$ possibilities. Together this is at most $`M^{gk-g+2}\le M^{gk-1}`$, because $`g\ge3`$.

**The graph $`G`$.** Fix $`\gamma<1-\frac2r`$. Choose $`\alpha\in(0,1)`$ and an integer $`N`$ with $`(1-\alpha)(1-\frac2r-\frac1N)>\gamma`$. These do not depend on $`m`$. Take pairwise disjoint sets $`B_t`$, $`t\in\mathbb Z_N`$, all of the same size $`\lceil|V(J)|(1-\alpha)/(\alpha N)\rceil`$, disjoint from $`V(J)`$. The graph $`G`$ has the vertex set $`V(J)\cup\bigcup_tB_t`$. We give every vertex a position in $`\mathbb R/\mathbb Z`$: the vertices of $`B_t`$ have position $`\frac tN`$, and the vertices of $`J_v`$ have position $`\theta(v)`$. The edges of $`G`$ are the edges of $`J`$ and all pairs of vertices that are not both in $`J`$ and whose positions have circular distance greater than $`\frac1r`$.

Let $`n=|V(G)|`$. The sets $`B_t`$ together have at least $`(1-\alpha)n`$ vertices. A closed arc of length $`\frac2r`$ contains at most $`\frac{2N}r+1`$ of the points $`\frac tN`$. So every vertex of $`G`$ is adjacent to all vertices of at least $`N(1-\frac2r)-1`$ of the sets $`B_t`$, and $`\delta(G)\ge(1-\alpha)(1-\frac2r-\frac1N)n\geq\gamma n`$.

**Copies of $`H`$ in $`G`$.** Let $`\psi:H\to G`$ be a copy of $`H`$, and let $`\theta_\psi(v)`$ be the position of $`\psi(v)`$. Any two adjacent vertices of $`G`$ have positions at distance at least $`\frac1r`$; for an edge of $`J`$ between $`J_u`$ and $`J_v`$ this holds because $`uv\in E(H)`$ and $`\theta`$ is an $`r`$-circular colouring. So $`\theta_\psi`$ is an $`r`$-circular colouring of $`H`$. By the choice of $`\theta`$, the directed graph $`D_{\theta_\psi}`$ has a directed cycle $`v_1\to\dots\to v_\ell\to v_1`$ with $`\ell\le g`$.

The ends of the edge $`\psi(v_i)\psi(v_{i+1})`$ have positions at distance exactly $`\frac1r`$, so this edge lies in $`J`$. Let $`\psi(v_i)\in J_{u_i}`$. Then $`u_iu_{i+1}\in E(H)`$ and $`\theta(u_{i+1})=\theta(u_i)+\frac1r`$, that is, $`u_i\to u_{i+1}`$ is an arc of $`D_\theta`$. So $`u_1\to\dots\to u_\ell\to u_1`$ is a closed directed walk of length $`\ell\le g`$ in $`D_\theta`$. Such a walk contains a directed cycle, and $`D_\theta`$ has no directed cycle shorter than $`g`$. Therefore $`\ell=g`$ and the walk is a directed cycle of length $`g`$, which is a member of $`\mathcal Z`$ up to the choice of the starting vertex.

We conclude that every copy $`\psi`$ of $`H`$ in $`G`$ maps some $`g`$ vertices of $`H`$, in some order, to a tuple as in (J2) for some $`Z\in\mathcal Z`$. By (J2) the number of copies of $`H`$ in $`G`$ is at most

```math
h^g\cdot k\cdot M^{gk-1}\cdot n^{h-g}\le\frac{h^gk}{M}\,n^h ,
```

because $`n\ge|J_v|=M^k`$.

**Conclusion.** By (J1) $`G`$ has at least $`\varepsilon n^2`$ edge-disjoint copies of $`H`$, where $`\varepsilon=(m|X|)^k/n^2`$. Since $`n=O(M^k)=O(m^k)`$ with constants that do not depend on $`m`$, Lemma 6 gives $`\varepsilon\ge c_1e^{-kC\sqrt{\log m}}`$ with $`c_1>0`$ independent of $`m`$. On the other hand $`\delta(\varepsilon,H;\gamma)\le h^gk/M\le C_1/m`$. If $`\delta(\varepsilon,H;\gamma)\ge\mu\varepsilon^{1/\mu}`$ held for some $`\mu>0`$ and all $`\varepsilon\in(0,1]`$, we would get $`C_1/m\ge\mu\big(c_1e^{-kC\sqrt{\log m}}\big)^{1/\mu}`$ for all large $`m`$, which is false. So no $`\gamma<1-\frac2r`$ has the property in the definition of $`\delta_{\rm poly}(H)`$, and $`\delta_{\rm poly}(H)\ge1-\frac2r`$. ∎

*Remark.* For fixed $`m`$ one can replace every vertex of $`G`$ by $`b`$ independent copies, where $`b\ge h`$ is a prime. A blow-up of $`H`$ with classes $`\{v\}\times\mathbb Z_b`$ splits into the $`b^2`$ copies $`v\mapsto i+jv`$, where $`V(H)=\{0,\dots,h-1\}`$ and $`i,j\in\mathbb Z_b`$. The count above holds for all homomorphisms $`H\to G`$, not only for injective ones, and every copy of $`H`$ in the blow-up projects to such a homomorphism. So the same bounds, up to constant factors, hold for arbitrarily large $`n`$ and fixed $`\varepsilon`$.

## 4. Proof of Theorem 2

Let $`p,q`$ be coprime with $`2\lt p/q<3`$. We write $`F=K_{p/q}`$ and $`a=p-2q+1`$. Since $`p\le3q-1`$ we have $`a\le q`$ and $`2a\leq 2q\lt p`$.

**Arcs.** An *arc* is a set of consecutive elements of $`\mathbb Z_p`$. A *short arc* is an arc with at most $`a`$ elements. The neighbourhood of a vertex $`x`$ of $`F`$ is $`x+\{q,\dots,p-q\}`$, an arc with exactly $`a`$ elements. Two short arcs have together fewer than $`p`$ elements, so their intersection is empty or an arc. Hence every non-empty subset $`Y`$ of a short arc lies in a unique smallest short arc, the intersection of all short arcs containing it. We call it the *hull* of $`Y`$; the hull of the empty set is empty. We order the elements of a short arc from its first to its last element, in the direction $`x\mapsto x+1`$.

**Lifts.** Let $`A,B`$ be short arcs, and suppose that some $`x_0\in A`$ and $`y_0\in B`$ are adjacent in $`F`$. Choose integers representing $`x_0`$ and $`y_0`$, again written $`x_0,y_0`$, with $`q\le y_0-x_0\le p-q`$, and let $`\hat A\ni x_0`$ and $`\hat B\ni y_0`$ be the intervals of integers that are mapped bijectively onto $`A`$ and $`B`$ modulo $`p`$. For $`s\in\hat A`$ and $`t\in\hat B`$ the difference $`t-s`$ differs from $`y_0-x_0`$ by at most $`2(a-1)=2p-4q\le2q-2`$. So $`-q\lt t-s\lt p+q`$, and therefore

```math
s,t\text{ are adjacent modulo }p\iff q\le t-s\le p-q .\qquad(1)
```

By (1) every other adjacent pair in $`A\times B`$ leads to the same pair of intervals, up to a common translation by a multiple of $`p`$. For $`s\in A`$ we define $`\mathrm{push}_{A,B}(s)`$ as follows. Let $`\hat s\in\hat A`$ represent $`s`$ and let $`\hat B=[\beta,\beta']`$.

* If $`\hat s+q\le\beta`$, it is the first element of $`B`$.
* If $`\beta<\hat s+q\le\beta'`$, it is $`s+q`$. In this case $`s+q`$ and $`s+q-1`$ both belong to $`B`$.
* If $`\hat s+q>\beta'`$, it is $`\infty`$, which we regard as larger than all elements of $`B`$.

The pair $`(B,A)`$ has the lift $`(\hat B,\hat A+p)`$, so $`\mathrm{push}_{B,A}`$ is defined as well. By (1) we have, for $`s\in A`$ and $`t\in B`$:

(2) $`s`$ and $`t`$ are adjacent if and only if $`t\ge\mathrm{push}_{A,B}(s)`$ and $`s\ge\mathrm{push}_{B,A}(t)`$.

Indeed the first inequality says $`\hat t-\hat s\ge q`$ and the second says $`\hat s+p-\hat t\ge q`$. Also $`\mathrm{push}_{A,B}`$ is monotone.

**Extendable colourings.** Let $`G`$ be a graph on $`n`$ vertices as in Theorem 2, and put

```math
\eta=\frac c{2p},\qquad T=\lfloor a/\eta\rfloor+2,\qquad K_0=0,\qquad K_{i+1}=(p+1)+p^{\,p+1}K_i ,\qquad K=K_T .
```

A *partial colouring* is a pair $`(S,\varphi)`$ with $`S\subseteq V(G)`$ and a homomorphism $`\varphi:G[S]\to F`$. It is *$`i`$-extendable* if for every $`W\subseteq V(G)`$ with $`|W|\le K_i`$ the map $`\varphi`$ extends to a homomorphism $`G[S\cup W]\to F`$. An *extension* of $`(S,\varphi)`$ is a partial colouring $`(S',\varphi')`$ with $`S\subseteq S'`$ and $`\varphi'|_S=\varphi`$.

(3) *If $`(S,\varphi)`$ is $`(i+1)`$-extendable and $`U\subseteq V(G)`$ has at most $`p+1`$ elements, then $`(S,\varphi)`$ has an $`i`$-extendable extension $`(S\cup U,\varphi')`$.* There are at most $`p^{p+1}`$ extensions of $`\varphi`$ to $`S\cup U`$. If none is $`i`$-extendable, choose for each extension $`\varphi'`$ a set $`W_{\varphi'}`$ with at most $`K_i`$ elements to which $`\varphi'`$ does not extend. The union $`W`$ of $`U`$ and all $`W_{\varphi'}`$ has at most $`K_{i+1}`$ elements. So $`\varphi`$ extends to a homomorphism on $`S\cup W`$. Its restriction to $`S\cup U`$ is one of the maps $`\varphi'`$, and this $`\varphi'`$ extends to $`S\cup U\cup W_{\varphi'}`$, a contradiction.

Let $`(S,\varphi)`$ be $`i`$-extendable with $`i\ge1`$. For every vertex $`v`$ of $`G`$ the map $`\varphi`$ extends to $`S\cup\{v\}`$, so $`\varphi(N(v)\cap S)`$ lies in the neighbourhood of a vertex of $`F`$, which is a short arc. Let $`I_\varphi(v)`$ be the hull of $`\varphi(N(v)\cap S)`$, and put

```math
\Phi(S,\varphi)=\frac1n\sum_{v\in V(G)}|I_\varphi(v)|\in[0,a].
```

If $`(S',\varphi')`$ is an $`i'`$-extendable extension of $`(S,\varphi)`$ with $`i'\ge1`$, then $`I_\varphi(v)\subseteq I_{\varphi'}(v)`$ for all $`v`$.

Start with $`S_0=\emptyset`$, which is $`T`$-extendable by the assumption on $`G`$. Suppose that $`(S_j,\varphi_j)`$ is defined and $`(T-j)`$-extendable. If it has a $`(T-j-1)`$-extendable extension $`(S_j\cup U,\varphi')`$ with $`|U|\le p+1`$ and $`\Phi(S_j\cup U,\varphi')\ge\Phi(S_j,\varphi_j)+\eta`$, let this be $`(S_{j+1},\varphi_{j+1})`$. Otherwise stop. Since $`0\le\Phi\le a`$, we stop at some $`j\le a/\eta`$, and then $`T-j-1\ge1`$. Let $`(S,\varphi)=(S_j,\varphi_j)`$ and $`I(v)=I_\varphi(v)`$. By (3) and the stopping rule:

(4) *For every $`U\subseteq V(G)`$ with $`|U|\le p+1`$ there is an extension $`(S\cup U,\varphi')`$ of $`(S,\varphi)`$ that is $`1`$-extendable and has $`\Phi(S\cup U,\varphi')<\Phi(S,\varphi)+\eta`$.*

(An $`i`$-extendable colouring with $`i\ge1`$ is $`1`$-extendable, because $`K_i\ge K_1`$.)

**The arcs $`J(u)`$.** For a vertex $`u`$ let $`Y(u)`$ be the set of all $`x\in\mathbb Z_p`$ such that $`x\in I(v)`$ for all but at most $`\eta n`$ of the vertices $`v\in N(u)`$. Then $`Y(u)\subseteq I(v)`$ for all but at most $`p\eta n=\frac c2n`$ vertices $`v\in N(u)`$. Since $`|N(u)|>\frac c2n`$, the set $`Y(u)`$ lies in a short arc. Let $`J(u)`$ be its hull. Then

(5) $`J(u)\subseteq I(v)`$ for all but at most $`\frac c2n`$ of the vertices $`v\in N(u)`$.

Let $`(S\cup U,\varphi')`$ be as in (4) and $`u\in U`$. If $`v\in N(u)`$ and $`\varphi'(u)\notin I(v)`$, then $`|I_{\varphi'}(v)|\ge|I(v)|+1`$. There are fewer than $`\eta n`$ such $`v`$, so $`\varphi'(u)\in Y(u)`$. Thus:

(6) *For every $`U\subseteq V(G)`$ with $`|U|\le p+1`$ there is a homomorphism $`\varphi':G[U]\to F`$ with $`\varphi'(u)\in J(u)`$ for all $`u\in U`$.*

In particular all $`J(u)`$ are non-empty. For every edge $`uw`$ of $`G`$ some element of $`J(u)`$ is adjacent to some element of $`J(w)`$, so $`\mathrm{push}_{J(u),J(w)}`$ is defined. We write it as $`\mathrm{push}_{uw}`$.

**The colouring.** Let $`\ell_0(u)`$ be the first element of $`J(u)`$. For $`i\ge0`$ let $`\ell_{i+1}(w)`$ be the maximum of $`\ell_i(w)`$ and all $`\mathrm{push}_{uw}(\ell_i(u))`$ with $`u\in N(w)`$. We continue as long as all values are finite.

Suppose first that the value $`\infty`$ never occurs. The values $`\ell_i(u)\in J(u)`$ do not decrease with $`i`$, so they are eventually constant, say equal to $`\psi(u)`$. For every edge $`uw`$ we have $`\psi(w)\ge\mathrm{push}_{uw}(\psi(u))`$ and $`\psi(u)\ge\mathrm{push}_{wu}(\psi(w))`$. By (2) $`\psi(u)`$ and $`\psi(w)`$ are adjacent. So $`\psi`$ is a homomorphism $`G\to F`$, as required.

Suppose now that $`\infty`$ occurs. Then there are an edge $`uw`$ and a finite value $`z=\ell_i(u)`$ with $`\mathrm{push}_{uw}(z)=\infty`$. If $`z`$ is not the first element of $`J(u)`$, let $`i'\leq i`$ be the least index with $`\ell_{i'}(u)=z`$. Then $`i'\ge1`$, and $`z=\mathrm{push}_{u'u}(\ell_{i'-1}(u'))`$ for some neighbour $`u'`$ of $`u`$. We repeat this with $`u'`$ and $`\ell_{i'-1}(u')`$. The index decreases, so the process ends. It gives a walk $`u_0,u_1,\dots,u_k`$ in $`G`$ with $`k\ge1`$ (vertices may repeat) and elements $`z_i\in J(u_i)`$ for $`0\le i\lt k`$ such that

* $`z_0`$ is the first element of $`J(u_0)`$,
* for $`1\le i\lt k`$ the element $`z_i=\mathrm{push}_{u_{i-1}u_i}(z_{i-1})`$ is not the first element of $`J(u_i)`$, and
* $`\mathrm{push}_{u_{k-1}u_k}(z_{k-1})=\infty`$.

By the definition of push, $`z_i=z_{i-1}+q`$ and $`z_i-1,z_i\in J(u_i)`$ for $`1\le i\lt k`$. Hence $`z_i=z_0+iq`$ for $`0\leq i\lt k`$.

*Case $`k\le p`$.* Then $`U=\{u_0,\dots,u_k\}`$ has at most $`p+1`$ elements. Take $`\varphi'`$ from (6). We have $`\varphi'(u_0)\ge z_0`$ in $`J(u_0)`$. If $`\varphi'(u_{i-1})\ge z_{i-1}`$ and $`i\lt k`$, then by (2) and monotonicity $`\varphi'(u_i)\ge\mathrm{push}_{u_{i-1}u_i}(\varphi'(u_{i-1}))\ge z_i`$. So $`\varphi'(u_{k-1})\ge z_{k-1}`$, and then $`\varphi'(u_k)\ge\mathrm{push}_{u_{k-1}u_k}(z_{k-1})=\infty`$, which is absurd.

*Case $`k>p`$.* Since $`q`$ is coprime to $`p`$, the elements $`z_1,\dots,z_p`$ are all elements of $`\mathbb Z_p`$. So for every $`x\in\mathbb Z_p`$ there is a vertex $`u`$ with $`x-1,x\in J(u)`$. By (5) and the minimum degree condition, the set $`P_x=\{v:x-1,x\in I(v)\}`$ has at least $`(1-\frac{2q}p+c-\frac c2)n`$ elements. On the other hand each $`I(v)`$ is empty or an arc with at most $`a\lt p`$ elements, so it contains at most $`a-1=p-2q`$ pairs $`\{x-1,x\}`$. Therefore

```math
p\Big(1-\frac{2q}p+\frac c2\Big)n\le\sum_{x\in\mathbb Z_p}|P_x|\le(p-2q)n ,
```

that is, $`\frac{pc}2\le0`$, a contradiction. ∎

## 5. Remarks

1. For $`H=C_{2k+1}`$ and $`H=K_3`$ Theorem 1 gives the known values $`\frac1{2k+1}`$ and $`\frac13`$. For $`K_4`$ it gives $`\frac12`$, while $`\delta_{\rm poly}(K_4)=\frac35`$ by [FW], so the bound is not sharp in general.
2. The graphs $`H`$ in Theorem 3 are very large. A small example for Corollary 4(b) is the 8-cycle $`0,1,\dots,7`$ with the two chords $`04`$ and $`26`$, called $`H_8`$ here. It is not homomorphic to $`C_5`$: each end of the edge $`04`$ has a common neighbour with each end of the edge $`26`$, so a homomorphism to $`C_5`$ would give two edges of $`C_5`$ such that each end of the first is equal to or at distance 2 from each end of the second, and $`C_5`$ has no such edges. The map $`i\mapsto3i`$ is a homomorphism $`H_8\to K_{8/3}`$. So $`\frac52<\chi_c(H_8)\le\frac83`$. By the proof of Lemma 5, $`\chi_c(H_8)`$ is a fraction with numerator at most 8, hence it is $`\frac83`$, and Theorem 1 gives $`\delta_{\rm poly}(H_8)\ge\frac14`$.
3. We do not determine $`\delta_{\rm poly}(H)`$ for the graphs in Theorem 3, and we do not answer the third question of [GJS, Section 6], whether $`\delta_{\rm poly}(H)=\delta_{\rm hom}(\mathcal I_H)`$ always holds.

## References

* [A] N. Alon, Testing subgraphs in large graphs, Random Structures & Algorithms 21 (2002), 359–370.
* [BH] J. A. Bondy, P. Hell, A note on the star chromatic number, J. Graph Theory 14 (1990), 479–482.
* [FW] J. Fox, Y. Wigderson, Minimum degree and the graph removal lemma, J. Graph Theory 102 (2023), 648–665, https://arxiv.org/abs/2105.09194
* [GJS] L. Gishboliner, Z. Jin, B. Sudakov, The minimum degree removal lemma thresholds, J. Combin. Theory Ser. B 166 (2024), 203–221; cited after https://arxiv.org/abs/2301.13789v1
* [HHMN] R. Häggkvist, P. Hell, D. J. Miller, V. Neumann Lara, On multiplicative graphs and the product conjecture, Combinatorica 8 (1988), 63–74.
* [HL] X. Huang, H. Liu, Minimum-degree thresholds beyond bounded colourability, https://arxiv.org/abs/2610.39759v1
* [T] C. Tardif, Multiplicative graphs and semi-lattice endomorphisms in the category of graphs, J. Combin. Theory Ser. B 95 (2005), 338–345.
* [Z] X. Zhu, Circular chromatic number: a survey, Discrete Math. 229 (2001), 371–410.
