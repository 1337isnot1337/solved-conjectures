# Reaping numbers of compact spaces

Claude and Cinna Davis

Source: A. Avilés, J. Langemets, M. Martín and A. Rueda Zoca, *Transfinite Daugavet property*,
[arXiv:2604.14102v2](https://arxiv.org/abs/2604.14102v2), Questions 11.5, 11.6 and 11.7.

All spaces are compact Hausdorff and non-empty. A **reaping family** in $`K`$ is a family
$`\mathcal A`$ of non-empty open sets such that for any disjoint closed sets $`L_1,L_2`$ some
$`W\in\mathcal A`$ misses $`L_1`$ or $`L_2`$. The reaping number $`r(K)`$ is the least size of such a
family. For $`n\ge2`$ let

* $`\tilde r_n(K)`$ be the least size of a family $`\mathcal A`$ of non-empty open sets such that for
  all closed $`Z_1,\dots,Z_n`$ with $`Z_1\cap\dots\cap Z_n=\emptyset`$ some $`W\in\mathcal A`$ misses
  some $`Z_i`$,
* $`\ddot r_n(K)`$ be the least size of a family $`\mathcal A`$ of non-empty open sets such that for
  all pairwise disjoint closed $`L_1,\dots,L_n`$ some $`W\in\mathcal A`$ meets at most one $`L_i`$.

These are the numbers $`\tilde r_{n,2}`$ and $`\ddot r_{n,2}`$ of the source. (For the first one pass
to the open cover by the sets $`K\setminus Z_i`$.) We have $`r(K)=\tilde r_2(K)=\ddot r_2(K)`$. Both
numbers are non-decreasing in $`n`$, since one can add $`Z_{n+1}=K`$ or $`L_{n+1}=\emptyset`$. The
$`\pi`$-character $`\pi\chi(x)`$ is the least size of a family of non-empty open sets such that every
neighbourhood of $`x`$ contains a member of the family. We write $`\pi\chi_{\min}(K)`$ for the
minimum over $`x\in K`$. Such a family at $`x`$ has the property in the definition of $`\tilde r_n`$, because
$`x`$ is outside some $`Z_i`$. So $`\tilde r_n(K)\le\pi\chi_{\min}(K)`$ for all $`n`$. The source proves that
$`K`$ has an isolated point if $`r(K)`$ is finite.

**Theorem 1 (Question 11.5: yes).** $`\pi\chi_{\min}(K)\le r(K)^+`$ for every compact space $`K`$
with infinite $`r(K)`$. If $`r(K)`$ is finite, then $`\pi\chi_{\min}(K)=1`$.

**Theorem 2 (Question 11.7).** (a) $`r(K\times L)\le\max(r(K)^+,r(L)^+)`$ for all compact spaces $`K`$
and $`L`$. (b) There is a totally disconnected compact space $`K`$ with
$`r(K)=\aleph_0`$ and $`r(K\times K)=\aleph_1`$. So the equality $`r(K\times L)=\max(r(K),r(L))`$ fails.

**Theorem 3 (Question 11.6: no).** There is a compact space $`K`$ with $`\ddot r_n(K)=\aleph_0`$ for all
$`n\ge2`$ and $`\tilde r_n(K)=\aleph_1`$ for all $`n\ge3`$.

For totally disconnected $`K`$ Theorem 1 is due to Dow, Steprāns and Watson.

## 1. Proof of Theorem 1

**Lemma 1** (Proposition 5.25(1) of the source). If $`\tilde r_n(K)\le\lambda`$ for all $`n`$, where
$`\lambda`$ is infinite, then $`\pi\chi_{\min}(K)\le\lambda`$.

*Proof.* Let $`\mathcal A_n`$ witness $`\tilde r_n(K)\le\lambda`$ and $`\mathcal A=\bigcup_n\mathcal A_n`$. Let
$`\mathcal Z`$ be the set of all closed sets that meet every member of $`\mathcal A`$. No finite
subfamily of $`\mathcal Z`$ has empty intersection, by the choice of $`\mathcal A_n`$. So there is
$`x\in\bigcap\mathcal Z`$. If $`V`$ is an open neighbourhood of $`x`$, then $`K\setminus V\notin\mathcal Z`$,
and some $`W\in\mathcal A`$ is contained in $`V`$. $`\square`$

Let $`\kappa=r(K)`$ be infinite. By Lemma 1 it suffices to prove $`\tilde r_M(K)\le\kappa^+`$ for all
$`M`$. **Suppose that $`\tilde r_M(K)>\kappa^+`$ for some $`M`$.** Let $`m`$ be the least number with
$`\tilde r_m(K)>\kappa`$. Then $`m\ge3`$ and $`\tilde r_{m-1}(K)=\kappa`$. Fix a family $`\mathcal A`$ of
$`\kappa`$ non-empty open sets such that

> (1) for all closed $`L_1,\dots,L_{m-1}`$ with $`L_1\cap\dots\cap L_{m-1}=\emptyset`$ some
> $`W\in\mathcal A`$ misses some $`L_j`$.

Let $`\Delta=\{t\in[0,1]^m:t_1+\dots+t_m=1\}`$ with the maximum metric, let
$`F_j=\{t\in\Delta:t_j=0\}`$ and let $`\mathcal U`$ be a countable base of $`\Delta`$. Let
$`\varepsilon=\frac1{4m}`$.

**Generic maps.** We construct continuous maps $`f_{\alpha,i}:K\to\Delta`$ for $`\alpha<\kappa^+`$ and
$`1\le i\le M`$ by recursion on the pairs $`(\alpha,i)`$ in lexicographic order. Let
$`\mathcal B_{\alpha,i}`$ be the set of all non-empty sets of the form

```math
W\cap f_{\beta_1,i_1}^{-1}(U_1)\cap\dots\cap f_{\beta_s,i_s}^{-1}(U_s),\qquad
W\in\mathcal A,\ s\ge0,\ U_1,\dots,U_s\in\mathcal U,
```

where all pairs $`(\beta_l,i_l)`$ are before $`(\alpha,i)`$. It has at most $`\kappa`$ members. As
$`\tilde r_m(K)>\kappa`$, there are closed sets $`Y_1,\dots,Y_m`$ with empty intersection such that each
$`Y_j`$ meets every member of $`\mathcal B_{\alpha,i}`$. Let $`(u_1,\dots,u_m)`$ be a partition of unity
subordinate to the open cover $`(K\setminus Y_j)_j`$, so that $`u_j=0`$ on $`Y_j`$. Let
$`f_{\alpha,i}=(u_1,\dots,u_m)`$. Then

> (2) for every $`G\in\mathcal B_{\alpha,i}`$ and every $`j\le m`$ there is $`x\in G`$ with
> $`f_{\alpha,i}(x)\in F_j`$.

Let $`\mathcal B`$ be the union of all $`\mathcal B_{\alpha,i}`$. It has at most $`\kappa^+`$ members. As
$`\tilde r_M(K)>\kappa^+`$, there are closed sets $`Z_1,\dots,Z_M`$ with empty intersection such that

> (3) each $`Z_i`$ meets every member of $`\mathcal B`$.

The space $`K`$ is normal, so there are closed sets $`D_i\subset K\setminus Z_i`$ with
$`D_1\cup\dots\cup D_M=K`$. Choose disjoint open sets $`O_i\supset D_i`$ and $`O'_i\supset Z_i`$.

**The test sets.** For $`\alpha<\kappa^+`$ write $`t^{\alpha,i}(x)=f_{\alpha,i}(x)`$ with coordinates
$`t^{\alpha,i}_j(x)`$. Define closed subsets of $`K`$ as follows.

* $`L_1^\alpha`$ is the set of all $`x`$ such that for all $`i\le M`$: if $`x\in O_i`$ then
  $`t_3^{\alpha,i}(x)\le\varepsilon`$, and if $`x\in O'_i`$ then $`t_2^{\alpha,i}(x)\le\varepsilon`$.
* For $`2\le j\le m-2`$, $`L_j^\alpha`$ is the set of all $`x`$ such that
  $`t_{j+2}^{\alpha,i}(x)\le\varepsilon`$ for all $`i\le M`$.
* $`L_{m-1}^\alpha`$ is the set of all $`x`$ for which there is $`i\le M`$ such that either
  $`x\in D_i`$ and $`t_1^{\alpha,i}(x)+t_2^{\alpha,i}(x)\le\frac34`$, or $`x\in Z_i`$ and
  $`t_1^{\alpha,i}(x)+t_3^{\alpha,i}(x)\le\frac34`$.

For $`m=3`$ there are only $`L_1^\alpha`$ and $`L_2^\alpha=L_{m-1}^\alpha`$. We have
$`L_1^\alpha\cap\dots\cap L_{m-1}^\alpha=\emptyset`$. Indeed, let $`x`$ be in the intersection and let $`i`$
be as in the definition of $`L^\alpha_{m-1}`$. The coordinates $`t_4,\dots,t_m`$ of $`f_{\alpha,i}(x)`$ are
at most $`\varepsilon`$. If $`x\in D_i\subset O_i`$, then also $`t_3\le\varepsilon`$, so
$`t_1+t_2\ge1-(m-2)\varepsilon>\frac34`$, a contradiction. If $`x\in Z_i\subset O_i'`$, then
$`t_2\le\varepsilon`$ and $`t_1+t_3>\frac34`$, again a contradiction.

By (1) there are $`W_\alpha\in\mathcal A`$ and $`j_\alpha\le m-1`$ with
$`W_\alpha\cap L^\alpha_{j_\alpha}=\emptyset`$. As $`|\mathcal A|=\kappa`$, there are $`W\in\mathcal A`$,
$`j\le m-1`$ and an infinite set $`I\subset\kappa^+`$ with

> (4) $`W\cap L_j^\alpha=\emptyset`$ for all $`\alpha\in I`$.

We show that this is impossible for each $`j`$. We use the following consequence of (2).

> (5) Let $`\alpha(1)<\dots<\alpha(s)`$ be in $`\kappa^+`$ and let $`c(l,i)\in\{1,\dots,m\}`$ for
> $`l\le s`$, $`i\le M`$. Then there is $`G\in\mathcal B`$, $`G\subset W`$, such that for all $`l,i`$ the
> set $`f_{\alpha(l),i}(G)`$ has diameter less than $`\varepsilon`$ and
> $`t^{\alpha(l),i}_{c(l,i)}<\varepsilon`$ on $`G`$.

To see this go through the pairs $`(l,i)`$ in lexicographic order, starting with $`G=W`$. If the current
set $`G`$ is in $`\mathcal B_{\alpha(l),i}`$, take $`x\in G`$ with $`f_{\alpha(l),i}(x)\in F_{c(l,i)}`$ by (2),
take $`U\in\mathcal U`$ with $`f_{\alpha(l),i}(x)\in U`$ and with diameter less than $`\varepsilon`$, and replace
$`G`$ by $`G\cap f_{\alpha(l),i}^{-1}(U)`$. This set contains $`x`$, so it is non-empty and belongs to
$`\mathcal B_{\beta,i'}`$ for all later pairs $`(\beta,i')`$.

*The case $`j=1`$.* Choose $`2^M`$ different elements $`\alpha_\tau\in I`$, indexed by the functions
$`\tau:\{1,\dots,M\}\to\{2,3\}`$. By (5) there is $`G\in\mathcal B`$, $`G\subset W`$, with
$`t^{\alpha_\tau,i}_{\tau(i)}<\varepsilon`$ on $`G`$ for all $`\tau`$ and $`i`$. Take any $`x\in G`$. Let
$`\tau(i)=3`$ if $`x\in O_i`$ and $`\tau(i)=2`$ otherwise. As $`O_i\cap O'_i=\emptyset`$, we get
$`x\in L_1^{\alpha_\tau}`$, which contradicts (4).

*The case $`2\le j\le m-2`$.* Take one $`\alpha\in I`$. By (5) there is a non-empty $`G\subset W`$ with
$`t^{\alpha,i}_{j+2}<\varepsilon`$ on $`G`$ for all $`i`$. So $`G\subset L_j^\alpha`$, which contradicts (4).

*The case $`j=m-1`$.* Take one $`\alpha\in I`$. By (5) there is $`G\in\mathcal B`$, $`G\subset W`$, such
that $`t^{\alpha,i}_1<\varepsilon`$ on $`G`$ and $`f_{\alpha,i}(G)`$ has diameter less than $`\varepsilon`$ for
all $`i`$. Take $`y\in G`$. There is $`i`$ with $`y\in D_i`$. By (3) there is $`y'\in G\cap Z_i`$. By (4)
$`y,y'\notin L^\alpha_{m-1}`$. So

```math
t_1^{\alpha,i}(y)+t_2^{\alpha,i}(y)>\tfrac34,\qquad t_1^{\alpha,i}(y')+t_3^{\alpha,i}(y')>\tfrac34 .
```

Hence $`t_2^{\alpha,i}(y)>\frac34-\varepsilon`$, $`t_3^{\alpha,i}(y')>\frac34-\varepsilon`$ and
$`t_3^{\alpha,i}(y)>\frac34-2\varepsilon`$. The sum $`t^{\alpha,i}_2(y)+t^{\alpha,i}_3(y)`$ is greater than
$`\frac32-3\varepsilon\ge\frac54`$, but it is at most 1. This contradiction proves Theorem 1.
$`\blacksquare`$

## 2. Proof of Theorem 2

(a) Let $`x\in K`$ and $`y\in L`$ have the least $`\pi`$-characters, and take families of these sizes for
$`x`$ and $`y`$. The products of their members form such a family for $`(x,y)`$. If $`r(K)`$ or $`r(L)`$ is
infinite, then Theorem 1 gives $`r(K\times L)\le\pi\chi(x,y)\le\max(r(K)^+,r(L)^+)`$. If both are finite, then
$`(x,y)`$ is an isolated point and $`r(K\times L)=1`$.

(b) We first describe the space. It is a variant of examples of Balcar and Simon and of Dow, Steprāns and
Watson. Let $`3=\{0,1,2\}`$. A *rule* at $`\beta<\omega_1`$ is a pair $`(a,e)`$ of a finite set
$`a\subset\beta`$ and a function $`e:3^a\to3`$. There are countably many rules at $`\beta`$. Let
$`(\rho_{\beta,k})_{k<\omega}`$ be an enumeration of them in which every rule occurs. The product
$`\omega^{\omega_1}`$ of discrete spaces is separable by the theorem of Hewitt, Marczewski and
Pondiczery. So there are functions $`\varphi_n:\omega_1\to\omega`$, $`n<\omega`$, such that

> (6) for every finite $`F\subset\omega_1`$ and every $`\sigma:F\to\omega`$ there are infinitely many $`n`$
> with $`\varphi_n|_F=\sigma`$.

(List a countable dense set such that each element occurs infinitely often.) Let $`W_n`$ be the set of all
$`x\in3^{\omega_1}`$ such that for every $`\beta<\omega_1`$, if $`\rho_{\beta,\varphi_n(\beta)}=(a,e)`$, then
$`x_\beta\ne e(x|_a)`$. This set is closed. Let $`\omega+1`$ be the convergent sequence with limit
$`\omega`$, and let $`K`$ be the closure of $`\bigcup_n\{n\}\times W_n`$ in $`(\omega+1)\times3^{\omega_1}`$. It
is compact and totally disconnected. The sets $`\{n\}\times W_n`$ are open in $`K`$, and their union is dense.
For a finite partial function $`s`$ from $`\omega_1`$ to $`3`$ let $`[s]`$ be the set of all $`x`$ that extend
$`s`$. By recursion on the coordinates we get

> (7) if $`W_n\cap[s]\ne\emptyset`$ and $`\beta`$ is larger than all elements of the domain of $`s`$, then
> $`x_\beta`$ takes at least two values on $`W_n\cap[s]`$.

Indeed, take a point of $`W_n\cap[s]`$ and keep its coordinates below $`\beta`$. Then two values of $`x_\beta`$ are
allowed, and for each of them the later coordinates can be chosen one after another.

*$`r(K)=\aleph_0`$.* By (7) $`K`$ has no isolated points, so $`r(K)`$ is infinite. We show that the sets
$`\{n\}\times W_n`$ form a reaping family. Let $`L_1,L_2\subset K`$ be disjoint and closed. There is a clopen
set $`C\subset(\omega+1)\times3^{\omega_1}`$ with $`L_1\subset C`$ and $`L_2\cap C=\emptyset`$. So there are
$`N<\omega`$, a finite set $`F=\{\beta_1<\dots<\beta_l\}\subset\omega_1`$ and $`c:3^F\to\{1,2\}`$ such that
for $`n\ge N`$ and $`x\in W_n`$ we have $`(n,x)\in C`$ if and only if $`c(x|_F)=1`$. Define
$`c_l=c`$ and, for $`j=l,l-1,\dots,1`$ and $`p\in3^{j-1}`$, let $`c_{j-1}(p)`$ be the colour that occurs at
least twice among $`c_j(p,0),c_j(p,1),c_j(p,2)`$, and let $`e_j(p)`$ be a value such that the two other values
have this colour. By (6) there is $`n\ge N`$ such that the rule of $`W_n`$ at $`\beta_j`$ is
$`(\{\beta_1,\dots,\beta_{j-1}\},e_j)`$ for all $`j\le l`$. Then $`c(x|_F)=c_0`$ for all $`x\in W_n`$. So
$`\{n\}\times W_n`$ is contained in $`C`$ or disjoint from $`C`$, and it misses $`L_2`$ or $`L_1`$.

*$`r(K\times K)=\aleph_1`$.* By part (a) it suffices to show that no countable family of non-empty open subsets of
$`K\times K`$ is a reaping family. Each of its members contains a set $`G\times G'`$ with
$`G=\{n\}\times(W_n\cap[s])\ne\emptyset`$ and $`G'=\{n'\}\times(W_{n'}\cap[s'])\ne\emptyset`$. Choose
$`\beta<\omega_1`$ above all elements of the domains of these countably many functions $`s,s'`$. Let

```math
C=\{((n,x),(n',y))\in K\times K:\ x_\beta=y_\beta\}.
```

This set is clopen. By (7) $`x_\beta`$ takes at least two values on $`G`$, and $`y_\beta`$ takes at least two values
on $`G'`$. Two subsets of $`3`$ with at least two elements have a common element, and they contain two different
elements $`u,v`$ with $`u`$ from the first and $`v`$ from the second. So $`G\times G'`$ meets $`C`$ and
its complement. Hence no member of the family misses $`C`$ or its complement. $`\blacksquare`$

## 3. Proof of Theorem 3

We replace the three points by a triangle. Let $`T`$ be a triangle with sides $`S_1,S_2,S_3`$. Each two sides
meet, all three have no common point, and each side is connected. Let $`Q\subset S_1\cup S_2\cup S_3`$ be
countable such that $`Q\cap S_a`$ is dense in $`S_a`$ for $`a=1,2,3`$.

A *rule* at $`\beta<\omega_1`$ is now a triple $`(a,q,R)`$, where $`a\subset\beta`$ is finite, $`q`$ is a finite
subset of $`Q^a`$ and $`R`$ assigns to each $`p\in Q^a`$ a set $`R(p)=\{z_1,z_2,z_3\}`$ with
$`z_b\in Q\cap S_b`$, such that $`R`$ is constant outside $`q`$. There are countably many rules at $`\beta`$.
Let $`(\rho_{\beta,k})_k`$ enumerate them, and let $`\varphi_n`$ be as in (6). Let $`W_n`$ be the set of all
$`x\in Q^{\omega_1}`$ such that for every $`\beta`$, if $`\rho_{\beta,\varphi_n(\beta)}=(a,q,R)`$, then
$`x_\beta\in R(x|_a)`$. Each rule takes only finitely many values. So $`W_n`$ is contained in a product of finite
sets, and it is a closed subset of it. Hence $`W_n`$ is a compact subset of $`T^{\omega_1}`$. Let $`K`$ be the
closure of $`\bigcup_n\{n\}\times W_n`$ in $`(\omega+1)\times T^{\omega_1}`$. The sets $`\{n\}\times W_n`$ are open in
$`K`$, and their union is dense. As before, extending the coordinates one after another, we get

> (8) if $`U\subset T^{\omega_1}`$ is open and depends only on finitely many coordinates, all smaller than
> $`\beta`$, and $`W_n\cap U\ne\emptyset`$, then for each $`b\in\{1,2,3\}`$ there is $`x\in W_n\cap U`$ with
> $`x_\beta\in S_b`$.

*$`\tilde r_n(K)=\aleph_1`$ for $`n\ge3`$.* Let a countable family of non-empty open sets be given. Each member
contains a non-empty set $`\{n\}\times(W_n\cap U)`$ with $`U`$ as in (8). Choose $`\beta<\omega_1`$ above all
coordinates that occur. The closed sets $`Z_b=\{(n,x)\in K:x_\beta\in S_b\}`$, $`b=1,2,3`$, have empty
intersection, and by (8) each of them meets every member of the family. So $`\tilde r_3(K)\ge\aleph_1`$. In
particular $`K`$ has no isolated points, because $`\pi\chi_{\min}(K)\ge\tilde r_3(K)`$. So $`r(K)`$ is infinite. We
show next that $`\ddot r_n(K)\le\aleph_0`$ for all $`n\ge2`$. Then $`r(K)=\aleph_0`$, and Theorem 1 gives
$`\tilde r_n(K)\le\pi\chi_{\min}(K)\le\aleph_1`$.

*$`\ddot r_n(K)=\aleph_0`$ for $`n\ge2`$.* Let $`L_1,\dots,L_n\subset K`$ be closed and pairwise disjoint. We find
$`k`$ such that $`\{k\}\times W_k`$ meets at most one $`L_i`$. The sets
$`\{x:(\omega,x)\in L_i\}`$ are compact and pairwise disjoint in $`T^{\omega_1}`$. So there are a finite set
$`F=\{\beta_1<\dots<\beta_l\}\subset\omega_1`$ and pairwise disjoint closed sets $`L_i^*\subset T^F`$ such that
$`x|_F`$ is in the interior of $`L_i^*`$ whenever $`(\omega,x)\in L_i`$. By compactness there is $`N`$ such that
$`x|_F\in L_i^*`$ for all $`(k,x)\in L_i`$ with $`k\ge N`$.

Let $`L_i^{(l)}=L_i^*`$, and for $`j=l,l-1,\dots,1`$ let

```math
L_i^{(j-1)}=\{p\in T^{j-1}:\ \{p\}\times S_b\subset L_i^{(j)}\text{ for some }b\in\{1,2,3\}\}.
```

These sets are closed, because for each $`b`$ the condition is an intersection of closed conditions over
$`z\in S_b`$. For fixed $`j`$ they are pairwise disjoint, because each
two sides meet. The set $`T^0`$ is a single point. So there is $`i_0`$ such that $`L_i^{(0)}=\emptyset`$ for all
$`i\ne i_0`$. Let $`E_j=\bigcup_{i\ne i_0}L_i^{(j)}`$.

Let $`p\in T^{j-1}\setminus E_{j-1}`$ and $`b\in\{1,2,3\}`$. Then $`\{p\}\times S_b\not\subset E_j`$. Otherwise the
connected set $`S_b`$ would be a union of finitely many pairwise disjoint closed sets
$`\{z\in S_b:(p,z)\in L_i^{(j)}\}`$, $`i\ne i_0`$, none of which is all of $`S_b`$. This is impossible. So there is
$`z_b(p)\in Q\cap S_b`$ with $`(p,z_b(p))\notin E_j`$. Let $`R_j(p)=\{z_1(p),z_2(p),z_3(p)\}`$.

Let $`q_0=T^0`$, and let $`q_j`$ be the set of all $`(p,z)`$ with $`p\in q_{j-1}`$ and $`z\in R_j(p)`$. These sets are
finite, and by induction $`q_j\cap E_j=\emptyset`$. By (6) there is $`k\ge N`$ such that for each $`j\le l`$ the rule of
$`W_k`$ at $`\beta_j`$ has $`a=\{\beta_1,\dots,\beta_{j-1}\}`$ and agrees with $`R_j`$ on $`q_{j-1}`$. Then
$`x|_F\in q_l`$ for all $`x\in W_k`$. So $`x|_F\notin L_i^*`$ for $`i\ne i_0`$, and $`\{k\}\times W_k`$ misses all
$`L_i`$ with $`i\ne i_0`$. $`\blacksquare`$

## 4. Consequences and scope

1. Let $`\kappa`$ be an infinite cardinal. By Theorem 4.5 of the source $`C(K)`$ has the $`\kappa`$-Daugavet property if and
   only if $`\kappa\lt r(K)`$. So Theorems 1 and 2 give the following for all compact spaces $`K`$ and $`L`$. The source has
   such statements for totally disconnected spaces.
   * (Corollary 5.16(2)) If $`C(K)`$ fails the $`\kappa`$-Daugavet property, then some point of $`K`$ has $`\pi`$-character
     at most $`\kappa^+`$.
   * (Corollary 5.18(2)) If the injective tensor product of $`C(K)`$ and $`C(L)`$ has the $`\kappa^+`$-Daugavet
     property, then $`C(K)`$ or $`C(L)`$ has the $`\kappa`$-Daugavet property. In the printed statement $`\kappa`$ and
     $`\kappa^+`$ are interchanged, which seems to be a misprint: for $`K=L=\{0,1\}^{\omega_1}`$ all three spaces have
     the $`\aleph_0`$-Daugavet property and fail the $`\aleph_1`$-Daugavet property.
   * One cannot replace $`\kappa^+`$ by $`\kappa`$ in the last statement. For the space $`K`$ of Theorem 2(b) the
     injective tensor square of $`C(K)`$ has the $`\aleph_0`$-Daugavet property and $`C(K)`$ does not have it.
2. Question 11.8 of the source asks for a totally disconnected compact space $`L`$ with $`r(L)=r(K)`$ and an irreducible map
   onto $`K`$. It is not answered here. A positive answer would have implied Theorem 1.
