# Two invariant measures on a homogeneous compact space

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

This answers Problem 442Z in Volume 4 of D. H. Fremlin's *Measure Theory* ([Chapter 44](https://www1.essex.ac.uk/maths/people/fremlin/chap44.pdf)) and Problem FK in his list of [problems](https://www1.essex.ac.uk/maths/people/fremlin/problems.pdf) (version of 8 August 2025).

## 1. The questions and the results

Problem 442Z is as follows.

> Let $`X`$ be a compact Hausdorff space, and $`G`$ the group of autohomeomorphisms of $`X`$. Suppose that $`G`$ acts transitively on $`X`$. Does it follow that there is at most one $`G`$-invariant Radon probability measure on $`X`$?

Problem FK asks whether there are a Hausdorff space $`X`$, a transitive group $`G`$ of homeomorphisms of $`X`$, which need not contain all homeomorphisms, and two nonzero $`G`$-invariant Radon measures on $`X`$ that are not multiples of each other. It also asks what happens if $`X`$ is compact.

**Theorem 1.** There is a compact Hausdorff space $`X`$ with the following properties. It is zero-dimensional, separable and first countable. Any two points of $`X`$ are exchanged by a homeomorphism of $`X`$. The Radon probability measures on $`X`$ that are invariant under all homeomorphisms of $`X`$ form a segment with two different end points.

So the answer to Problem 442Z is no, and the answer to Problem FK is yes for compact spaces. No axioms beyond ZFC are used. For Problem FK there is a simpler example.

**Theorem 2.** There are two different atomless Borel probability measures on the Cantor set $`B`$ such that the group of all homeomorphisms of $`B`$ that preserve both measures is transitive on $`B`$.

The list says that there is no example for Problem FK if $`X`$ is locally compact and metrizable, and refers to the note [*Invariant measures on metric spaces*](https://www1.essex.ac.uk/maths/people/fremlin/n98610.ps). That note treats groups of isometries. By Theorem 2 this restriction is necessary. Theorem 2 is close to known results on measures on the Cantor set (see Remark 2). The main result is Theorem 1.

*Plan.* Sections 2 and 3 describe a Cantor set $`B`$ with a countable group $`\Lambda`$ of homeomorphisms and two $`\Lambda`$-invariant measures. In Section 4 every point $`a`$ of a $`\Lambda`$-invariant set $`A\subset B`$ is split into two points. In Section 5 we show that the new space $`X_A`$ is homogeneous for every such $`A`$. This gives Theorem 2, where $`A`$ is empty. In Section 6 we choose $`A`$ by a transfinite recursion, and in Section 7 we show that for this $`A`$ every homeomorphism of $`X_A`$ agrees with elements of $`\Lambda`$ at all but countably many points of $`B`$. So it preserves the measures.

## 2. A Cantor set with a group and two measures

Let $`k_n=2^{n+1}`$ for $`n\ge1`$ and let
```math
B=\{0,1\}\times\prod_{n\ge1}\{0,1,\dots,k_n\}.
```
We write $`x=(x_0,x_1,x_2,\dots)`$ for the elements of $`B`$. A *cell of level* $`n\ge0`$ is the set of all $`x\in B`$ with given $`x_0,\dots,x_n`$. The *type* of this cell is the element $`t`$ of $`\{0,1\}`$ with
```math
t\equiv x_0+|\{i:1\le i\le n,\ x_i=0\}|\pmod 2 .
```
A cell of level $`n`$ and type $`t`$ is the union of $`k_{n+1}`$ cells of level $`n+1`$ and type $`t`$ and one cell of level $`n+1`$ and type $`1-t`$.

*The measures.* Let
```math
l_n=\frac12\prod_{i=1}^n\frac1{k_i+1},\qquad e_n=\frac12\prod_{i=1}^n\frac1{k_i-1},\qquad r_n=\frac{l_n}{e_n}=\prod_{i=1}^n\frac{k_i-1}{k_i+1}.
```
The numbers $`r_n`$ are strictly decreasing. Since $`\sum1/k_i`$ converges, their limit $`\theta`$ is positive. Put
```math
a_n=l_n+\theta e_n,\qquad b_n=l_n-\theta e_n .
```
Then $`a_n\gt b_n\gt0`$, $`a_n\to0`$ and
```math
\frac{b_n}{a_n}=\frac{r_n-\theta}{r_n+\theta}\to0.\tag{1}
```
From $`l_n=(k_{n+1}+1)l_{n+1}`$ and $`e_n=(k_{n+1}-1)e_{n+1}`$ we get
```math
a_n=k_{n+1}a_{n+1}+b_{n+1},\qquad b_n=k_{n+1}b_{n+1}+a_{n+1}.\tag{2}
```
Also $`a_0+b_0=1`$. So there is a unique Borel probability measure $`\mu_+`$ on $`B`$ that gives measure $`a_n`$ to every cell of level $`n`$ and type 0, and measure $`b_n`$ to every cell of level $`n`$ and type 1. Similarly there is a unique Borel probability measure $`\mu_-`$ that gives $`b_n`$ to the cells of type 0 and $`a_n`$ to the cells of type 1. Both vanish on points, and $`\mu_+\ne\mu_-`$ because $`a_0\ne b_0`$. For a Borel set $`E\subset B`$ let
```math
v(E)=(\mu_+(E),\mu_-(E))\in\mathbb R^2 .
```
So $`v(c)=(a_n,b_n)`$ for a cell $`c`$ of level $`n`$ and type 0, and $`v(c)=(b_n,a_n)`$ for a cell of level $`n`$ and type 1.

*The group.* A permutation of the set of cells of level $`n`$ that preserves types defines a homeomorphism of $`B`$, which replaces the coordinates $`(x_0,\dots,x_n)`$ and does not change the other coordinates. Let $`\Lambda_n`$ be the finite group of all these homeomorphisms. An element of $`\Lambda_n`$ also permutes the cells of level $`n+1`$ and preserves their types. So $`\Lambda_n\le\Lambda_{n+1}`$. Let $`\Lambda=\bigcup_n\Lambda_n`$. This is a countable group. We use the following properties.

* (Λ1) $`v(gE)=v(E)`$ for $`g\in\Lambda`$ and Borel sets $`E\subset B`$.
* (Λ2) If $`g\in\Lambda`$ fixes $`x`$, then $`g`$ is the identity in a neighbourhood of $`x`$. Indeed, if $`g\in\Lambda_n`$, then $`g`$ maps the cell of level $`n`$ that contains $`x`$ to itself, and so it is the identity on this cell.
* (Λ3) Every orbit $`\Lambda x`$ is countable and dense in $`B`$. Indeed, let $`c`$ be a cell of level $`m`$. It contains cells of level $`m+1`$ of both types. One of them has the same type as the cell of level $`m+1`$ that contains $`x`$, and an element of $`\Lambda_{m+1}`$ maps the second cell to the first.

## 3. Clopen sets

For $`\gamma,\gamma'\in\mathbb R^2`$ we write $`\gamma\ll\gamma'`$ if both coordinates of $`\gamma`$ are strictly smaller than the coordinates of $`\gamma'`$. We have $`v(U)\gg0`$ for every nonempty open set $`U\subset B`$, because $`U`$ contains a cell. Let
```math
\Gamma_n=\mathbb Z(a_n,b_n)+\mathbb Z(b_n,a_n),\qquad\Gamma=\bigcup_n\Gamma_n .
```
By (2), $`\Gamma_n\subset\Gamma_{n+1}`$. So $`\Gamma`$ is a subgroup of $`\mathbb R^2`$. A clopen set $`U\subset B`$ is a finite union of cells of level $`n`$ for every sufficiently large $`n`$, and so $`v(U)\in\Gamma`$.

**Lemma 1.** (a) If $`U,V\subset B`$ are clopen and $`v(U)=v(V)`$, then $`gU=V`$ for some $`g\in\Lambda`$.

(b) Let $`V\subset B`$ be clopen and let $`\gamma\in\Gamma`$ with $`0\ll\gamma\ll v(V)`$. Then $`V`$ has a clopen subset $`U`$ with $`v(U)=\gamma`$.

*Proof.* If $`\gamma=(\gamma_1,\gamma_2)=p(a_n,b_n)+q(b_n,a_n)`$, then
```math
p=\frac{a_n\gamma_1-b_n\gamma_2}{a_n^2-b_n^2},\qquad q=\frac{a_n\gamma_2-b_n\gamma_1}{a_n^2-b_n^2}.\tag{3}
```
So $`p`$ and $`q`$ are determined by $`\gamma`$ and $`n`$.

(a) Choose $`n`$ such that $`U`$ and $`V`$ are unions of cells of level $`n`$. If $`U`$ consists of $`p`$ cells of type 0 and $`q`$ cells of type 1, then $`v(U)=p(a_n,b_n)+q(b_n,a_n)`$. So $`V`$ consists of the same numbers of cells of both types. Hence some element of $`\Lambda_n`$ maps $`U`$ to $`V`$.

(b) If $`\gamma\gg0`$, then by (1) and (3) the numbers $`p`$ and $`q`$ are positive for all large $`n`$. We apply this to $`\gamma`$ and to $`v(V)-\gamma`$. Let $`n`$ be so large that $`\gamma\in\Gamma_n`$, that $`V`$ is a union of cells of level $`n`$, say $`P`$ cells of type 0 and $`Q`$ cells of type 1, and that all four numbers are positive. Then $`\gamma=p(a_n,b_n)+q(b_n,a_n)`$ with integers $`0\lt p\lt P`$ and $`0\lt q\lt Q`$. Let $`U`$ be the union of $`p`$ cells of type 0 and $`q`$ cells of type 1 in $`V`$. $`\square`$

**Lemma 2.** For every $`a\in B`$ one can choose a partition $`B\setminus\{a\}=L_a\sqcup R_a`$ into two open sets such that the following holds.

(a) The point $`a`$ lies in the closure of $`L_a`$ and in the closure of $`R_a`$.

(b) $`v(L_a)\in\Gamma`$ and $`v(R_a)\in\Gamma`$.

(c) If $`g\in\Lambda`$ and $`a\in B`$, then $`ga`$ has a neighbourhood $`N`$ with $`N\cap gL_a=N\cap L_{ga}`$ and $`N\cap gR_a=N\cap R_{ga}`$.

*Proof.* First fix one point $`a`$. Let $`N_n`$ be the cell of level $`n`$ that contains $`a`$. We choose cells $`c_0,c_1,\dots`$ that do not contain $`a`$ and integers $`0=n_0\lt n_1\lt\dots`$ such that for all $`j`$
```math
c_j\subset N_{n_j},\qquad c_j\cap N_{n_{j+1}}=\varnothing,\qquad v(N_{n_{j+1}})\ll v(c_j).
```
This is possible: given $`n_j`$, choose any cell $`c_j\subset N_{n_j}`$ with $`a\notin c_j`$, and then choose $`n_{j+1}`$ large enough. We have $`v(c_{j+1})\le v(N_{n_{j+1}})\ll v(c_j)`$ in both coordinates. By Lemma 1(b), $`c_j`$ has a clopen subset $`O_j`$ with $`v(O_j)=v(c_j)-v(c_{j+1})`$. Both $`O_j`$ and $`c_j\setminus O_j`$ are nonempty. Let
```math
L_a=\bigcup_jO_j,\qquad R_a=B\setminus(L_a\cup\{a\}).
```
The set $`L_a`$ is open. Every point $`x\ne a`$ has a neighbourhood that is disjoint from some $`N_{n_j}`$, and so this neighbourhood meets only finitely many of the clopen sets $`O_i`$. Hence $`R_a`$ is open. Both sets have the point $`a`$ in their closure, because $`O_j\subset L_a\cap N_{n_j}`$, and $`c_j\setminus O_j\subset R_a\cap N_{n_j}`$ since the cells $`c_i`$ are pairwise disjoint. Moreover $`v(L_a)=\sum_j(v(c_j)-v(c_{j+1}))=v(c_0)\in\Gamma`$ and $`v(R_a)=v(B)-v(L_a)\in\Gamma`$.

Now choose one point $`a`$ in each orbit of $`\Lambda`$ and define $`L_a`$ and $`R_a`$ as above. For every other point $`b`$ of the orbit choose $`g_b\in\Lambda`$ with $`b=g_ba`$, and put $`g_a=1`$. Let $`L_b=g_bL_a`$ and $`R_b=g_bR_a`$. By (Λ1), (a) and (b) hold for $`b`$. Let $`g\in\Lambda`$ and $`b'=gb`$. The element $`g_{b'}^{-1}gg_b`$ fixes $`a`$. By (Λ2) it is the identity in a neighbourhood of $`a`$. So $`gg_b`$ and $`g_{b'}`$ agree in a neighbourhood of $`a`$. Hence $`gL_b=gg_bL_a`$ and $`L_{b'}=g_{b'}L_a`$ agree in a neighbourhood of $`b'`$, and similarly for $`R`$. This is (c). $`\square`$

We fix these partitions for the rest of the proof. If $`N`$ is a clopen neighbourhood of $`a`$, then $`L_a\setminus N=(L_a\cup\{a\})\setminus N`$ is open and closed. So $`v(L_a\setminus N)\in\Gamma`$ and
```math
v(L_a\cap N)=v(L_a)-v(L_a\setminus N)\in\Gamma,\qquad v(R_a\cap N)\in\Gamma .\tag{4}
```

## 4. Splitting points

Let $`A\subset B`$ be a $`\Lambda`$-invariant set. It may be empty. Let $`X=X_A`$ be the set of all pairs $`(b,\varepsilon)\in B\times\{0,1\}^A`$ such that for all $`a\in A\setminus\{b\}`$
```math
\varepsilon_a=0\ \text{ if } b\in L_a,\qquad \varepsilon_a=1\ \text{ if } b\in R_a .
```
Let $`\pi:X\to B`$ be the projection to the first coordinate. If $`b\notin A`$, then there is exactly one point of $`X`$ over $`b`$, which we call $`\hat b`$. If $`a\in A`$, then there are exactly two points over $`a`$. We call them $`a_L`$, where $`\varepsilon_a=0`$, and $`a_R`$, where $`\varepsilon_a=1`$.

**Lemma 3.** (a) $`X`$ is a compact Hausdorff space with a basis of clopen sets. It is first countable. If $`x\in B\setminus A`$, then the sets $`\pi^{-1}(N)`$, where $`N`$ is a clopen neighbourhood of $`x`$, form a basis of neighbourhoods of $`\hat x`$. If $`a\in A`$, then the sets $`\{a_L\}\cup\pi^{-1}(N\cap L_a)`$ and $`\{a_R\}\cup\pi^{-1}(N\cap R_a)`$, where $`N`$ is a clopen neighbourhood of $`a`$, form bases of neighbourhoods of $`a_L`$ and $`a_R`$. All these sets are clopen.

(b) If $`D\subset B\setminus A`$ is dense in $`B`$, then the set of all $`\hat x`$ with $`x\in D`$ is dense in $`X`$.

(c) Every $`g\in\Lambda`$ defines a homeomorphism $`\hat g`$ of $`X`$ with $`\pi\hat g=g\pi`$, namely $`\hat g(\hat x)=\widehat{gx}`$ for $`x\in B\setminus A`$, and $`\hat g(a_L)=(ga)_L`$ and $`\hat g(a_R)=(ga)_R`$ for $`a\in A`$.

*Proof.* (a) Let $`(b,\varepsilon)\in B\times\{0,1\}^A`$ be a point outside $`X`$. Then there is $`a\in A\setminus\{b\}`$ for which the condition fails. Since $`L_a`$ and $`R_a`$ are open, the condition for this $`a`$ also fails for all $`(b',\varepsilon')`$ with $`\varepsilon'_a=\varepsilon_a`$ and $`b'`$ close to $`b`$. So $`X`$ is closed in $`B\times\{0,1\}^A`$. Hence it is compact, Hausdorff and has a basis of clopen sets.

The sets $`\pi^{-1}(N)`$ are clopen. For $`a\in A`$ the set of all points of $`X`$ with $`\varepsilon_a=0`$ is clopen and equal to $`\{a_L\}\cup\pi^{-1}(L_a)`$. So the sets in (a) are clopen. Consider a point $`z=(b,\varepsilon)\in X`$ and a coordinate $`a\in A`$. If $`a\ne b`$, then $`\varepsilon'_a=\varepsilon_a`$ for all points $`(b',\varepsilon')`$ of $`X`$ with $`b'`$ close to $`b`$. If $`a=b`$ and $`\varepsilon_a=0`$, then $`\varepsilon'_a=\varepsilon_a`$ on $`\{a_L\}\cup\pi^{-1}(L_a)`$, and similarly for $`\varepsilon_a=1`$. By the definition of the product topology the sets in (a) form bases of neighbourhoods. We can take for $`N`$ the cells that contain the point. So $`X`$ is first countable.

(b) Every nonempty open subset of $`X`$ contains a set $`\pi^{-1}(U)`$ with $`U`$ nonempty and open in $`B`$. This follows from (a) and Lemma 2(a).

(c) The map $`\hat g`$ is bijective, with inverse $`\widehat{g^{-1}}`$. For $`x\in B\setminus A`$ it maps $`\pi^{-1}(N)`$ to $`\pi^{-1}(gN)`$. For $`a\in A`$ it maps $`\{a_L\}\cup\pi^{-1}(N\cap L_a)`$ to $`\{(ga)_L\}\cup\pi^{-1}(gN\cap gL_a)`$. By Lemma 2(c) this is equal to $`\{(ga)_L\}\cup\pi^{-1}(gN\cap L_{ga})`$ if $`N`$ is small. The same holds for $`R`$. So $`\hat g`$ is open. The same is true for its inverse, and $`\hat g`$ is a homeomorphism. $`\square`$

**Lemma 4.** (a) Let $`V\subset X`$ be clopen. Then $`\pi(V)`$ is closed, and only finitely many points $`b\in B`$ have the property that $`\pi^{-1}(b)`$ meets both $`V`$ and $`X\setminus V`$.

(b) Let $`\mu`$ be a Borel probability measure on $`B`$ that vanishes on points. There is a unique Radon probability measure $`\hat\mu`$ on $`X`$ with $`\hat\mu(V)=\mu(\pi(V))`$ for all clopen sets $`V\subset X`$. It vanishes on points. If $`\mu\ne\mu'`$, then $`\hat\mu\ne\hat\mu'`$. If $`g\in\Lambda`$ preserves $`\mu`$, then $`\hat g`$ preserves $`\hat\mu`$.

*Proof.* (a) The set $`\pi(V)`$ is compact. We can write $`V=W_1\cup\dots\cup W_m`$ with sets $`W_i`$ from Lemma 3(a). If $`\pi^{-1}(b)`$ meets $`V`$ and $`X\setminus V`$, then it meets some $`W_i`$ and also $`X\setminus W_i`$. For each $`i`$ there is at most one such $`b`$.

(b) If $`V`$ and $`W`$ are disjoint clopen sets, then $`\pi(V)\cap\pi(W)`$ is finite by (a). So $`\mu(\pi(V\cup W))=\mu(\pi(V))+\mu(\pi(W))`$. Hence $`V\mapsto\mu(\pi(V))`$ is a finitely additive probability measure on the algebra of clopen sets. Since $`X`$ is compact and has a basis of clopen sets, it has a unique extension to a Radon probability measure. The sets in Lemma 3(a) have small measure if $`N`$ is small. So points have measure zero. We have $`\hat\mu(\pi^{-1}(N))=\mu(N)`$ for clopen $`N\subset B`$, and so $`\hat\mu`$ determines $`\mu`$. The last statement follows from $`\pi(\hat gV)=g\pi(V)`$. $`\square`$

## 5. The space is homogeneous

**Lemma 5.** Let $`A\subset B`$ be $`\Lambda`$-invariant and let $`x\ne y`$ be points of $`X=X_A`$. Then there is a homeomorphism $`h`$ of $`X`$ with $`h(x)=y`$ and $`h(y)=x`$ that preserves $`\hat\mu_+`$ and $`\hat\mu_-`$.

*Proof.* We call a clopen neighbourhood $`U`$ of a point $`z\in X`$ *good* if there are pairwise disjoint nonempty clopen sets $`U_0,U_1,\dots`$ in $`B`$ with
```math
U\setminus\{z\}=\bigsqcup_{k\ge0}\pi^{-1}(U_k)\qquad\text{and}\qquad v(U):=\sum_{k\ge0}v(U_k)\in\Gamma .
```
If $`W`$ is any open neighbourhood of $`z`$, then the compact set $`U\setminus W`$ is covered by the pairwise disjoint open sets $`\pi^{-1}(U_k)`$. So

* (5) for every neighbourhood $`W`$ of $`z`$ we have $`\pi^{-1}(U_k)\subset W`$ for all but finitely many $`k`$.

*Every point has arbitrarily small good neighbourhoods.* Let $`N_n`$ be the cell of level $`n`$ that contains $`\pi(z)`$. If $`z=\hat b`$ with $`b\in B\setminus A`$, then $`\pi^{-1}(N_n)`$ is good. We can take $`U_k=N_{n+k}\setminus N_{n+k+1}`$, and the sum of the $`v(U_k)`$ is $`v(N_n)`$. If $`z=a_L`$ with $`a\in A`$, then $`\{a_L\}\cup\pi^{-1}(N_n\cap L_a)`$ is good. We can take $`U_k=L_a\cap(N_{n_k}\setminus N_{n_{k+1}})`$ with suitable integers $`n=n_0\lt n_1\lt\dots`$ such that these sets are nonempty, which exist by Lemma 2(a). These sets are clopen, as noted before (4), and the sum of the $`v(U_k)`$ is $`v(L_a\cap N_n)\in\Gamma`$. The case $`z=a_R`$ is similar.

*Good neighbourhoods with given value.* Let $`U`$ be a good neighbourhood of $`z`$ and let $`\gamma\in\Gamma`$ with $`0\ll\gamma\ll v(U)`$. Then there is a good neighbourhood $`U'\subset U`$ of $`z`$ with $`v(U')=\gamma`$. To see this, choose $`K\ge1`$ such that $`\rho=\sum_{k\ge K}v(U_k)\ll\gamma`$, and let $`S=U_0\cup\dots\cup U_{K-1}`$. Then $`\rho=v(U)-v(S)\in\Gamma`$ and $`0\ll\gamma-\rho\ll v(S)`$. By Lemma 1(b) there is a clopen set $`S'\subset S`$ with $`v(S')=\gamma-\rho`$. Let $`U'=U\setminus\pi^{-1}(S\setminus S')`$. This is a clopen neighbourhood of $`z`$, and it is good with the sets $`S',U_K,U_{K+1},\dots`$.

*Two sequences.* Choose disjoint good neighbourhoods $`U`$ of $`x`$ and $`V`$ of $`y`$. By the previous step we may suppose that $`v(U)=v(V)=\gamma`$, because we can take for $`\gamma`$ the value of a sufficiently small cell. Let $`U_k`$ and $`V_k`$ be the corresponding clopen sets in $`B`$ and put
```math
u_m=\sum_{k\ge m}v(U_k),\qquad v_m=\sum_{k\ge m}v(V_k).
```
These elements of $`\Gamma`$ satisfy $`u_0=v_0=\gamma`$ and $`u_m,v_m\gg0`$, and they converge to 0. So we can choose integers $`0=m_0\lt m_1\lt\dots`$ and $`0=n_0\lt n_1\lt\dots`$ such that the sequence
```math
s_0=\gamma,\quad s_1=u_{m_1},\quad s_2=v_{n_1},\quad s_3=u_{m_2},\quad s_4=v_{n_2},\ \dots
```
satisfies $`s_0\gg s_1\gg s_2\gg\dots`$. So $`s_{2i-1}=u_{m_i}`$ and $`s_{2i}=v_{n_i}`$ for $`i\ge1`$.

We claim that there are partitions
```math
\bigcup_kU_k=\bigsqcup_{i\ge0}C_i,\qquad\bigcup_kV_k=\bigsqcup_{i\ge0}C'_i
```
into clopen sets with $`v(C_i)=v(C'_i)=s_i-s_{i+1}`$ such that each $`U_k`$ and each $`V_k`$ meets only finitely many of these sets, and for every $`K`$ all but finitely many $`C_i`$ are contained in $`\bigcup_{k\ge K}U_k`$ and all but finitely many $`C'_i`$ are contained in $`\bigcup_{k\ge K}V_k`$. For the first partition let $`C_0=U_0\cup\dots\cup U_{m_1-1}`$. Its value is $`u_0-u_{m_1}=s_0-s_1`$. For $`i\ge1`$ the set $`U_{m_i}\cup\dots\cup U_{m_{i+1}-1}`$ has the value $`s_{2i-1}-s_{2i+1}`$, which is the sum of $`s_{2i-1}-s_{2i}\gg0`$ and $`s_{2i}-s_{2i+1}\gg0`$. By Lemma 1(b) it is the disjoint union of clopen sets $`C_{2i-1}`$ and $`C_{2i}`$ with these values. For the second partition and $`i\ge0`$ the set $`V_{n_i}\cup\dots\cup V_{n_{i+1}-1}`$ has the value $`s_{2i}-s_{2i+2}`$, and it is the disjoint union of clopen sets $`C'_{2i}`$ and $`C'_{2i+1}`$ with the values $`s_{2i}-s_{2i+1}`$ and $`s_{2i+1}-s_{2i+2}`$.

*The homeomorphism.* By Lemma 1(a) there are $`g_i\in\Lambda`$ with $`g_iC_i=C'_i`$. Let $`h`$ be equal to $`\hat g_i`$ on $`\pi^{-1}(C_i)`$ and to $`\hat g_i^{-1}`$ on $`\pi^{-1}(C'_i)`$ for all $`i`$. Let $`h(x)=y`$ and $`h(y)=x`$, and let $`h`$ be the identity on $`X\setminus(U\cup V)`$. Then $`h`$ is a bijection and $`h=h^{-1}`$. It is continuous at all points other than $`x`$ and $`y`$, because the sets $`\pi^{-1}(C_i)`$, $`\pi^{-1}(C'_i)`$ and $`X\setminus(U\cup V)`$ are open. Let $`W`$ be a neighbourhood of $`y`$. By (5) and the properties of the partition, $`\pi^{-1}(C'_i)\subset W`$ for all but finitely many $`i`$. So $`h^{-1}(W)`$ contains $`x`$ and all but finitely many of the clopen sets $`\pi^{-1}(C_i)`$. The complement in $`U`$ of the union of $`\{x\}`$ and these sets is a finite union of clopen sets. So $`h^{-1}(W)`$ contains a neighbourhood of $`x`$. Hence $`h`$ is continuous at $`x`$, and in the same way at $`y`$. So $`h`$ is a homeomorphism.

The maps $`\hat g_i`$ preserve $`\hat\mu_+`$ and $`\hat\mu_-`$ by (Λ1) and Lemma 4(b), and points have measure zero. So $`h`$ preserves both measures. $`\square`$

*Proof of Theorem 2.* Let $`A=\varnothing`$. Then $`X_A=B`$, and $`\hat\mu_\pm=\mu_\pm`$. The space $`B`$ is homeomorphic to the Cantor set. By Lemma 5 the group of homeomorphisms that preserve $`\mu_+`$ and $`\mu_-`$ is transitive. $`\square`$

## 6. The choice of the set A

Let $`Q\subset B`$ be an orbit of $`\Lambda`$. By (Λ3) it is countable and dense. For a map $`\delta:Q\to B`$ let $`\mathrm{Dom}_\delta`$ be the set of all $`x\in B`$ for which the limit
```math
f_\delta(x)=\lim_{q\to x,\ q\in Q\setminus\{x\}}\delta(q)
```
exists in $`B`$. Fix a metric on $`B`$. By compactness $`x\in\mathrm{Dom}_\delta`$ if and only if for every $`\eta\gt0`$ there is an open neighbourhood $`O`$ of $`x`$ such that $`\delta(O\cap Q\setminus\{x\})`$ has diameter at most $`\eta`$. If $`O`$ is such a neighbourhood of $`x`$ and $`x'\in O\setminus\{x\}`$, then $`O\setminus\{x\}`$ is such a neighbourhood of $`x'`$. So for each $`\eta`$ the set of all points $`x`$ that have such a neighbourhood is open, and $`\mathrm{Dom}_\delta`$ is a $`G_\delta`$ set. The same argument shows that the function $`f_\delta:\mathrm{Dom}_\delta\to B`$ is continuous. So
```math
M_\delta=\{x\in\mathrm{Dom}_\delta:f_\delta(x)\notin\Lambda x\}=\mathrm{Dom}_\delta\setminus\bigcup_{g\in\Lambda}\{x\in\mathrm{Dom}_\delta:f_\delta(x)=gx\}
```
is a Borel set. Let $`\mathfrak c`$ be the cardinality of the continuum.

**Lemma 6.** There is a $`\Lambda`$-invariant set $`A\subset B\setminus Q`$ with the following properties.

(a) Every Borel subset of $`B`$ that is contained in $`A`$ is countable.

(b) If $`\delta:Q\to B`$ is a map such that $`M_\delta`$ is uncountable and all sets $`f_\delta^{-1}(b)`$, $`b\in B`$, are countable, then there is a point $`a\in A\cap M_\delta`$ with $`f_\delta(a)\notin A`$.

*Proof.* There are $`\mathfrak c`$ maps $`\delta:Q\to B`$ and $`\mathfrak c`$ nonempty perfect subsets of $`B`$. Let $`(\delta_\xi)_{\xi\lt\mathfrak c}`$ and $`(P_\xi)_{\xi\lt\mathfrak c}`$ be enumerations of them. We construct $`\Lambda`$-invariant sets $`A_\xi,N_\xi\subset B`$ for $`\xi\le\mathfrak c`$ that increase with $`\xi`$, such that $`A_\xi\cap N_\xi=\varnothing`$ and $`|A_\xi\cup N_\xi|\le|\xi|+\aleph_0`$. Let $`A_0=\varnothing`$ and $`N_0=Q`$. For limit ordinals we take unions. Let $`\xi\lt\mathfrak c`$ and suppose that $`A_\xi`$ and $`N_\xi`$ are defined.

Since $`|P_\xi|=\mathfrak c\gt|A_\xi|`$, there is a point $`p\in P_\xi\setminus A_\xi`$. Let $`N'=N_\xi\cup\Lambda p`$. This is disjoint from $`A_\xi`$. Let $`f=f_{\delta_\xi}`$. If there is a point $`a\in M_{\delta_\xi}\setminus N'`$ with $`f(a)\notin A_\xi`$, then choose one and let
```math
A_{\xi+1}=A_\xi\cup\Lambda a,\qquad N_{\xi+1}=N'\cup\Lambda f(a).
```
These sets are disjoint. Indeed, $`\Lambda a\cap N'=\varnothing`$ and $`A_\xi\cap\Lambda f(a)=\varnothing`$ since $`N'`$ and $`A_\xi`$ are $`\Lambda`$-invariant, and $`\Lambda a\cap\Lambda f(a)=\varnothing`$ since $`a\in M_{\delta_\xi}`$. If there is no such point, let $`A_{\xi+1}=A_\xi`$ and $`N_{\xi+1}=N'`$.

Let $`A=A_{\mathfrak c}`$ and $`N=N_{\mathfrak c}`$. These sets are disjoint and $`Q\subset N`$.

(a) An uncountable Borel set contains a nonempty perfect set, and every nonempty perfect set $`P_\xi`$ contains a point of $`N`$.

(b) Let $`\delta=\delta_\xi`$ and $`f=f_\delta`$. The uncountable Borel set $`M_\delta`$ has cardinality $`\mathfrak c`$. The set $`N'`$ in step $`\xi`$ and the set of all points $`a`$ with $`f(a)\in A_\xi`$ have cardinality at most $`|\xi|+\aleph_0\lt\mathfrak c`$. So in step $`\xi`$ there is a point $`a`$ as required, and for the chosen point we have $`a\in A`$ and $`f(a)\in N\subset B\setminus A`$. $`\square`$

## 7. Homeomorphisms of the space

From now on let $`A`$ be the set of Lemma 6 and $`X=X_A`$. By Lemma 3, $`X`$ is a zero-dimensional first countable compact Hausdorff space, and it is separable, because the points $`\hat q`$ with $`q\in Q`$ are dense in $`X`$.

**Proposition 7.** Let $`h`$ be a homeomorphism of $`X`$, and let $`\mu`$ be a $`\Lambda`$-invariant Borel probability measure on $`B`$ that vanishes on points. Then $`h`$ preserves $`\hat\mu`$.

*Proof.* Let $`\delta(q)=\pi(h(\hat q))`$ for $`q\in Q`$, and let $`f=f_\delta`$, $`\mathrm{Dom}=\mathrm{Dom}_\delta`$ and $`M=M_\delta`$.

*Step 1: the map f.* Let $`x\in B\setminus A`$. By Lemma 3(a), $`\hat q\to\hat x`$ if $`q\in Q`$ converges to $`x`$. So $`x\in\mathrm{Dom}`$ and $`f(x)=\pi(h(\hat x))`$.

Let $`a\in A`$. The set $`Q\setminus\{a\}=Q`$ is the union of $`Q\cap L_a`$ and $`Q\cap R_a`$, and $`a`$ lies in the closure of both sets by Lemma 2(a). If $`q\in Q\cap L_a`$ converges to $`a`$, then $`\hat q\to a_L`$ by Lemma 3(a), and so $`\delta(q)\to\pi(h(a_L))`$. Similarly $`\delta(q)\to\pi(h(a_R))`$ if $`q\in Q\cap R_a`$ converges to $`a`$. So $`a\in\mathrm{Dom}`$ if and only if $`\pi(h(a_L))=\pi(h(a_R))`$, and in this case $`f(a)`$ is this point. Then $`h(a_L)`$ and $`h(a_R)`$ are two different points over $`f(a)`$. This gives:

* (6) If $`a\in A\cap\mathrm{Dom}`$, then $`f(a)\in A`$, and $`h`$ maps $`\{a_L,a_R\}`$ onto $`\pi^{-1}(f(a))`$.

For every $`x\in\mathrm{Dom}`$ and every $`z\in\pi^{-1}(x)`$ we have $`h(z)\in\pi^{-1}(f(x))`$. Since $`h`$ is injective and $`\pi^{-1}(b)`$ has at most two points, we get:

* (7) For every $`b\in B`$ the set $`f^{-1}(b)`$ has at most two points. If it has two points, then $`b\in A`$.

*Step 2: f agrees with elements of the group.* By (6) there is no point $`a\in A\cap M`$ with $`f(a)\notin A`$. By (7) and Lemma 6(b) the set $`M`$ is countable. The set $`B\setminus\mathrm{Dom}`$ is Borel, and by Step 1 it is contained in $`A`$. So it is countable by Lemma 6(a). Let $`E=\mathrm{Dom}\setminus M`$. The set $`B\setminus E`$ is countable. For every $`x\in E`$ there is $`g\in\Lambda`$ with $`f(x)=gx`$. So $`E`$ is the disjoint union of Borel sets $`E_g`$, $`g\in\Lambda`$, such that $`f(x)=gx`$ for $`x\in E_g`$.

If $`g\ne g'`$, then by (7) the set $`gE_g\cap g'E_{g'}`$ is contained in $`A`$: a point $`b`$ of it is the image under $`f`$ of a point of $`E_g`$ and of a point of $`E_{g'}`$. It is a Borel set. So it is countable by Lemma 6(a). Hence the sets $`gE_g`$ are disjoint up to sets of $`\mu`$-measure zero. Their union has measure
```math
\sum_g\mu(gE_g)=\sum_g\mu(E_g)=\mu(E)=1 .
```
So for every Borel set $`S\subset B`$
```math
\mu(f^{-1}(S))=\sum_g\mu(E_g\cap g^{-1}S)=\sum_g\mu(gE_g\cap S)=\mu(S).\tag{8}
```

*Step 3: back to X.* Let $`V\subset X`$ be clopen and let $`V'=h^{-1}(V)`$. We compare the sets $`\pi(V')`$ and $`f^{-1}(\pi(V))`$. Let $`F`$ be the finite set of all $`b\in B`$ such that $`\pi^{-1}(b)`$ meets $`V`$ and $`X\setminus V`$. Let $`x\in\mathrm{Dom}`$ with $`f(x)\notin F`$. For all $`z\in\pi^{-1}(x)`$ we have $`h(z)\in\pi^{-1}(f(x))`$, and this set is contained in $`V`$ or in $`X\setminus V`$. So $`x\in\pi(V')`$ if and only if $`f(x)\in\pi(V)`$. Hence the symmetric difference of $`\pi(V')`$ and $`f^{-1}(\pi(V))`$ is contained in $`(B\setminus\mathrm{Dom})\cup f^{-1}(F)`$. This set is countable by Step 2 and (7). By (8)
```math
\hat\mu(h^{-1}(V))=\mu(\pi(V'))=\mu(f^{-1}(\pi(V)))=\mu(\pi(V))=\hat\mu(V).
```
A Radon measure on $`X`$ is determined by its values on clopen sets. So $`h`$ preserves $`\hat\mu`$. $`\square`$

*Proof of Theorem 1.* Any two points of $`X`$ are exchanged by a homeomorphism, by Lemma 5. By Proposition 7 all homeomorphisms of $`X`$ preserve $`\hat\mu_+`$ and $`\hat\mu_-`$. These measures are different by Lemma 4(b). So all measures in the segment between them are invariant.

Conversely, let $`\nu`$ be a Radon probability measure on $`X`$ that is invariant under all homeomorphisms. All points of $`X`$ have the same measure and $`X`$ is infinite, so $`\nu`$ vanishes on points. Let $`\mu`$ be the image of $`\nu`$ under $`\pi`$. It vanishes on points, and it is $`\Lambda`$-invariant since $`\pi\hat g=g\pi`$. For a clopen set $`V\subset X`$ the set $`\pi^{-1}(\pi(V))\setminus V`$ is finite by Lemma 4(a), so $`\nu(V)=\mu(\pi(V))`$. Hence $`\nu=\hat\mu`$. The group $`\Lambda_n`$ is transitive on the cells of level $`n`$ with a given type. Let $`\alpha_n`$ and $`\beta_n`$ be the measures $`\mu(c)`$ of the cells $`c`$ of level $`n`$ and type 0 and 1. As in (2),
```math
\alpha_n=k_{n+1}\alpha_{n+1}+\beta_{n+1},\qquad\beta_n=k_{n+1}\beta_{n+1}+\alpha_{n+1},\qquad\alpha_0+\beta_0=1 .
```
Adding and subtracting gives $`\alpha_n+\beta_n=2l_n`$ and $`\alpha_n-\beta_n=2se_n`$ with $`s=\alpha_0-\beta_0`$. Since $`\alpha_n,\beta_n\ge0`$, we have $`|s|\le l_n/e_n=r_n`$ for all $`n`$, and so $`|s|\le\theta`$. For $`\mu_+`$ and $`\mu_-`$ the corresponding numbers are $`s=\theta`$ and $`s=-\theta`$. So
```math
\mu=\frac{\theta+s}{2\theta}\,\mu_++\frac{\theta-s}{2\theta}\,\mu_- ,
```
and $`\nu=\hat\mu`$ lies in the segment between $`\hat\mu_+`$ and $`\hat\mu_-`$. $`\square`$

## 8. Remarks

1. The space $`X`$ of Theorem 1 is not metrizable. Otherwise it would be homeomorphic to the Cantor set, since it is zero-dimensional and has no isolated points. But no probability measure on the Cantor set is invariant under all homeomorphisms, because all its nonempty clopen subsets are homeomorphic. We do not know the answer to Problem 442Z for metrizable spaces.

2. Groups of homeomorphisms of the Cantor set that preserve given measures have been studied by E. Akin ([*Good measures on Cantor space*](https://doi.org/10.1090/S0002-9947-04-03524-X), Trans. Amer. Math. Soc. 357 (2005), 2681–2722) for one measure, and by T. Ibarlucía and J. Melleray ([*Dynamical simplices and minimal homeomorphisms*](https://arxiv.org/abs/1511.09280)) for sets of measures. Lemma 1(b) is a typical condition in this theory.

3. E. van Douwen ([*A compact space with a measure that knows which sets are homeomorphic*](https://doi.org/10.1016/0001-8708%2884%2990049-5), Adv. Math. 52 (1984), 1–33) constructed a homogeneous compact space with a nonzero measure that is invariant under all homeomorphisms and is unique up to a constant factor. Transfinite recursions as in Lemma 6, which leave only homeomorphisms that are close to a prescribed group, are a classical method.
