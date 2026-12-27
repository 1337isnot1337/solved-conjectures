# Thin subsets of groups of cardinality ℵ₁

This note answers Problem 6.10 of T. Banakh and I. Protasov, [*Set-Theoretical Problems in Asymptology*](https://arxiv.org/pdf/2004.01979v5#page=17).

## 1. Statement

Let $`G`$ be a group and $`n\ge1`$. A subset $`T\subseteq G`$ is *$`n`$-thin* if for every finite $`F\subseteq G`$ all but finitely many $`x\in T`$ satisfy $`|(\{x\}\cup Fx)\cap T|\le n`$. A 1-thin set is called *thin*. This is the definition of the source for the finitary coarse structure of $`G`$, whose entourages are contained in sets $`\{(x,y):y\in Fx\}`$ with $`F`$ finite. If one uses $`xF`$ in place of $`Fx`$, replace $`T`$ by $`T^{-1}`$.

Problem 6.10 asks: *Let $`G`$ be a group of cardinality $`\aleph_1`$ endowed with the finitary coarse group structure. Can every $`n`$-thin subset of $`G`$ be partitioned into $`n`$ thin subsets?* The source notes that this is so if $`G`$ is abelian.

**Theorem 1 (ZFC).** There is a group $`G`$ of cardinality $`\aleph_1`$ such that for every $`n\ge2`$ the group $`G\times\mathbb Z`$ has an $`n`$-thin subset that is not a union of $`n`$ thin subsets. For $`n=2`$ the group $`G`$ itself has such a subset.

So the answer is no for every $`n\ge2`$. For $`n=1`$ there is nothing to ask.

**What was known.** I. Protasov and S. Slobodianiuk, [*Thin subsets of groups*](https://arxiv.org/abs/1308.1497v1), prove that every $`n`$-thin subset of a group of cardinality $`\aleph_m`$ is a union of at most $`n^{m+1}`$ thin subsets. So $`n`$ thin subsets suffice in a countable group, and $`n^2`$ suffice in a group of cardinality $`\aleph_1`$. The same paper contains an example of G. Bergman, a group of cardinality $`\aleph_2`$ with a 2-thin subset that is not a union of two thin subsets. The question here is about the cardinal between these two cases.

**(1.1)** For $`t\in G`$ let $`E_t=\{x\in T:tx\in T\}`$. The set $`T`$ is 2-thin if and only if $`E_t\cap E_{t'}`$ is finite for all different $`t,t'\in G\setminus\{1\}`$. It is thin if and only if $`E_t`$ is finite for all $`t\in G\setminus\{1\}`$. This is clear, because a finite $`F`$ has only finitely many pairs of elements.

## 2. The group

**Lemma 2.1.** There are injections $`\varphi_\eta:\eta\to\omega`$ for $`\eta\lt\omega_1`$ such that for all $`\eta\lt\mu\lt\omega_1`$ the set $`\{\xi\lt\eta:|\varphi_\eta(\xi)-\varphi_\mu(\xi)|\le1\}`$ is finite.

*Proof.* We use recursion on $`\mu`$. Let $`\varphi_\eta`$ be given for $`\eta\lt\mu`$. Since $`\mu`$ is countable we can list its elements in a sequence $`\xi_0,\xi_1,\ldots`$ without repetition, and we can list the ordinals $`\eta\lt\mu`$ as $`\eta_0,\eta_1,\ldots`$. Choose $`\varphi_\mu(\xi_k)`$ greater than $`\varphi_\mu(\xi_j)`$ for all $`j\lt k`$ and greater than $`\varphi_{\eta_l}(\xi_k)+1`$ for all $`l\le k`$ with $`\xi_k\lt\eta_l`$. Then $`\varphi_\mu`$ is injective. For $`\eta=\eta_l`$ the inequality $`|\varphi_\eta(\xi_k)-\varphi_\mu(\xi_k)|\le1`$ can hold only for $`k\lt l`$. ∎

Let $`\mathbb F`$ be the free group with free generators $`h_k,s_k`$ $`(k\lt\omega)`$ and $`a_\xi,p_\xi`$ $`(\xi\lt\omega_1)`$. For $`\eta\lt\omega_1`$ let
```math
A_\eta=\langle h_{\varphi_\eta(\xi)}a_\xi:\xi\lt\eta\rangle,\qquad B_\eta=\langle s_{\varphi_\eta(\xi)}:\xi\lt\eta\rangle .
```
There is an automorphism of $`\mathbb F`$ that sends $`a_\xi`$ to $`h_{\varphi_\eta(\xi)}a_\xi`$ for $`\xi\lt\eta`$ and fixes the other generators. So the given generators of $`A_\eta`$ are free generators. The same holds for $`B_\eta`$, because $`\varphi_\eta`$ is injective. Hence there is an isomorphism $`A_\eta\to B_\eta`$ with $`h_{\varphi_\eta(\xi)}a_\xi\mapsto s_{\varphi_\eta(\xi)}`$. Let $`G`$ be the HNN extension of $`\mathbb F`$ with stable letters $`b_\eta`$ $`(\eta\lt\omega_1)`$ and the relations
```math
b_\eta\,h_{\varphi_\eta(\xi)}a_\xi\,b_\eta^{-1}=s_{\varphi_\eta(\xi)}\qquad(\xi\lt\eta\lt\omega_1).
```
It has cardinality $`\aleph_1`$. The group $`\mathbb F`$ is a subgroup of $`G`$, and we have Britton's lemma. Let $`g=w_0b_{\eta_1}^{\varepsilon_1}w_1\cdots b_{\eta_m}^{\varepsilon_m}w_m`$ with $`m\ge1`$, $`w_i\in\mathbb F`$ and $`\varepsilon_i=\pm1`$. If $`g\in\mathbb F`$, then the word contains a part $`b_\eta wb_\eta^{-1}`$ with $`w\in A_\eta`$ or a part $`b_\eta^{-1}wb_\eta`$ with $`w\in B_\eta`$.

**(2.2)** We need two consequences. Let $`u,v,w,w'\in\mathbb F`$.

1. $`b_\eta u\notin\mathbb F`$. If $`b_\eta u=b_\mu v`$, then $`\eta=\mu`$ and $`u=v`$.
2. $`b_\mu wb_\eta^{-1}`$ is in $`\mathbb F`$ only if $`\mu=\eta`$ and $`w\in A_\eta`$. If it is not in $`\mathbb F`$ and $`b_\mu wb_\eta^{-1}=b_{\mu'}w'b_{\eta'}^{-1}`$, then $`\mu=\mu'`$, $`\eta=\eta'`$ and $`w=w'`$.

*Proof.* 1. If $`\eta\ne\mu`$, then $`b_\mu^{-1}b_\eta uv^{-1}\ne1`$ by Britton's lemma. 2. The first claim is Britton's lemma. For the second suppose that $`\mu\ne\mu'`$. If $`\eta\neq\eta'`$, then $`b_{\mu'}^{-1}b_\mu wb_\eta^{-1}b_{\eta'}\notin\mathbb F`$ by Britton's lemma, since $`b_\mu wb_\eta^{-1}`$ is not one of the forbidden parts. If $`\eta=\eta'`$, then $`b_{\mu'}^{-1}b_\mu w\notin\mathbb F`$ for the same reason. In both cases the element would have to be $`w'\in\mathbb F`$. So $`\mu=\mu'`$. Then $`wb_\eta^{-1}=w'b_{\eta'}^{-1}`$, and 1 applied to the inverses gives the rest. ∎

## 3. The set

For $`\xi\lt\omega_1`$ define $`\pi_\xi(0)=p_\xi`$ and
```math
\pi_\xi(2k+1)=a_\xi\,\pi_\xi(2k),\qquad\pi_\xi(2k+2)=h_k\,\pi_\xi(2k+1)\qquad(k\lt\omega).
```
So $`\pi_\xi(2k)=h_{k-1}a_\xi\cdots h_1a_\xi h_0a_\xi p_\xi`$. This is a reduced word without negative exponents, and so is $`\pi_\xi(2k+1)`$. The length of $`\pi_\xi(i)`$ is $`i+1`$. For $`\xi\lt\eta\lt\omega_1`$ put $`k=\varphi_\eta(\xi)`$ and
```math
u_{\xi\eta}=\pi_\xi(2k),\qquad v_{\xi\eta}=\pi_\xi(2k+2)=h_ka_\xi u_{\xi\eta},\qquad y_{\xi\eta}=b_\eta u_{\xi\eta},\qquad z_{\xi\eta}=b_\eta v_{\xi\eta}.
```
By the relations of $`G`$ we have $`z_{\xi\eta}=s_k\,y_{\xi\eta}`$ for $`k=\varphi_\eta(\xi)`$. Let
```math
\Pi=\{\pi_\xi(i):\xi\lt\omega_1,\ i\lt\omega\},\qquad Y=\{y_{\xi\eta},z_{\xi\eta}:\xi\lt\eta\lt\omega_1\},\qquad T=\Pi\cup Y.
```
The elements $`\pi_\xi(i)`$ are pairwise different. By (2.2) the sets $`\Pi`$ and $`Y`$ are disjoint, and the elements $`y_{\xi\eta}`$, $`z_{\xi\eta}`$ are pairwise different.

**(3.1)** Let $`w=\pi_\zeta(j)\pi_\xi(i)^{-1}`$ with $`w\ne1`$. If $`w`$ is not one of the elements $`a_\xi^{\pm1}`$, $`h_k^{\pm1}`$, then $`w`$ determines $`\zeta,j,\xi,i`$. If $`w=a_\xi^{\varepsilon}`$ or $`w=h_k^{\varepsilon}`$ with $`\varepsilon=\pm1`$, then $`\zeta=\xi`$ and $`j=i+\varepsilon`$. In the first case $`\min(i,j)`$ is even, and in the second case $`\min(i,j)=2k+1`$.

*Proof.* If $`\zeta\ne\xi`$, then $`w`$ is reduced as written and contains $`p_\zeta p_\xi^{-1}`$. The parts before and after this place determine $`j`$ and $`i`$. Let $`\zeta=\xi`$ and $`j\gt i`$. Then $`w`$ is a positive word of length $`j-i`$, a part of the word $`\cdots h_1a_\xi h_0a_\xi`$. If its length is 1, it is $`a_\xi`$ or a letter $`h_k`$, and the claim is clear. If its length is at least 2, it contains $`a_\xi`$ and some $`h_k`$. The letter $`h_k`$ occurs only once in $`\cdots h_1a_\xi h_0a_\xi`$, so $`w`$ determines $`\xi`$, $`i`$ and $`j`$. If $`j\lt i`$, consider $`w^{-1}`$. ∎

**Proposition 3.2.** Let $`t\in G\setminus\{1\}`$. If $`t`$ is not one of the elements $`a_\xi^{\pm1},h_k^{\pm1},s_k^{\pm1},b_\eta^{\pm1}`$, then $`E_t`$ is finite. For these elements we have, up to finitely many points,
```math
\begin{aligned}
E_{a_\xi}&=\{\pi_\xi(2k):k\lt\omega\},& E_{a_\xi^{-1}}&=\{\pi_\xi(2k+1):k\lt\omega\},
\\ E_{h_k}&=\{\pi_\xi(2k+1):\xi\lt\omega_1\},& E_{h_k^{-1}}&=\{\pi_\xi(2k+2):\xi\lt\omega_1\},
\\ E_{s_k}&=\{y_{\xi\eta}:\varphi_\eta(\xi)=k\},& E_{s_k^{-1}}&=\{z_{\xi\eta}:\varphi_\eta(\xi)=k\},
\\ E_{b_\eta}&=\{u_{\xi\eta},v_{\xi\eta}:\xi\lt\eta\},& E_{b_\eta^{-1}}&=\{y_{\xi\eta},z_{\xi\eta}:\xi\lt\eta\}.
\end{aligned}
```

*Proof.* We consider $`x\in E_t`$ according to the positions of $`x`$ and $`tx`$.

*Case 1: $`x,tx\in\Pi`$.* Then $`t=\pi_\zeta(j)\pi_\xi(i)^{-1}`$ with $`x=\pi_\xi(i)`$. By (3.1) either $`t`$ determines $`x`$, or $`t`$ is $`a_\xi^{\pm1}`$ or $`h_k^{\pm1}`$ and $`x`$ is in the set given above.

*Case 2: $`x\in\Pi`$, $`tx\in Y`$.* Let $`x=\pi_\xi(i)`$ and $`tx=b_\eta\pi_\zeta(j)`$, where $`j\in\{2\varphi_\eta(\zeta),2\varphi_\eta(\zeta)+2\}`$. Then $`t=b_\eta w`$ with $`w=\pi_\zeta(j)\pi_\xi(i)^{-1}`$. By (2.2) $`t`$ determines $`\eta`$ and $`w`$. If $`w=1`$, then $`t=b_\eta`$ and $`x=\pi_\zeta(j)`$ is in the set given above. If $`w`$ is not one of $`1,a_\xi^{\pm1},h_k^{\pm1}`$, then it determines $`x`$. If $`w=a_\xi^{\pm1}`$, then $`w`$ determines $`\xi=\zeta`$, and there are at most two possibilities for $`j`$ and $`x`$. If $`w=h_k^{\pm1}`$, then $`j\in\{2k+1,2k+2\}`$. Since $`j`$ is even, $`j=2k+2`$ and $`\varphi_\eta(\zeta)\in\{k,k+1\}`$. As $`\varphi_\eta`$ is injective, there are at most two such $`\zeta`$. So for $`t\ne b_\eta`$ only finitely many $`x`$ arise.

*Case 3: $`x\in Y`$, $`tx\in\Pi`$.* This is Case 2 for $`t^{-1}`$ and $`tx`$.

*Case 4: $`x,tx\in Y`$.* Let $`x=b_\eta\pi_\xi(i)`$ and $`tx=b_\mu\pi_\zeta(j)`$. Then $`i\in\{2\varphi_\eta(\xi),2\varphi_\eta(\xi)+2\}`$, $`j\in\{2\varphi_\mu(\zeta),2\varphi_\mu(\zeta)+2\}`$, and $`t=b_\mu wb_\eta^{-1}`$ with $`w=\pi_\zeta(j)\pi_\xi(i)^{-1}`$. Since $`i`$ and $`j`$ are even, $`w`$ is not one of $`a_\xi^{\pm1},h_k^{\pm1}`$ by (3.1).

First let $`t\notin\mathbb F`$. By (2.2) $`t`$ determines $`\mu,\eta,w`$. If $`w\ne1`$, then $`w`$ determines $`\xi`$ and $`i`$, so $`t`$ determines $`x`$. Let $`w=1`$. Then $`\zeta=\xi`$, $`j=i`$ and $`\mu\ne\eta`$. So $`2\varphi_\eta(\xi)`$ and $`2\varphi_\mu(\xi)`$ differ by at most 2. By Lemma 2.1 there are only finitely many such $`\xi`$, hence finitely many $`x`$.

Now let $`t\in\mathbb F`$. By (2.2) $`\mu=\eta`$ and $`w\in A_\eta`$. The elements of $`A_\eta`$ are products of letters $`h_k^{\pm1}`$ and $`a_\xi^{\pm1}`$, so $`\zeta=\xi`$. Since $`t\ne1`$ we have $`i\ne j`$, so $`\{i,j\}=\{2k,2k+2\}`$ with $`k=\varphi_\eta(\xi)`$, and $`w=(h_ka_\xi)^{\pm1}`$. So $`t=s_k^{\pm1}`$ and $`x`$ is in the set given above. ∎

**Corollary 3.3.** $`T`$ is 2-thin.

*Proof.* By (1.1) and Proposition 3.2 we have to show that any two different sets in the list have finite intersection. The eight kinds of sets are subsets of $`\Pi`$ or of $`Y`$.

*In $`\Pi`$.* Two sets $`E_{a_\xi^{\pm1}}`$ with different $`\xi`$ are disjoint, and $`E_{a_\xi}\cap E_{a_\xi^{-1}}=\varnothing`$. Any two different sets among the $`E_{h_k}`$ and $`E_{h_k^{-1}}`$ are disjoint, since they belong to different positions $`i`$ in $`\pi_\xi(i)`$. A set $`E_{a_\xi^{\pm1}}`$ and a set $`E_{h_k^{\pm1}}`$ have at most one common point. $`E_{b_\eta}`$ contains at most two points $`\pi_\xi(i)`$ for each $`\xi`$, so it has finite intersection with $`E_{a_\xi^{\pm1}}`$. It contains no point $`\pi_\xi(i)`$ with $`i`$ odd, so it is disjoint from $`E_{h_k}`$. If $`\pi_\xi(2k+2)\in E_{b_\eta}`$, then $`\varphi_\eta(\xi)\in\{k,k+1\}`$, and there are at most two such $`\xi`$. So $`E_{b_\eta}\cap E_{h_k^{-1}}`$ is finite. If $`\eta\lt\mu`$ and $`\pi_\xi(i)\in E_{b_\eta}\cap E_{b_\mu}`$, then $`\xi\lt\eta`$ and $`|\varphi_\eta(\xi)-\varphi_\mu(\xi)|\le1`$. So this intersection is finite by Lemma 2.1.

*In $`Y`$.* The sets $`E_{s_k}`$ and $`E_{s_k^{-1}}`$ $`(k\lt\omega)`$ are pairwise disjoint, and so are the sets $`E_{b_\eta^{-1}}`$ $`(\eta\lt\omega_1)`$. As $`\varphi_\eta`$ is injective, $`E_{b_\eta^{-1}}`$ has at most one common point with each $`E_{s_k^{\pm1}}`$. ∎

## 4. The $`n`$-thin sets

Let $`n\ge2`$. For $`x\in T`$ let $`q(x)=n-1`$ if $`x=\pi_\xi(i)`$ with $`i`$ odd or $`x=y_{\xi\eta}`$, and let $`q(x)=1`$ if $`x=\pi_\xi(i)`$ with $`i`$ even or $`x=z_{\xi\eta}`$. Let
```math
T_n=\{(x,m):x\in T,\ 0\le m\lt q(x)\}\subset G\times\mathbb Z .
```
For $`n=2`$ this is $`T\times\{0\}`$.

**Lemma 4.1.** $`T_n`$ is $`n`$-thin in $`G\times\mathbb Z`$.

*Proof.* Let $`F\subset G\times\mathbb Z`$ be finite and let $`F_0`$ be the set of the first coordinates $`t\ne1`$ of elements of $`F`$. By Corollary 3.3 for all but finitely many $`x\in T`$ there is at most one $`t\in F_0`$ with $`tx\in T`$. By Proposition 3.2 we may also assume that such a $`t`$ is one of the elements $`a_\xi^{\pm1},h_k^{\pm1},s_k^{\pm1},b_\eta^{\pm1}`$ and that $`x`$ is in the corresponding set of the list. Then $`\{x,tx\}`$ is one of the pairs
```math
\{\pi_\xi(2k),\pi_\xi(2k+1)\},\quad\{\pi_\xi(2k+1),\pi_\xi(2k+2)\},\quad\{y_{\xi\eta},z_{\xi\eta}\},\quad\{u_{\xi\eta},y_{\xi\eta}\},\quad\{v_{\xi\eta},z_{\xi\eta}\}.
```
In the first four cases $`q(x)+q(tx)=n`$, and in the last case $`q(x)+q(tx)=2\le n`$. So for these $`x`$ and all $`m`$ the set $`\{(x,m)\}\cup F(x,m)`$ contains at most $`n`$ elements of $`T_n`$. ∎

**Proposition 4.2.** $`T_n`$ is not a union of $`n`$ thin subsets.

*Proof.* Suppose that it is. Then there is $`c:T_n\to\{1,\dots,n\}`$ such that for every $`g\in G\times\mathbb Z`$, $`g\ne1`$, there are only finitely many $`x\in T_n`$ with $`gx\in T_n`$ and $`c(gx)=c(x)`$. For $`x\in T`$ let $`C(x)=\{c(x,m):0\le m\lt q(x)\}`$. We use this for the finitely many elements $`g=(1,m)`$ with $`0\lt m\lt n`$, and for the elements $`g=(t,m)`$ with $`|m|\lt n`$ for a given $`t\in G\setminus\{1\}`$, and get

* $`|C(x)|=q(x)`$ for all but finitely many $`x\in T`$,
* for every $`t\ne1`$ the sets $`C(x)`$ and $`C(tx)`$ are disjoint for all but finitely many $`x\in E_t`$.

We say that $`x`$ and $`tx`$ are *good* for $`t`$ if $`|C(x)|=q(x)`$, $`|C(tx)|=q(tx)`$ and $`C(x)\cap C(tx)=\varnothing`$. For each $`t`$ this holds for all but finitely many $`x\in E_t`$. If the pair is good and $`q(x)+q(tx)=n`$, then $`C(tx)`$ is the complement of $`C(x)`$ in $`\{1,\dots,n\}`$.

*Step 1.* There are only countably many elements $`h_k`$. So for all but countably many $`\xi\lt\omega_1`$ the pairs $`\pi_\xi(2k+1),\pi_\xi(2k+2)`$ are good for all $`k\lt\omega`$. For each $`\xi`$ the pairs $`\pi_\xi(2k),\pi_\xi(2k+1)`$ are good for all but finitely many $`k`$, because $`\pi_\xi(2k+1)=a_\xi\pi_\xi(2k)`$. So for all but countably many $`\xi`$ there is $`N_\xi\lt\omega`$ such that both kinds of pairs are good for $`k\ge N_\xi`$. Then $`C(\pi_\xi(2k))`$ and $`C(\pi_\xi(2k+2))`$ are both the complement of $`C(\pi_\xi(2k+1))`$. Hence
```math
C(\pi_\xi(2k))=C(\pi_\xi(2k+2))\qquad\text{for }k\ge N_\xi .
```
There are $`N\lt\omega`$ and an uncountable set $`S\subseteq\omega_1`$ such that $`N_\xi`$ is defined and equal to $`N`$ for all $`\xi\in S`$.

*Step 2.* There are only countably many elements $`s_k`$. So for all but countably many $`\eta\lt\omega_1`$ the pairs $`y_{\xi\eta},z_{\xi\eta}`$ are good for all $`\xi\lt\eta`$. Choose such an $`\eta`$ for which $`S\cap\eta`$ is infinite. The pairs $`u_{\xi\eta},y_{\xi\eta}`$ and $`v_{\xi\eta},z_{\xi\eta}`$ are good for $`b_\eta`$ for all but finitely many $`\xi\lt\eta`$. Since $`\varphi_\eta`$ is injective, $`\varphi_\eta(\xi)\ge N`$ for all but finitely many $`\xi\lt\eta`$. So we can choose $`\xi\in S\cap\eta`$ such that all these pairs are good and $`k=\varphi_\eta(\xi)\ge N`$.

By Step 1 we have $`C(u_{\xi\eta})=C(v_{\xi\eta})`$. As $`C(u_{\xi\eta})`$ and $`C(z_{\xi\eta})`$ are both the complement of $`C(y_{\xi\eta})`$, they are equal too. So $`C(v_{\xi\eta})=C(z_{\xi\eta})`$, and this set is not empty. But the pair $`v_{\xi\eta},z_{\xi\eta}`$ is good, so $`C(v_{\xi\eta})\cap C(z_{\xi\eta})=\varnothing`$. This is a contradiction. ∎

Theorem 1 follows from Lemma 4.1 and Proposition 4.2. For $`n=2`$ we have $`T_2=T\times\{0\}`$, and $`T`$ is a 2-thin subset of $`G`$ that is not a union of two thin subsets.

**Remark.** The 2-thin set $`T`$ is a union of three thin subsets. Let $`c(\pi_\xi(i))\in\{1,2\}`$ be given by the parity of $`i`$, so that $`c(u_{\xi\eta})=c(v_{\xi\eta})=1`$, and let $`c(y_{\xi\eta})=2`$ and $`c(z_{\xi\eta})=3`$. By Proposition 3.2 the three colour classes are thin.
