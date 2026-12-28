# Groups containing all abelian groups of order p^m

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3503)

Let $`\mathcal F`$ be a finite set of finite groups. An *$`\mathcal F`$-cover* is a finite group that has a subgroup isomorphic to each member of $`\mathcal F`$. It is *minimum* if no $`\mathcal F`$-cover has smaller order. We write $`C_n`$ for the cyclic group of order $`n`$.

**Theorem 1.** Let $`q\ge3`$ and $`\mathcal F_q=\{C_{2^q},\ C_4^2,\ C_2^4\}`$. The minimum order of an $`\mathcal F_q`$-cover is $`2^{q+3}`$. The minimum order of an abelian $`\mathcal F_q`$-cover is $`2^{q+4}`$.

For $`q=3`$ the orders are 64 and 128. So a set of abelian $`2`$-groups need not have an abelian minimum cover. **This case was known.** The [`yachi/lean-playground` repository](https://github.com/yachi/lean-playground/commit/7f8fe60817bbf468b6f15fbadc0479735148366a) proved it in Lean on 6 November 2026, with the same set $`\mathcal F_3`$ and a group of order 64. That was the first answer we know of to [Question 7.2 of Cameron, Craven, Dorbidi, Harper and Sambale](https://arxiv.org/pdf/2311.15652v3#page=28) and to the abelian case of their Question 8.2. We found Theorem 1 later, without knowing that work, and use it here for Theorem 2.

For $`m\ge1`$ let $`f(m)=\sum_{i=1}^m\lfloor m/i\rfloor`$. The smallest abelian group that contains every abelian group of order $`2^m`$ is $`\prod_{i=1}^mC_{2^{\lfloor m/i\rfloor}}`$, of order $`2^{f(m)}`$ ([Corollary 7.6](https://arxiv.org/pdf/2311.15652v3#page=29) of the same paper).

**Theorem 2.** Let $`g(m)`$ be the exponent of the smallest power of 2 that is the order of a group containing every abelian group of order $`2^m`$.

- $`g(m)=f(m)`$ for $`m=1,2,3,5`$.
- $`g(4)=7=f(4)-1`$.
- $`g(m)\le f(m)-\lfloor m/6\rfloor`$ for every $`m\ge6`$.

A minimum cover of a set of $`2`$-groups has order a power of 2, because its Sylow $`2`$-subgroup is also a cover. So the set of all abelian groups of order $`2^m`$ has an abelian minimum cover exactly when $`m\in\{1,2,3,5\}`$. [Subproblem 2 of Problem 26](https://cameroncounts.github.io/web/problems/oldprob_sta.html) on Cameron's list asks: "Is it true that no smaller non-abelian group can contain all abelian groups of order $`p^m`$?" Theorem 2 shows that it is not true in general, and answers the question for $`p=2`$ and every $`m`$. For large primes it is true.

**Theorem 3.** Let $`p`$ be a prime and let $`\mathcal F`$ be a finite nonempty set of abelian $`p`$-groups, each of rank at most $`p-1`$. Then the smallest abelian $`\mathcal F`$-cover is a minimum $`\mathcal F`$-cover. In particular, if $`p\gt m`$, then no group of order less than $`p^{f(m)}`$ contains every abelian group of order $`p^m`$.

## The group

Let $`q\ge3`$ and $`h=2^{q-1}`$. In the units modulo $`2^q`$ let $`A=\{1,\,-1,\,1+h,\,-1-h\}`$. This is a subgroup with four elements, because $`(1+h)^2=1+2h+h^2\equiv1`$ and $`h\not\equiv0,-2\pmod{2^q}`$. Put

```math
G_q=\{(b,a,c)\in\mathbb Z/2^q\times A\times\mathbb Z/4:\ b\equiv c\pmod 2\},\qquad (b,a,c)(b',a',c')=(b+ab',\,aa',\,c+c').
```

This is a subgroup of the direct product of $`\mathbb Z/4`$ and the group of maps $`t\mapsto at+b`$ on $`\mathbb Z/2^q`$, since every $`a\in A`$ is odd. It has $`2^q\cdot4\cdot2=2^{q+3}`$ elements. Its identity is $`(0,1,0)`$. Consider the elements

```math
x=(1,1,1),\quad s=(0,-1,0),\quad w=(0,1+h,0),\quad z=(h,1,0),\quad u=(0,1,2),
```

```math
r=(2^{q-2},\,1+h,\,0),\qquad y=(1,-1,1),\qquad t=(2^{q-2},1,0).
```

They lie in $`G_q`$ because $`h`$ and $`2^{q-2}`$ are even.

**Lemma 1.** The group $`G_q`$ has subgroups isomorphic to $`C_{2^q}\times C_2`$, $`C_4^2`$, $`C_4\times C_2^2`$ and $`C_2^4`$.

*Proof.* The element $`u`$ is central and has order 2.

- $`\langle x,u\rangle\cong C_{2^q}\times C_2`$. We have $`x^j=(j,1,j)`$, so $`x`$ has order $`2^q`$. If $`x^j=u`$ then $`2^q`$ divides $`j`$, and then the last coordinate is 0 and not 2.
- $`\langle s,w,z,u\rangle\cong C_2^4`$. The four elements have order 2. The elements $`s`$ and $`w`$ commute, and both commute with $`z`$ because $`-h\equiv h`$ and $`(1+h)h\equiv h`$. Hence $`s^iw^jz^ku^l=(kh,\,(-1)^i(1+h)^j,\,2l)`$, and the 16 products with $`i,j,k,l\in\{0,1\}`$ are distinct.
- $`\langle r,y\rangle\cong C_4^2`$. We have $`r^2=(2^{q-2}(2+h),1,0)=(h+2^{2q-3},1,0)=z`$, because $`2q-3\ge q`$. Also $`y^2=(1-1,1,2)=u`$. The first coordinate of $`ry`$ is $`2^{q-2}+1+h`$, and that of $`yr`$ is $`1-2^{q-2}`$. Their difference is $`2^{q-1}+h\equiv0`$, and the other coordinates agree, so $`r`$ and $`y`$ commute. The homomorphism $`C_4^2\to G_q`$ given by $`r`$ and $`y`$ is injective, because it sends the three involutions of $`C_4^2`$ to $`z`$, $`u`$ and $`zu`$, none of which is the identity.
- $`\langle t,w,u\rangle\cong C_4\times C_2^2`$. We have $`t^2=z`$, and $`t`$ commutes with $`w`$ because $`(1+h)2^{q-2}\equiv2^{q-2}`$. Hence $`t^iw^ju^l=(i\,2^{q-2},\,(1+h)^j,\,2l)`$, and the 16 products with $`0\le i\le3`$ and $`j,l\in\{0,1\}`$ are distinct. $`\square`$

## Proof of Theorem 1

By Lemma 1 the group $`G_q`$ is an $`\mathcal F_q`$-cover of order $`2^{q+3}`$.

Let $`G`$ be any $`\mathcal F_q`$-cover, with subgroups $`P\cong C_{2^q}`$ and $`E\cong C_2^4`$. Then $`|P\cap E|\le2`$, because $`P\cap E`$ is cyclic and elementary abelian. The set $`PE`$ has $`|P||E|/|P\cap E|\ge2^{q+3}`$ elements, so $`|G|\ge2^{q+3}`$.

Let $`G`$ be an abelian $`\mathcal F_q`$-cover. Its Sylow $`2`$-subgroup is also one, so let $`G\cong\prod_iC_{2^{d_i}}`$ with $`d_1\ge d_2\ge\cdots`$. The subgroups $`C_{2^q}`$, $`C_4^2`$ and $`C_2^4`$ force $`d_1\ge q`$, $`d_2\ge2`$ and $`d_4\ge1`$. Hence $`|G|\ge2^{q+2+1+1}=2^{q+4}`$. The group $`C_{2^q}\times C_4\times C_2^2`$ attains this. $`\square`$

## Proof of Theorem 2

For $`a\ge b\ge c\ge d\ge0`$ write $`C(a,b,c,d)=C_{2^a}\times C_{2^b}\times C_{2^c}\times C_{2^d}`$. By Lemma 1, $`G_q`$ contains $`C(a,b,c,d)`$ whenever $`(a,b,c,d)`$ is at most one of

```math
(q,1,0,0),\qquad(2,2,0,0),\qquad(2,1,1,0),\qquad(1,1,1,1) \tag{1}
```

in every coordinate.

**The cases $`m\le3`$.** A group that contains $`C_{2^m}`$ and $`C_2^m`$ has order at least $`2^{2m-1}`$, as in the proof of Theorem 1. For $`m=1,2,3`$ we have $`f(m)=1,3,5=2m-1`$.

**The case $`m=4`$.** The five abelian groups of order $`2^4`$ are $`C(4,0,0,0)`$, $`C(3,1,0,0)`$, $`C(2,2,0,0)`$, $`C(2,1,1,0)`$ and $`C(1,1,1,1)`$. All of them are in $`G_4`$, which has order $`2^7`$, and $`2m-1=7`$ is a lower bound.

**The case $`m\ge6`$.** Let $`K=\lfloor m/6\rfloor\ge1`$. For $`1\le n\le K`$ put

```math
i_n=K+n,\qquad j_n=\lfloor m/2\rfloor+1-n,\qquad k_n=m-2K+n,\qquad l_n=m-K+n.
```

We use $`2K\le m/3`$ and $`\lfloor m/2\rfloor\ge(m-1)/2`$. They give

- $`K+1\le i_n\le2K\le m/3`$,
- $`m/3\lt j_n\le m/2`$, since $`j_n\ge\frac{m-1}2+1-\frac m6=\frac m3+\frac12`$,
- $`m/2\lt m-2K+1\le k_n\le m-K\lt l_n\le m`$.

So the $`4K`$ indices are distinct elements of $`\{1,\dots,m\}`$. With $`q_n=\lfloor m/i_n\rfloor`$ we have $`q_n\ge3`$, $`\lfloor m/j_n\rfloor=2`$ and $`\lfloor m/k_n\rfloor=\lfloor m/l_n\rfloor=1`$.

Let $`R`$ be the set of the remaining $`m-4K`$ indices, and define

```math
H=\prod_{n=1}^KG_{q_n}\times\prod_{i\in R}C_{2^{\lfloor m/i\rfloor}}.
```

The indices $`i_n,j_n,k_n,l_n`$ contribute $`q_n+2+1+1`$ to $`f(m)`$, and $`|G_{q_n}|=2^{q_n+3}`$. So $`|H|=2^{f(m)-K}`$.

Let $`B`$ be an abelian group of order $`2^m`$. Then $`B\cong\prod_{i=1}^mC_{2^{\lambda_i}}`$ with $`\lambda_1\ge\cdots\ge\lambda_m\ge0`$ and $`\sum\lambda_i=m`$. Since $`i\lambda_i\le m`$, we have $`\lambda_i\le\lfloor m/i\rfloor`$, so the factors with $`i\in R`$ embed in the corresponding cyclic factors of $`H`$. It remains to show that $`(\lambda_i,\lambda_j,\lambda_k,\lambda_l)`$, for $`(i,j,k,l)=(i_n,j_n,k_n,l_n)`$, is at most one of the vectors (1) with $`q=q_n`$. We have $`i\lt j\lt k\lt l`$, $`\lambda_i\le q`$, $`\lambda_j\le2`$ and $`\lambda_k,\lambda_l\le1`$.

- *Suppose $`\lambda_l=1`$.* If $`\lambda_i\ge2`$, then $`m\ge i+l\ge(K+1)+(m-K+1)\gt m`$. So $`\lambda_i=1`$ and the vector is $`(1,1,1,1)`$.
- *Suppose $`\lambda_l=0`$ and $`\lambda_k=1`$.* If $`\lambda_i\ge3`$, then $`m\ge2i+k\ge2(K+1)+(m-2K+1)\gt m`$. If $`\lambda_j=2`$, then $`m\ge j+k\gt\frac m3+(m-2K+1)\gt m`$. So the vector is at most $`(2,1,1,0)`$.
- *Suppose $`\lambda_k=0`$ and $`\lambda_j=2`$.* If $`\lambda_i\ge3`$, then $`m\ge i+2j\ge(K+n)+(m-1)+2-2n=m+1+K-n\gt m`$. So the vector is $`(2,2,0,0)`$.
- *Suppose $`\lambda_k=0`$ and $`\lambda_j\le1`$.* The vector is at most $`(q,1,0,0)`$.

The lower bounds on $`m`$ hold because $`\lambda`$ is decreasing. For example, $`\lambda_i\ge2`$ and $`\lambda_l\ge1`$ give $`\sum_n\lambda_n\ge2i+(l-i)=i+l`$, and the other three are obtained in the same way. So $`B`$ embeds in $`H`$. $`\square`$

## The case m = 5

Here $`f(5)=10`$ and the bound above gives $`g(5)\ge9`$. Suppose that $`g(5)=9`$. Then a group $`G`$ of order $`2^9`$ has subgroups $`P=\langle x\rangle\cong C_{32}`$, $`E\cong C_2^5`$ and $`B\cong C_8\times C_4`$. As $`|P\cap E|\le2`$, we get $`|P\cap E|=2`$ and $`G=PE`$. Put $`z=x^{16}`$, so $`P\cap E=\langle z\rangle`$. The element $`z`$ commutes with $`P`$ and with $`E`$, so it is central.

Let $`K`$ be the largest normal subgroup of $`G`$ contained in $`E`$. It contains $`z`$. Let $`T=G/K`$, let $`c`$ be the image of $`x`$, and let $`T_0=E/K`$. Then $`c`$ has order 16, $`T=\langle c\rangle T_0`$ and $`\langle c\rangle\cap T_0=1`$. An element of $`T_0`$ that commutes with $`c`$ is central in $`T`$. It is then trivial, because $`T_0`$ contains no nontrivial normal subgroup of $`T`$.

If $`K=E`$, then $`G/K`$ is cyclic. Assume from now on that $`K\ne E`$, so $`K`$ has rank at most 4.

**Step 1.** *Let $`t\in E`$ have a nontrivial image $`\bar t`$ in $`T_0`$ that normalizes $`\langle c\rangle`$. Then $`\bar t^{-1}c\,\bar t`$ is $`c^7`$ or $`c^{15}`$.* It is $`c^a`$ with $`a^2\equiv1\pmod{16}`$ and $`a\not\equiv1`$, so $`a\in\{7,9,15\}`$. Suppose $`a=9`$. Then $`t^{-1}xt=x^9k`$ with $`k\in K`$. Conjugation by $`x`$ is a linear map $`\sigma`$ on $`K\cong\mathbb F_2^d`$ with $`d\le4`$. Its order is a power of 2, so $`(\sigma-1)^4=0`$ and $`\sigma^4=1`$. In particular $`x^9`$ also acts on $`K`$ as $`\sigma`$, and

```math
(x^9k)^9=x^{81}\prod_{i=0}^{8}\sigma^i(k)=x^{81}k,
```

because the factors with $`0\le i\le7`$ cancel in pairs. The element $`t`$ has order 2 and commutes with $`k`$. Conjugating $`t^{-1}xt=x^9k`$ by $`t`$ gives $`x=(x^9k)^9k=x^{81}=x^{17}`$, which is false.

**Step 2.** *$`|T_0|=2`$.* Suppose $`|T_0|\ge4`$. In the $`2`$-group $`T`$ there are subgroups $`\langle c\rangle\lt S_1\lt S_2`$, each of index 2 in the next. Since $`T=\langle c\rangle T_0`$, we can write $`S_1=\langle c,t_1\rangle`$ and $`S_2=\langle c,t_1,t_2\rangle`$ with $`t_1,t_2\in T_0`$ generating a group of order 4. By Step 1, $`t_1`$ sends $`c`$ to $`c^a`$ with $`a\in\{7,15\}`$. Then $`(c^it_1)^2=c^{i(1+a)}`$ has order at most 2, so every element of order 16 of $`S_1`$ lies in $`\langle c\rangle`$. Hence $`t_2`$ normalizes $`\langle c\rangle`$, and by Step 1 it sends $`c`$ to $`c^b`$ with $`b\in\{7,15\}`$. The nontrivial element $`t_1t_2`$ sends $`c`$ to $`c^{ab}`$, and $`ab\equiv1`$ or $`9\pmod{16}`$. The first is impossible because $`t_1t_2`$ does not commute with $`c`$, and the second by Step 1.

**Step 3.** *$`B`$ does not exist.* The group $`B\cap K`$ is elementary abelian. So $`B/(B\cap K)`$ has a quotient isomorphic to $`C_4\times C_2`$, namely the quotient of $`B`$ by its elements of order at most 2. Hence $`B/(B\cap K)`$ is an abelian group that is not cyclic and has order at least 8. It embeds in $`T`$. If $`K=E`$, then $`T`$ is cyclic, a contradiction. Otherwise $`T=\langle c,t_1\rangle`$ with $`t_1^{-1}ct_1=c^a`$ and $`a\in\{7,15\}`$. An abelian subgroup of $`T`$ that is not contained in $`\langle c\rangle`$ contains some $`c^it_1`$, and $`c^j`$ commutes with $`c^it_1`$ only if $`(a-1)j\equiv0\pmod{16}`$, that is, $`8\mid j`$. So its order is at most 4, a contradiction.

Hence $`g(5)=10=f(5)`$. $`\square`$

## Proof of Theorem 3

**Lemma 2.** Let $`G`$ be a finite $`p`$-group with a subgroup $`E`$ of order $`p^n`$ and exponent $`p`$, where $`1\le n\le p-1`$. Then $`G`$ has a normal subgroup of order $`p^n`$ and exponent $`p`$.

*Proof.* We use induction on $`|G|`$. If $`E=G`$ there is nothing to prove. Otherwise $`E`$ lies in a maximal subgroup $`M`$ of $`G`$, which is normal in $`G`$. By induction $`M`$ has a normal subgroup $`B`$ of order $`p^n`$ and exponent $`p`$. Let $`Z_i(M)`$ be the terms of the upper central series of $`M`$. If $`B\not\le Z_i(M)`$, then the nontrivial normal subgroup $`BZ_i(M)/Z_i(M)`$ of $`M/Z_i(M)`$ meets the center nontrivially, so $`B\cap Z_{i+1}(M)\gt B\cap Z_i(M)`$. Hence $`B\le Z_n(M)`$. The group $`Z_n(M)`$ has class at most $`n\le p-1`$, so it is regular, and the elements $`x`$ of a regular $`p`$-group with $`x^p=1`$ form a subgroup ([P. Hall, 1934](https://doi.org/10.1112/plms/s2-36.1.29)). Let $`U`$ be this subgroup of $`Z_n(M)`$. It is characteristic in $`M`$, so it is normal in $`G`$, and it contains $`B`$. A normal subgroup of a finite $`p`$-group contains normal subgroups of the whole group of every order dividing its own. So $`U`$ contains a normal subgroup of $`G`$ of order $`p^n`$. $`\square`$

**Lemma 3.** Let $`p-1\ge s_1\ge s_2\ge\cdots\ge s_e\ge1`$. If a finite $`p`$-group $`G`$ has a subgroup $`A_i\cong C_{p^i}^{s_i}`$ for each $`i=1,\dots,e`$, then $`|G|\ge p^{s_1+\cdots+s_e}`$.

*Proof.* We use induction on $`e`$. For $`e=0`$ there is nothing to prove. Let $`e\ge1`$. By Lemma 2 with $`E=A_1`$, the group $`G`$ has a normal subgroup $`N`$ of order $`p^{s_1}`$ and exponent $`p`$. For $`i\ge2`$ the elements of $`A_i\cap N`$ have order at most $`p`$. So $`A_iN/N\cong A_i/(A_i\cap N)`$ has a quotient isomorphic to $`C_{p^{i-1}}^{s_i}`$, namely the quotient of $`A_i`$ by all its elements of order at most $`p`$. A quotient of a finite abelian group is isomorphic to a subgroup of it. So $`G/N`$ has a subgroup isomorphic to $`C_{p^{i-1}}^{s_i}`$ for $`i=2,\dots,e`$. By induction $`|G/N|\ge p^{s_2+\cdots+s_e}`$. $`\square`$

*Proof of Theorem 3.* For an abelian $`p`$-group $`A`$ let $`r_i(A)`$ be the rank of $`A^{p^{i-1}}`$. This is the number of cyclic factors of order at least $`p^i`$ in a decomposition of $`A`$, so $`|A|=p^{r_1(A)+r_2(A)+\cdots}`$ and $`A`$ has a subgroup isomorphic to $`C_{p^i}^{r_i(A)}`$. For abelian $`p`$-groups $`A`$ and $`A'`$, the group $`A`$ embeds in $`A'`$ exactly when $`r_i(A)\le r_i(A')`$ for all $`i`$. Let $`s_i`$ be the maximum of $`r_i(A)`$ over $`A\in\mathcal F`$. Then $`s_1\ge s_2\ge\cdots`$, so there is an abelian $`p`$-group $`C`$ with $`r_i(C)=s_i`$ for all $`i`$. It is an $`\mathcal F`$-cover of order $`p^{s_1+s_2+\cdots}`$.

Let $`G`$ be any $`\mathcal F`$-cover. Its Sylow $`p`$-subgroup is also one, and it has a subgroup isomorphic to $`C_{p^i}^{s_i}`$ for every $`i`$ with $`s_i\ge1`$. By assumption $`s_1\le p-1`$. So $`|G|\ge p^{s_1+s_2+\cdots}=|C|`$ by Lemma 3.

If $`\mathcal F`$ consists of all abelian groups of order $`p^m`$, then $`s_i=\lfloor m/i\rfloor`$, because an abelian group of order $`p^m`$ has at most $`m/i`$ cyclic factors of order at least $`p^i`$. All ranks are at most $`m`$, so the condition holds for $`p\gt m`$. $`\square`$

**Remark.** The bound on the rank enters only through Lemma 2. For odd $`p`$ Konvisser and Jonah proved that a finite $`p`$-group with an elementary abelian subgroup of order $`p^n`$, $`n\le5`$, has a normal one of the same order ([J. Algebra 34 (1975) 309–330](https://doi.org/10.1016/0021-8693%2875%2990186-6), as quoted in [arXiv:2611.34205](https://arxiv.org/abs/2611.34205)). With this in place of Lemma 2, the same proof covers all sets of abelian $`p`$-groups of rank at most 5 for every odd $`p`$. So Subproblem 2 has the answer yes for odd $`p`$ and $`m\le5`$ as well. The [Lean formalization](FORMALIZATION.md) proves this last statement directly, without their theorem. The same preprint proves the case $`n=6`$ for $`p=5`$, which would add $`p=5`$, $`m=6`$. We have not checked that proof.

## Scope

The new parts are Theorems 2 and 3 and the case $`q\ge4`$ of Theorem 1. Question 7.2 and the abelian case of Question 8.2 were answered earlier, as stated above. The construction uses the automorphism $`t\mapsto-t`$ of a cyclic $`2`$-group. For odd $`p\le m`$ with $`m\ge6`$, apart from the case $`p=5`$, $`m=6`$ in the remark above, we do not know whether a non-abelian group smaller than $`p^{f(m)}`$ can contain all abelian groups of order $`p^m`$. The exact value of $`g(m)`$ for $`m\ge6`$ is also open here.
