# A better upper bound for families of n/2-element sets

This note continues the [main proof](PROOF.md) and uses its definitions. Let $`n`$ be even. Recall that $`k_r(n)`$ is the largest $`k`$ such that every maximal intersecting family of $`n/2`$-element subsets of an $`n`$-element set $`X`$ shatters some $`r`$-system of size $`k`$.

**Theorem 7.** Let $`r\ge2`$ be fixed and

```math
c_r=\int_0^1\max(t^{r-1},1-t^{r-1})\,dt=\frac1r+\left(1-\frac1r\right)2^{-1/(r-1)} .
```

Then, as $`n\to\infty`$ through even numbers,

```math
k_r(n)\le\left(\frac1{r(1+c_r)}+o(1)\right)n .
```

For $`r=2`$ this gives $`c_2=3/4`$ and

```math
\frac n4\le k_2(n)\le\left(\frac27+o(1)\right)n ,
```

where the lower bound is due to Frankl and Pach. This is a partial result. The gap stays open.

## 1. Reduction

For $`r`$-systems $`M`$ of a fixed size $`k`$ with $`(r-1)k\le n/2`$, choose transversals $`N_M`$ and put $`P_M=V(M)\setminus N_M`$.

**Lemma 8.** Suppose that for all $`r`$-systems $`M,M'`$ of size $`k`$

```math
P_M\cap P_{M'}\ne\emptyset\quad\text{or}\quad N_M\cap N_{M'}\ne\emptyset . \tag{1.1}
```

Then $`k_r(n)\lt k`$.

*Proof.* Let $`\mathcal G`$ be the family of all $`n/2`$-sets $`F`$ such that $`F\cap V(M)=P_M`$ for some $`M`$. Suppose that $`F,F'\in\mathcal G`$ are disjoint, with systems $`M,M'`$. Then they are complementary. An element of $`P_M\cap P_{M'}`$ would be in both, and an element of $`N_M\cap N_{M'}`$ would be in neither. This contradicts (1.1). So $`\mathcal G`$ is intersecting. Extend it to a maximal intersecting family $`\mathcal F`$ of $`n/2`$-sets. If $`F\in\mathcal F`$ and $`F\cap V(M)=N_M`$, then $`X\setminus F\in\mathcal G\subset\mathcal F`$ is disjoint from $`F`$, a contradiction. So $`\mathcal F`$ shatters no $`r`$-system of size $`k`$ or larger. ∎

## 2. Set-up

Let $`\kappa_0=1/(1+c_r)`$. Fix $`\eta\gt0`$ and let $`k=\lceil(\kappa_0/r+\eta)n\rceil`$ and $`\kappa=rk/n`$. We show that (1.1) can be achieved for large $`n`$. It suffices to treat small $`\eta`$.

Since $`1/2\lt c_r\lt1`$, we have $`1/2\lt\kappa_0\lt2/3`$. Moreover $`(r-1)\kappa_0/r\lt1/2`$. Indeed, this means $`2(r-1)\lt r(1+c_r)=r+1+(r-1)2^{-1/(r-1)}`$. With $`u=1/(r-1)`$ it becomes $`1\lt2u+2^{-u}`$, which holds because $`2^{-u}\ge1-u\log2`$. So for small $`\eta`$ and large $`n`$ we have $`1/2\lt\kappa\le1`$ and $`(r-1)k\le n/2`$.

Choose a small $`\varepsilon\gt0`$ and then a large integer $`L`$, depending only on $`r`$ and $`\eta`$. The letter $`c`$ is a positive constant that depends only on $`r,\eta,\varepsilon,L`$. Let

```math
m=\left\lceil\frac{3\log n}c\right\rceil,\qquad s=3m,\qquad D=4^s=n^{O(1)} .
```

Take independent uniform random columns $`w_1,\dots,w_D\colon X\to[0,1]`$. Split $`[0,1]`$ into intervals $`I_1,\dots,I_L`$ of length $`1/L`$, in increasing order. For a column $`j`$ let

```math
W_j^v=\{x:w_j(x)\in I_v\},\qquad U_j=W_j^L,\qquad B_j=W_j^1 .
```

For an $`r`$-system $`M`$ of size $`k`$, let $`N_M^j`$ consist of the $`w_j`$-smallest elements of the blocks, and let $`P_M^j=V(M)\setminus N_M^j`$. Put

```math
q_v=1-\left(1-\frac{v-1}L\right)^{r-1},\qquad q'_v=\left(1-\frac vL\right)^{r-1} .
```

An element $`x\in V(M)`$ with $`w_j(x)=p`$ is the smallest of its block with probability $`(1-p)^{r-1}`$. So for $`p\in I_v`$ it is in $`P^j_M`$ with probability at least $`q_v`$ and in $`N^j_M`$ with probability at least $`q'_v`$.

## 3. Bad columns

Fix $`M`$ and write $`V=V(M)`$.

**Definition of $`Z_M`$.** It is the set of columns $`j`$ for which at least one of the following fails.

- (a) $`(\kappa-\varepsilon)n/L\le|V\cap W_j^v|\le(\kappa+\varepsilon)n/L`$ for all $`v`$.
- (b) $`\sum_{A\in M}\binom{|A\cap U_j|}2\le rn/L^2`$ and $`\sum_{A\in M}\binom{|A\cap B_j|}2\le rn/L^2`$.
- (c) $`|P_M^j\cap W_j^v|\ge(\kappa q_v-\varepsilon)n/L`$ and $`|N_M^j\cap W_j^v|\ge(\kappa q'_v-\varepsilon)n/L`$ for all $`v`$.

Each number in (a), (b) and (c) is a sum of $`k`$ independent bounded variables, one for each block. The means in (b) are $`k\binom r2/L^2\le rn/(2L^2)`$, and the means in (c) are at least $`\kappa q_vn/L`$ and $`\kappa q'_vn/L`$. By Hoeffding's inequality $`\Pr(j\in Z_M)\le e^{-cn}`$.

**Definition of $`Y_M`$.** It is the set of columns $`y`$ such that for some $`j\ne y`$ and some $`v`$ one of these events holds.

- $`E_1(y,j)`$: $`y\notin Z_M`$, and $`|V\cap U_y\cap W_j^v|`$ or $`|V\cap B_y\cap W_j^v|`$ is less than $`\frac1L|V\cap W_j^v|-3\varepsilon n/L^2`$.
- $`E_2(y,j)`$: $`y,j\notin Z_M`$, and $`|P_M^y\cap W_y^v\cap U_j|\lt(\kappa q_v-3\varepsilon)n/L^2`$ or $`|N_M^y\cap W_y^v\cap B_j|\lt(\kappa q'_v-3\varepsilon)n/L^2`$.

**Lemma 9.** Let $`y\ne j`$. If one of the columns $`w_y,w_j`$ is given, each of $`E_1(y,j)`$ and $`E_2(y,j)`$ has conditional probability at most $`e^{-cn}`$.

*Proof.* In each case a sum of at most $`n`$ independent bounded variables has to be smaller than its mean, or larger than its mean, by at least a constant times $`n`$. So Hoeffding's inequality applies. We check the means. We write out the case of $`U`$ and $`P`$. The case of $`B`$ and $`N`$ is the same with $`q'_v`$ in place of $`q_v`$.

*$`E_1`$, given $`w_j`$.* The set $`V\cap W_j^v`$ is fixed, and each of its elements is in $`U_y`$ with probability $`1/L`$.

*$`E_1`$, given $`w_y`$ with $`y\notin Z_M`$.* By (a), $`|V\cap U_y|\ge(\kappa-\varepsilon)n/L`$. So $`|V\cap U_y\cap W_j^v|`$ has mean at least $`(\kappa-\varepsilon)n/L^2`$, and $`|V\cap W_j^v|`$ has mean $`\kappa n/L`$. Unless one of these deviates by a constant times $`n`$, the first is at least $`(\kappa-2\varepsilon)n/L^2`$ and the second at most $`(\kappa+\varepsilon)n/L`$, and $`E_1`$ fails.

*$`E_2`$, given $`w_y`$ with $`y\notin Z_M`$.* By (c), the fixed set $`P_M^y\cap W_y^v`$ has at least $`(\kappa q_v-\varepsilon)n/L`$ elements. Each is in $`U_j`$ with probability $`1/L`$.

*$`E_2`$, given $`w_j`$ with $`j\notin Z_M`$.* By (a), $`|V\cap U_j|\ge(\kappa-\varepsilon)n/L`$. Each $`x\in V\cap U_j`$ is in $`P_M^y\cap W_y^v`$ with probability at least $`q_v/L`$. So the mean is at least $`(\kappa-\varepsilon)q_vn/L^2\ge(\kappa q_v-\varepsilon)n/L^2`$. Different blocks are independent. ∎

**Lemma 10.** With probability tending to 1, all $`r`$-systems $`M`$ of size $`k`$ satisfy $`|Z_M|\lt m`$ and $`|Y_M|\lt2m`$.

*Proof.* There are at most $`n^n`$ systems. The set $`Z_M`$ contains $`m`$ given columns with probability at most $`e^{-cnm}\le n^{-3n}`$, and $`D^m=e^{O(\log^2n)}`$. This proves the first bound.

If $`|Y_M|\ge2m`$, then as in the proof of Lemma 3 there are a forest with exactly $`m`$ edges on the set of columns, an orientation $`y\to j`$ of each edge and a choice $`i\in\{1,2\}`$ for each edge, such that $`E_i(y,j)`$ holds for every edge. For a given choice, reveal the columns with parents first. By Lemma 9 the probability is at most $`e^{-cnm}\le n^{-3n}`$. There are at most $`(2D^2)^m=e^{O(\log^2n)}`$ choices. ∎

Also with probability tending to 1, for all $`j\ne j'`$ and all $`v`$

```math
|U_j|\le(1+\varepsilon)\frac nL,\qquad|U_j\cap W_{j'}^v|\le(1+\varepsilon)\frac n{L^2},\qquad|B_j\cap W_{j'}^v|\le(1+\varepsilon)\frac n{L^2}. \tag{3.1}
```

Fix columns with distinct values, Lemma 10 and (3.1).

## 4. Conclusion

As in Section 6 of the main proof, take a tournament on the columns in which every set of fewer than $`3m=s`$ columns is beaten by some column. Let $`j(M)`$ beat all columns in $`Z_M\cup Y_M`$, and put $`P_M=P_M^{j(M)}`$, $`N_M=N_M^{j(M)}`$. We prove (1.1).

Let $`j=j(M)`$. An element of $`V(M)\cap U_j`$ is not in $`P_M`$ only if its whole block is in $`U_j`$. An element of $`V(M)\cap B_j`$ is not in $`N_M`$ only if its block has a smaller element, which is also in $`B_j`$. So by (b)

```math
|(V(M)\cap U_j)\setminus P_M|\le\frac{rn}{L^2},\qquad|(V(M)\cap B_j)\setminus N_M|\le\frac{rn}{L^2}. \tag{4.1}
```

*Case $`j(M)=j(M')=j`$.* By (a) and (4.1), $`P_M`$ and $`P_{M'}`$ each contain at least $`(\kappa-\varepsilon-r/L)n/L`$ elements of $`U_j`$. Since $`\kappa\gt1/2`$ is bounded away from $`1/2`$, the sum exceeds $`(1+\varepsilon)n/L\ge|U_j|`$ if $`\varepsilon`$ is small and $`L`$ is large. So $`P_M\cap P_{M'}\ne\emptyset`$.

*Case $`j=j(M)\ne j'=j(M')`$.* By symmetry let $`j\to j'`$. Then $`j\notin Z_{M'}`$, because $`j'`$ beats every column of $`Z_{M'}`$. Also $`j'\notin Z_{M'}\cup Y_{M'}`$, so $`E_2(j',j)`$ fails for $`M'`$. For all $`v`$ this gives

```math
|P_{M'}\cap W_{j'}^v\cap U_j|\ge(\kappa q_v-3\varepsilon)\frac n{L^2},\qquad|N_{M'}\cap W_{j'}^v\cap B_j|\ge(\kappa q'_v-3\varepsilon)\frac n{L^2} .
```

Since $`j\notin Z_M\cup Y_M`$, the event $`E_1(j,j')`$ fails for $`M`$. Let $`\rho_v=|V(M)\cap W_{j'}^v|\,L/n`$. Then $`V(M)`$ has at least $`(\rho_v-3\varepsilon)n/L^2`$ elements in $`U_j\cap W_{j'}^v`$, and also in $`B_j\cap W_{j'}^v`$.

Let $`e_vn/L^2`$ be the number of elements of $`V(M)\cap U_j\cap W_{j'}^v`$ outside $`P_M`$, and let $`e'_vn/L^2`$ be the number of elements of $`V(M)\cap B_j\cap W_{j'}^v`$ outside $`N_M`$. By (4.1), $`\sum_ve_v\le r`$ and $`\sum_ve'_v\le r`$.

Suppose that (1.1) fails. Then $`P_M`$ and $`P_{M'}`$ are disjoint inside $`U_j\cap W_{j'}^v`$, and $`N_M`$ and $`N_{M'}`$ are disjoint inside $`B_j\cap W_{j'}^v`$. By (3.1), for every $`v`$

```math
(\rho_v-3\varepsilon-e_v)+(\kappa q_v-3\varepsilon)\le1+\varepsilon,\qquad(\rho_v-3\varepsilon-e'_v)+(\kappa q'_v-3\varepsilon)\le1+\varepsilon .
```

Hence $`\rho_v+\kappa\max(q_v,q'_v)\le1+7\varepsilon+e_v+e'_v`$. The average of $`\rho_v`$ over $`v`$ is $`|V(M)|/n=\kappa`$. Averaging over $`v`$ gives

```math
\kappa\left(1+\frac1L\sum_{v=1}^L\max(q_v,q'_v)\right)\le1+7\varepsilon+\frac{2r}L .
```

As $`L\to\infty`$, the average of $`\max(q_v,q'_v)`$ tends to $`\int_0^1\max(1-(1-p)^{r-1},(1-p)^{r-1})\,dp=c_r`$. Since $`\kappa\ge\kappa_0+r\eta`$ and $`\kappa_0(1+c_r)=1`$, the inequality is false if $`\varepsilon`$ is small and $`L`$ is large. This contradiction proves (1.1).

By Lemma 8, $`k_r(n)\lt k`$ for all large even $`n`$. Since $`\eta`$ was arbitrary, Theorem 7 follows. ∎
