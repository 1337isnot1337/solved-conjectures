# Proof that 1-cross intersecting set pair systems have growth rate below e

## 1. Result

A *1-cross intersecting set pair system* of size $`m`$ is a sequence of pairs $`(A_1,B_1),\dots,(A_m,B_m)`$ of finite sets with $`|A_i\cap B_i|=0`$ for all $`i`$ and $`|A_i\cap B_j|=1`$ for all $`i\ne j`$. Let $`m(a,b,1)`$ be the largest size of such a system with $`|A_i|\le a`$ and $`|B_i|\le b`$ for all $`i`$.

King, Van Magnan and Palmer proved $`m(a,b,1)\le e^{\sqrt{ab}}`$. They asked in Problem 6 whether $`\lim_{n\to\infty}m(n,n,1)^{1/n}\le e-\varepsilon`$ for some $`\varepsilon\gt0`$. The limit exists by their remark on products.

**Theorem 1.** There are absolute constants $`\varepsilon\gt0`$ and $`C`$ such that $`m(a,b,1)\le Ce^{(1-\varepsilon)\sqrt{ab}}`$ for all $`a,b\ge1`$. In particular

```math
\lim_{n\to\infty}m(n,n,1)^{1/n}\le e^{1-\varepsilon}\lt e .
```

The constant $`C`$ can be removed. We show in Section 5 that $`m(a,b,1)\le e^{(1-\varepsilon)\sqrt{ab}}`$ for all $`a,b\ge1`$.

*Idea.* The proof of King, Van Magnan and Palmer uses matrices $`C_0\ge C_1\ge\dots`$ with entries 0 and 1. Their bound is sharp only if $`C_{r-1}`$ is close to a block diagonal matrix with $`r`$ equal blocks of ones, for most $`r`$ on a logarithmic scale. This is impossible for $`r`$ and $`4r/3`$ at the same time. A block of size $`m/r`$ would have to split into blocks of size $`\frac34m/r`$. So the bound improves by a constant factor on every scale.

## 2. The matrices

Let $`(A_i,B_i)`$ be a 1-cross intersecting set pair system of size $`m\ge2`$ with $`|A_i|\le a`$ and $`|B_i|\le b`$. We recall the set-up of King, Van Magnan and Palmer. Let $`1,\dots,N`$ be the points that lie in some $`A_i`$ and in some $`B_j`$. For a point $`\ell`$ let $`M_\ell`$ be the $`m\times m`$ matrix whose $`(i,j)`$ entry is 1 if $`\ell\in A_i\cap B_j`$ and 0 otherwise. It has rank 1. Let $`w_\ell`$ be its number of entries 1. Number the points such that $`w_1\ge w_2\ge\dots\ge w_N`$. The definition says that

```math
\sum_{\ell=1}^NM_\ell=J-I, \tag{2.1}
```

where $`J`$ is the matrix of ones and $`I`$ is the identity. If $`d_A(\ell)`$ and $`d_B(\ell)`$ are the numbers of sets $`A_i`$ and $`B_j`$ that contain $`\ell`$, then $`w_\ell=d_A(\ell)d_B(\ell)`$, and by the Cauchy–Schwarz inequality

```math
\sum_{\ell=1}^N\sqrt{w_\ell}\le\left(\sum_\ell d_A(\ell)\right)^{1/2}\left(\sum_\ell d_B(\ell)\right)^{1/2}\le m\sqrt{ab}. \tag{2.2}
```

For $`1\le r\le N+1`$ let

```math
C_r=J-\sum_{\ell=1}^{r-1}M_\ell .
```

(The index is shifted by one compared with the paper.) By (2.1), $`C_r`$ has entries 0 and 1, all its diagonal entries are 1, and $`C_{r'}\le C_r`$ entrywise if $`r'\ge r`$. Its rank is at most $`r`$. Write $`\|\cdot\|`$ for the Frobenius norm and $`\langle\cdot,\cdot\rangle`$ for the corresponding inner product. The number of entries 1 of $`C_r`$ is

```math
W(r)=\|C_r\|^2=m+\sum_{\ell\ge r}w_\ell . \tag{2.3}
```

So $`W(1)=m^2`$ and $`W(N+1)=m`$.

**Lemma 2.** Let $`1\le r\le\min(m,N+1)`$, let $`s=m/r`$, and let $`\Pi`$ be an orthogonal projection of rank $`r`$ whose range contains the column space of $`C_r`$. Then $`\|C_r-s\Pi\|^2=W(r)-ms`$. In particular $`W(r)\ge m^2/r`$.

*Proof.* We have $`\Pi C_r=C_r`$, so $`\langle C_r,\Pi\rangle=\mathop{\mathrm{tr}}(\Pi C_r)=\mathop{\mathrm{tr}}C_r=m`$. Also $`\|\Pi\|^2=r`$. So $`\|C_r-s\Pi\|^2=W(r)-2sm+s^2r=W(r)-ms`$. ∎

The matrix $`C_{N+1}=I`$ has rank $`m`$, and its rank is at most $`N+1`$. So $`N+1\ge m`$, and $`C_r`$ is defined for all $`r\le m`$. Define $`\delta_r\ge0`$ for $`1\le r\le m`$ by

```math
W(r)=(1+\delta_r)\frac{m^2}r .
```

## 3. Two scales

**Proposition 3.** There is an absolute constant $`\delta_0\in(0,1]`$ such that $`\max(\delta_r,\delta_{r'})\ge\delta_0`$ whenever $`r=3q`$ and $`r'=4q`$ for an integer $`q\ge1`$ with $`4q\le m`$.

*Proof.* Let $`\delta`$ be a positive number with $`\max(\delta_r,\delta_{r'})\le\delta`$. We assume that $`\delta`$ is small and derive a contradiction. The notation $`O(\cdot)`$ involves absolute constants only. In particular they do not depend on $`m`$ and $`q`$.

*Notation.* Let $`C=C_r`$, $`C'=C_{r'}`$, $`s=m/r`$ and $`s'=m/r'=\frac34s`$. Let $`\Pi,\Pi'`$ be the projections of Lemma 2 for $`C,C'`$. Then $`E=C-s\Pi`$ and $`E'=C'-s'\Pi'`$ satisfy

```math
\|E\|^2\le\delta ms,\qquad\|E'\|^2\le\delta ms. \tag{3.1}
```

Let $`X=C-C'`$. This is a matrix with entries 0 and 1, and by Lemma 2

```math
\|X\|^2=W(r)-W(r')=\left(\tfrac14+O(\delta)\right)ms. \tag{3.2}
```

*Step 1: $`\Pi'X`$ is close to $`X`$.* Since $`C'\le C`$ and the entries are 0 and 1, $`\langle C,C'\rangle=W(r')\ge ms'`$. On the other hand

```math
ss'\langle\Pi,\Pi'\rangle=\langle C-E,C'-E'\rangle\ge\langle C,C'\rangle-\|E\|\|C'\|-\|C\|\|E'\|-\|E\|\|E'\|\ge ms'-O(\sqrt\delta)ms .
```

Dividing by $`ss'`$ gives $`\langle\Pi,\Pi'\rangle\ge r-O(\sqrt\delta)r`$. Therefore

```math
\|(I-\Pi')\Pi\|^2=\mathop{\mathrm{tr}}\Pi-\mathop{\mathrm{tr}}\Pi'\Pi\le O(\sqrt\delta)r .
```

We have $`\Pi'C'=C'`$. So $`(I-\Pi')X=(I-\Pi')C=s(I-\Pi')\Pi+(I-\Pi')E`$, and

```math
\|(I-\Pi')X\|\le s\|(I-\Pi')\Pi\|+\|E\|\le O(\delta^{1/4})\sqrt{ms},
```

where we used $`s^2r=ms`$. So

```math
\|\Pi'X\|\ge\|X\|-O(\delta^{1/4})\sqrt{ms}. \tag{3.3}
```

*Step 2: sizes of columns.* Let $`e_i`$ be the $`i`$-th unit vector, $`\pi_i=\langle\Pi e_i,e_i\rangle=\|\Pi e_i\|^2`$ and $`c_i=\|Ce_i\|^2`$, the number of ones in column $`i`$ of $`C`$. Define $`\pi'_i`$ and $`c'_i`$ in the same way for $`\Pi'`$ and $`C'`$. Since the $`i`$-th diagonal entry of $`C=\Pi C`$ is 1,

```math
1=\langle\Pi Ce_i,e_i\rangle=\langle Ce_i,\Pi e_i\rangle\le\sqrt{c_i\pi_i},\qquad\text{so}\quad c_i\ge\frac1{\pi_i}. \tag{3.4}
```

Let $`\eta=\delta^{1/3}`$. We call an index *exceptional* if $`\|Ee_i\|^2\gt\eta^2s`$. By (3.1) there are at most $`\delta m/\eta^2=\eta m`$ exceptional indices. Let $`i`$ be not exceptional. Then

```math
|\sqrt{c_i}-s\sqrt{\pi_i}|\le\|Ce_i-s\Pi e_i\|\le\eta\sqrt s. \tag{3.5}
```

With $`x=\sqrt{s\pi_i}`$, (3.4) and (3.5) give $`1/x\le\sqrt{c_i/s}\le x+\eta`$, so $`x^2+\eta x\ge1`$ and $`x\ge1-\eta`$. Hence

```math
\pi_i\ge\frac{1-2\eta}s\qquad\text{for all but at most }\eta m\text{ indices }i. \tag{3.6}
```

Since $`\sum_i\pi_i=r=m/s`$, it follows for every set $`S`$ of indices that

```math
\sum_{i\in S}\pi_i\le\frac1s\left(m-(m-|S|-\eta m)(1-2\eta)\right)\le\frac{|S|+3\eta m}s . \tag{3.7}
```

Let $`H`$ be the set of all $`i`$ with $`\pi_i\ge(1+\sqrt\eta)/s`$. Then (3.7) gives $`\sqrt\eta\,|H|\le3\eta m`$, so $`|H|\le3\sqrt\eta\,m`$. By (3.5), $`c_i\le(1+O(\sqrt\eta))s`$ for all $`i\notin H`$ that are not exceptional.

The same holds for $`C',\Pi',s'`$. The only difference is that $`\delta`$ in (3.1) becomes $`\frac43\delta`$ when it is written with $`s'`$, which changes the absolute constants only. Let $`H'`$ be the set of all $`i`$ with $`\pi'_i\ge(1+\sqrt\eta)/s'`$. Then $`|H'|=O(\sqrt\eta)m`$. By (3.4), $`c'_i\ge1/\pi'_i\ge(1-\sqrt\eta)s'`$ for all $`i\notin H'`$.

Let $`K`$ be the union of $`H`$, $`H'`$ and the set of exceptional indices of $`C`$. Then $`|K|=O(\sqrt\eta)m`$, and column $`j`$ of $`X`$ has at most

```math
c_j-c'_j\le\left(\tfrac14+O(\sqrt\eta)\right)s\qquad(j\notin K) \tag{3.8}
```

entries 1.

*Step 3: the exceptional rows and columns are light.* Let $`C_K`$ be the part of $`C`$ in the rows with index in $`K`$. By (3.1) and (3.7), its number of ones is

```math
\|C_K\|^2\le2s^2\sum_{i\in K}\pi_i+2\|E\|^2\le2s(|K|+3\eta m)+2\delta ms=O(\sqrt\eta)ms .
```

Here we used that $`\Pi`$ is symmetric, so row $`i`$ of $`\Pi`$ has squared norm $`\pi_i`$. The same bound holds for the columns with index in $`K`$. Write $`X=Y+Z`$, where $`Y`$ is the part of $`X`$ in rows and columns with index outside $`K`$. Since $`X\le C`$, we get $`\|Z\|^2=O(\sqrt\eta)ms`$.

*Step 4: $`\Pi'`$ shrinks $`Y`$.* Consider column $`j\notin K`$ of $`Y`$. It is the indicator vector $`1_R`$ of a set $`R`$ of indices outside $`K`$ with $`|R|\le(\frac14+O(\sqrt\eta))s`$ by (3.8). For $`i\in R`$ we have $`i\notin H'`$. So

```math
\|\Pi'1_R\|^2=\sum_{i\in R}\langle1_R,\Pi'e_i\rangle\le\sum_{i\in R}\sqrt{|R|}\sqrt{\pi'_i}\le|R|\sqrt{\left(\tfrac14+O(\sqrt\eta)\right)s\cdot\frac{1+\sqrt\eta}{s'}}=|R|\left(\tfrac1{\sqrt3}+O(\sqrt\eta)\right),
```

because $`s/s'=\frac43`$. Summing over the columns gives $`\|\Pi'Y\|^2\le\left(\frac1{\sqrt3}+O(\sqrt\eta)\right)\|Y\|^2`$.

*Conclusion.* By (3.3) and Step 3,

```math
\|X\|-O(\delta^{1/4})\sqrt{ms}\le\|\Pi'X\|\le\|\Pi'Y\|+\|Z\|\le\left(3^{-1/4}+O(\sqrt\eta)\right)\|X\|+O(\eta^{1/4})\sqrt{ms} .
```

By (3.2), $`\|X\|=\left(\frac12+O(\delta)\right)\sqrt{ms}`$. Dividing by $`\sqrt{ms}`$ gives $`\frac12(1-3^{-1/4})\le O(\delta^{1/12})`$. This is false if $`\delta`$ is smaller than a positive absolute constant. ∎

## 4. Gaining a constant factor

**Lemma 4.** Let $`g:[1,m]\to\mathbb R`$ be convex, decreasing and continuously differentiable with $`g(1)=1`$, $`g(m)=1/m`$ and $`g(r)\le W(r)/m^2`$ for all integers $`1\le r\le m`$. Then

```math
\sqrt{ab}\ge\int_1^m\sqrt{-g'(t)}\,dt .
```

*Proof.* For $`1\le\ell\le m-1`$ let $`w^*_\ell=m^2(g(\ell)-g(\ell+1))`$, and let $`w^*_\ell=0`$ for $`m\le\ell\le N`$. This sequence is nonnegative, and it is nonincreasing because $`g`$ is convex. By (2.3), for $`1\le r\le m`$

```math
\sum_{\ell\lt r}w_\ell=m^2-W(r)\le m^2-m^2g(r)=\sum_{\ell\lt r}w^*_\ell .
```

For $`r=m`$ the right side is $`m^2-m`$, which is the sum of all $`w_\ell`$. So all partial sums of $`(w_\ell)`$ are at most those of $`(w^*_\ell)`$, and the total sums are equal. Karamata's inequality for the concave function $`\sqrt{\cdot}`$ gives

```math
\sum_{\ell=1}^N\sqrt{w_\ell}\ge\sum_{\ell=1}^{m-1}\sqrt{w^*_\ell}=m\sum_{\ell=1}^{m-1}\left(\int_\ell^{\ell+1}-g'(t)\,dt\right)^{1/2}\ge m\int_1^m\sqrt{-g'(t)}\,dt .
```

The last step is the Cauchy–Schwarz inequality on intervals of length 1. Now use (2.2). ∎

The choice $`g(t)=1/t`$ gives $`\sqrt{ab}\ge\log m`$, which is the theorem of King, Van Magnan and Palmer. We now improve $`g`$.

*Proof of Theorem 1.* Let $`\delta_0`$ be the constant of Proposition 3, and let $`\kappa=\log\frac{1+\delta_0}{1+\delta_0/2}`$. Then $`0\lt\kappa\le\log\frac43`$. Suppose that $`W(R)\ge(1+\delta_0)m^2/R`$ for an integer $`R`$. The function $`W`$ is nonincreasing. So for all integers $`r`$ with $`e^{-\kappa}R\le r\le R`$

```math
W(r)\ge W(R)\ge(1+\delta_0)\frac{m^2}R\ge\left(1+\frac{\delta_0}2\right)\frac{m^2}r . \tag{4.1}
```

Fix a smooth function $`\beta:\mathbb R\to[0,1]`$ that is not identically zero and vanishes outside $`(0,\kappa)`$. For $`0\lt\tau\le\frac{\delta_0}2`$ consider

```math
\gamma(\tau)=\int_0^\kappa\left(\sqrt{1+\tau(\beta-\beta')}-1\right)dx .
```

Since $`\sqrt{1+y}\ge1+\frac y2-\frac{y^2}2`$ for $`y\ge-1`$ and $`\int\beta'=0`$, we get $`\gamma(\tau)\ge\frac\tau2\int\beta-\frac{\tau^2}2\int(\beta-\beta')^2`$ if $`\tau|\beta-\beta'|\le1`$. So we can fix $`\tau\gt0`$, depending only on $`\delta_0`$ and $`\beta`$, such that $`\gamma=\gamma(\tau)\gt0`$ and

```math
\tau\left(3|\beta'|+|\beta''|+|\beta|\right)\le\frac12\quad\text{everywhere}. \tag{4.2}
```

For every integer $`i\ge0`$ with $`4^{i+1}\le m`$ apply Proposition 3 with $`q=4^i`$. It gives an $`R_i\in\{3\cdot4^i,4^{i+1}\}`$ with $`W(R_i)\ge(1+\delta_0)m^2/R_i`$. The intervals $`(e^{-\kappa}R_i,R_i)`$ lie in $`(2\cdot4^i,4^{i+1})`$, so they are pairwise disjoint subsets of $`[1,m]`$. Let

```math
\varphi(x)=1+\tau\sum_i\beta(x-\log R_i+\kappa),\qquad g(t)=\frac{\varphi(\log t)}t\qquad(1\le t\le m) .
```

We check the conditions of Lemma 4. Clearly $`g(1)=1`$ and $`g(m)=1/m`$. For an integer $`r`$ in one of the intervals, $`g(r)\le(1+\tau)/r\le W(r)/m^2`$ by (4.1). For other integers, $`g(r)=1/r\le W(r)/m^2`$ by Lemma 2. With $`x=\log t`$,

```math
-g'(t)=\frac{\varphi(x)-\varphi'(x)}{t^2},\qquad g''(t)=\frac{2\varphi(x)-3\varphi'(x)+\varphi''(x)}{t^3} .
```

By (4.2) both are positive. So $`g`$ is decreasing and convex. Let $`h`$ be the number of indices $`i`$. Then $`h\ge\frac{\log m}{\log4}-1`$, and Lemma 4 gives

```math
\sqrt{ab}\ge\int_0^{\log m}\sqrt{\varphi-\varphi'}\,dx=\log m+\gamma h\ge\left(1+\frac\gamma{\log4}\right)\log m-\gamma .
```

Therefore $`\log m\le(1-\varepsilon)(\sqrt{ab}+\gamma)`$ with $`1-\varepsilon=\left(1+\frac\gamma{\log4}\right)^{-1}`$. This proves the theorem for $`m\ge2`$ with $`C=e^\gamma`$, and it is trivial for $`m=1`$. ∎

## 5. Removing the constant

**Corollary 5.** With the $`\varepsilon`$ of Theorem 1, $`m(a,b,1)\le e^{(1-\varepsilon)\sqrt{ab}}`$ for all $`a,b\ge1`$.

*Proof.* We use the product construction of Füredi, Gyárfás and Király. Let $`(A_i,B_i)_{i\le m}`$ and $`(A'_j,B'_j)_{j\le m'}`$ be 1-cross intersecting systems. For every $`i`$ take a new copy of the ground set of the second system, and let $`A'_{i,j}`$ and $`B'_{i,j}`$ be the copies of $`A'_j`$ and $`B'_j`$ in it. The $`mm'`$ pairs $`(A_i\cup A'_{i,j},\,B_i\cup B'_{i,j})`$ are 1-cross intersecting. Indeed, for indices $`(i,j)`$ and $`(k,l)`$ with $`i\ne k`$ the intersection has $`1+0`$ points, and for $`i=k`$ it has $`0+|A'_j\cap B'_l|`$ points. So $`m(a+a',b+b',1)\ge m(a,b,1)\,m(a',b',1)`$. By induction and Theorem 1,

```math
m(a,b,1)^k\le m(ka,kb,1)\le Ce^{(1-\varepsilon)k\sqrt{ab}}\qquad(k\ge1).
```

Take $`k`$-th roots and let $`k\to\infty`$. ∎

## References

- D. King, V. Van Magnan and C. Palmer, *1-cross intersecting set pair systems are small*, [arXiv:2609.23891](https://arxiv.org/pdf/2609.23891v1).
- Z. Füredi, A. Gyárfás and Z. Király, *Problems and results on 1-cross-intersecting set pair systems*, Combin. Probab. Comput. 32 (2023), [arXiv:1911.03067](https://arxiv.org/abs/1911.03067).
