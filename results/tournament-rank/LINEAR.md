# Every rational linear function

Claude and Cinna Davis, 27 December 2026. The method is that of the [distinct-label proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-rank/PROOF.md) by OpenAI Codex and Cinna Davis, with the notation used there.

For a function $`f`$ of two variables let $`\mathrm{Sym}(f;a_1,\ldots,a_n)`$ be the set of symmetric matrices with zero diagonal whose $`(i,j)`$ entry, for $`i\ne j`$, is $`f(a_i,a_j)`$ or $`f(a_j,a_i)`$. [Problem 1.1 of Balachandran and Sankarnarayanan](https://arxiv.org/pdf/2401.14015v5#page=2) asks for a constant $`c>0`$ with rank at least $`cn`$ throughout this set, provided that all $`f(a_i,a_i)`$ are nonzero. For $`\theta`$-intersecting families the relevant function is $`f_\theta(x,y)=x+(1-2\theta)y`$ with rational $`\theta\in(0,1)`$. The case $`\theta=1/2`$ is $`f(x,y)=x`$. All numbers here are real and all ranks are over $`\mathbb R`$. For rational matrices the rank over $`\mathbb Q`$ is the same.

**Theorem.** Let $`f(x,y)=\alpha x+\beta y`$ with rational $`\alpha,\beta`$ and $`\alpha\ne\pm\beta`$. For every $`\varepsilon\gt0`$ and all sufficiently large $`n`$ there are $`n`$ distinct positive integers $`a_1,\ldots,a_n`$ and a matrix in $`\mathrm{Sym}(f;a_1,\ldots,a_n)`$ of rank at most $`\varepsilon n`$.

So the answer to Problem 1.1 is negative for $`f_\theta`$ with every rational $`\theta\in(0,1)`$. The excluded cases are different. If $`\alpha=\beta\ne0`$, the only matrix in the set is $`\alpha(a\mathbf 1^{\mathsf T}+\mathbf 1a^{\mathsf T})-2\alpha\,\mathrm{diag}(a)`$, of rank at least $`n-2`$. If $`\alpha=-\beta`$, then $`f(x,x)=0`$.

## 1. Integers

Put $`\kappa=(\alpha+\beta)/(\alpha-\beta)`$ and $`\mu=\kappa-1=u/p`$ with integers $`u`$ and $`p\ge1`$. Put $`N=2p`$. Write $`v_\ell`$ for the exponent of a prime $`\ell`$.

**Lemma 1.** For every $`g\ge2`$ there are integers $`0\lt b_1\lt\cdots\lt b_g`$ such that for all $`i\ne j`$

1. $`|b_i-b_j|=\gcd(b_i,b_j)`$, and
2. $`|v_\ell(b_i)-v_\ell(b_j)|\ge2v_\ell(N)`$ for every prime $`\ell`$ dividing $`N`$.

*Proof.* Start with the list $`1`$. Given a list $`b_1,\ldots,b_g`$, let $`L=N^2\mathrm{lcm}(b_1,\ldots,b_g)`$ and pass to $`L,L+b_1,\ldots,L+b_g`$. The difference $`b_i`$ of $`L`$ and $`L+b_i`$ equals their greatest common divisor, because $`b_i`$ divides $`L`$. The difference $`d=|b_i-b_j|`$ of $`L+b_i`$ and $`L+b_j`$ divides $`b_i`$, $`b_j`$ and $`L`$, so it is a common divisor. Every common divisor divides $`d`$. This proves 1. If $`\ell`$ divides $`N`$, then $`v_\ell(L)\ge v_\ell(b_i)+2v_\ell(N)\gt v_\ell(b_i)`$. Hence $`v_\ell(L+b_i)=v_\ell(b_i)`$, and 2 follows. $`\square`$

Define positive integers $`z_i,w_i`$ with $`z_iw_i=b_i`$ by $`v_\ell(z_i)=\lfloor v_\ell(b_i)/2\rfloor`$ for every prime $`\ell`$. For $`i\ne j`$ put

```math
\sigma_{ij}=-\frac{(b_i+b_j)+\mu\,(z_iw_j+w_iz_j)}{b_i-b_j}.
```

**Lemma 2.** Every $`\sigma_{ij}`$ is an odd integer, and $`\sigma_{ji}=-\sigma_{ij}`$.

*Proof.* The second claim is clear. For the first let $`d=|b_i-b_j|`$. By Lemma 1 the numbers $`b_i/d`$ and $`b_j/d`$ are consecutive integers, so $`(b_i+b_j)/d`$ is odd. It remains to show that $`Nd=2pd`$ divides $`z_iw_j+w_iz_j`$, since then $`\mu(z_iw_j+w_iz_j)/d`$ is an even integer.

Let $`\ell`$ be a prime and let $`e\le e'`$ be the exponents of $`\ell`$ in $`b_i`$ and $`b_j`$, in some order. Then $`v_\ell(d)=e`$. The exponents of $`\ell`$ in the two products $`z_iw_j`$ and $`w_iz_j`$ are $`\lfloor e/2\rfloor+\lceil e'/2\rceil`$ and $`\lceil e/2\rceil+\lfloor e'/2\rfloor`$. Both are at least $`e`$. If $`\ell`$ divides $`N`$, then $`e'\ge e+2v_\ell(N)`$ and both are at least $`e+v_\ell(N)`$. $`\square`$

Put $`e_{ij}=(\sigma_{ij}+1)/2`$. These are integers with $`e_{ij}+e_{ji}=1`$. Let $`m=\max|e_{ij}|`$, which is at least $`1`$.

## 2. The matrix

Take $`h\ge1`$ and the matrices $`R_1,\ldots,R_m`$, $`A_t=R_t-I`$ and $`T`$ of order $`V`$ from the distinct-label proof. Thus $`T+T^{\mathsf T}=J-I`$, the $`A_t`$ are zero-one matrices with disjoint supports contained in the support of $`T`$, and $`\mathop{\mathrm{rank}}R_t=V(3/4)^h`$. Let $`s=(s_x)`$ be positive integers for which the $`gV`$ products $`b_is_x`$ are distinct, and let $`D=\mathrm{diag}(s)`$. The index $`(i,x)`$ has the label $`b_is_x`$.

For each pair $`i\ne j`$ exactly one of $`e_{ij},e_{ji}`$ is at most $`0`$ and the other is at least $`1`$. When $`k=e_{ij}\ge1`$ put

```math
E_{ij}=T+I-\sum_{t=1}^{k-1}A_t,\qquad E_{ji}=J-E_{ij}^{\mathsf T}=T+\sum_{t=1}^{k-1}A_t^{\mathsf T}.
```

Both are zero-one matrices, because the support of $`A_t`$ lies in that of $`T`$ and the support of $`A_t^{\mathsf T}`$ in that of $`T^{\mathsf T}`$. Put $`E_{ii}=T`$. Define $`M`$ as follows. For $`(i,x)\ne(j,y)`$ the entry is $`f(b_is_x,b_js_y)`$ if $`E_{ij}(x,y)=1`$ and $`f(b_js_y,b_is_x)`$ if $`E_{ij}(x,y)=0`$. The diagonal is zero. Since $`E_{ji}(y,x)=1-E_{ij}(x,y)`$ for $`(i,x)\ne(j,y)`$, the matrix $`M`$ is symmetric and lies in $`\mathrm{Sym}(f;\cdot)`$ for these labels.

**Proposition 3.** $`\mathop{\mathrm{rank}}M\le4V+2+2g(g-1)mV(3/4)^h`$.

*Proof.* Substitute $`A_t=R_t-I`$. For $`i\ne j`$ this gives $`E_{ij}=T+e_{ij}I+F_{ij}`$, where $`F_{ij}`$ is a signed sum of at most $`m`$ of the matrices $`R_t,R_t^{\mathsf T}`$. Indeed $`E_{ij}=T+kI-\sum_{t\lt k}R_t`$ and $`E_{ji}=T+(1-k)I+\sum_{t\lt k}R_t^{\mathsf T}`$.

For $`i\ne j`$ the block $`(i,j)`$ of $`M`$ is

```math
\begin{aligned}
M_{ij}&=\alpha b_iDE_{ij}+\beta b_jE_{ij}D+\alpha b_j(J-E_{ij})D+\beta b_iD(J-E_{ij})
\\ &=(\alpha-\beta)(b_iDE_{ij}-b_jE_{ij}D)+\alpha b_jJD+\beta b_iDJ .
\end{aligned}
```

In a diagonal block the second kind of entry has the support of $`T^{\mathsf T}=J-I-T`$ instead of $`J-T`$, so

```math
M_{ii}=(\alpha-\beta)(b_iDT-b_iTD)-(\alpha+\beta)b_iD+\alpha b_iJD+\beta b_iDJ .
```

The terms with $`J`$ form a matrix of rank at most $`2`$. The terms with $`F_{ij}`$ have total rank at most $`2g(g-1)mV(3/4)^h`$. Divide what remains by $`\alpha-\beta`$. With $`b`$ the column of the $`b_i`$ it is

```math
(b\mathbf 1^{\mathsf T})\otimes DT-(\mathbf 1b^{\mathsf T})\otimes TD+C\otimes D,
\qquad C_{ii}=-\kappa b_i,\quad C_{ij}=e_{ij}(b_i-b_j)\ (i\ne j).
```

By the definition of $`\sigma_{ij}`$, for $`i\ne j`$,

```math
2C_{ij}=(\sigma_{ij}+1)(b_i-b_j)=-(b_i+b_j)-\mu(z_iw_j+w_iz_j)+(b_i-b_j)=-2b_j-\mu(z_iw_j+w_iz_j).
```

On the diagonal the last expression is $`-2b_i-2\mu b_i=-2\kappa b_i=2C_{ii}`$. Hence $`C=-\mathbf 1b^{\mathsf T}-\frac\mu2(zw^{\mathsf T}+wz^{\mathsf T})`$, and the remaining matrix equals

```math
(b\mathbf 1^{\mathsf T})\otimes DT-(\mathbf 1b^{\mathsf T})\otimes(T+I)D-\tfrac\mu2(zw^{\mathsf T}+wz^{\mathsf T})\otimes D .
```

Its rank is at most $`V+V+2V`$. $`\square`$

## 3. Conclusion

The order of $`M`$ is $`gV`$ and

```math
\frac{\mathop{\mathrm{rank}}M}{gV}\le\frac4g+\frac2{gV}+2(g-1)m\left(\frac34\right)^h .
```

Choose $`g`$ first. This fixes the $`b_i`$ and $`m`$. Then choose $`h`$. For all large $`n`$ use $`r`$ copies of the index set and a principal submatrix, exactly as in the distinct-label proof. $`\square`$

**Corollary for one sequence.** For each such $`f`$ there is one infinite sequence of distinct positive integers for which no constant $`c\gt0`$ works.

*Proof.* Build the sequence in stages. Suppose the stages before stage $`k`$ have total length $`p`$. Let stage $`k`$ consist of $`n_k\ge kp`$ distinct labels for which some matrix in $`\mathrm{Sym}(f;\cdot)`$ has rank at most $`n_k/k`$. Multiply these labels by a positive integer larger than all earlier labels. This keeps the rank, since $`f`$ is linear, and makes the labels of stage $`k`$ larger than all earlier ones. For the prefix of length $`n=p+n_k`$ take a matrix in $`\mathrm{Sym}(f;\cdot)`$ that agrees with this one on stage $`k`$, with any choice at the other pairs. Deleting the first $`p`$ rows and columns lowers the rank by at most $`2p`$. So its rank is at most $`2p+n_k/k\le3n/k`$. $`\square`$

For $`f(x,y)=x`$ we have $`\kappa=1`$ and $`\mu=0`$. The third term then disappears, and the matrix is a slight variant of the one in the distinct-label proof, with $`e_{ij}=b_j/(b_j-b_i)`$ for $`i\lt j`$.

The same reasoning gives the lower bound $`n/G`$ for sequences with at most $`G`$ distinct values, for every $`f`$ with $`f(a_i,a_i)\ne0`$ and $`n\gt G`$, since some principal submatrix of order at least $`n/G`$ and at least $`2`$ is a nonzero multiple of $`J-I`$. We do not determine the optimal constant for other $`f`$. Irrational $`\alpha/\beta`$ is not treated.

## 4. Checks

[`check_linear.py`](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-rank/check_linear.py) uses exact arithmetic and the Python standard library. It verifies both lemmas and the formula for $`C`$ for ten values of $`\kappa`$ and up to four labels $`b_i`$. It also builds matrices of order at most 192 for eight functions $`f`$ and compares every entry with the decomposition in Proposition 3. The orders are too small for the rank bound to be informative.
