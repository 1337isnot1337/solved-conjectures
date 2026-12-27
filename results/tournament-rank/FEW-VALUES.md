# The optimal constant for few distinct values

Claude and Cinna Davis, 27 December 2026

For a sequence $`a=(a_1,\dots,a_n)`$ of positive reals let $`M_n(a)`$ be the set of symmetric $`n\times n`$ matrices with zero diagonal whose $`(i,j)`$ entry, for $`i\ne j`$, is $`a_i`$ or $`a_j`$. Repeated values $`a_i`$ are allowed here, as in [Balachandran, Bhattacharya and Sankarnarayanan](https://arxiv.org/pdf/2108.10871v3#page=2) and in [Problem 1.1 of Balachandran and Sankarnarayanan](https://arxiv.org/pdf/2401.14015v5#page=2) with $`f(x,y)=x`$. The original question of Balachandran, Mathew and Mishra speaks of distinct reals and is answered in the [distinct-label proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-rank/PROOF.md).

**Theorem.** Let $`G\ge1`$ be an integer.

1. For every $`\eta\gt0`$ there are positive integers $`b_1,\dots,b_G`$ such that, for all large $`n`$, some sequence $`a`$ of $`n`$ terms from $`\lbrace b_1,\dots,b_G\rbrace`$ and some $`M\in M_n(a)`$ satisfy $`\mathop{\mathrm{rank}}(M)\le(1/G+\eta)n`$.
2. If $`a`$ takes at most $`G`$ distinct values and $`n\gt G`$, then every $`M\in M_n(a)`$ has $`\mathop{\mathrm{rank}}(M)\ge n/G`$.

So $`1/G`$ is the best asymptotic constant for at most $`G`$ values. For $`G=2`$ and rational values, part 1 is due to Balachandran and Sankarnarayanan.

$`I`$ and $`J`$ are identity and all-ones matrices, $`\mathbf 1`$ is an all-ones vector, and all ranks are over $`\mathbb R`$. For rational matrices the rank over $`\mathbb Q`$ is the same.

## 1. Integers with prescribed cuts

A *cut* of a finite index set $`T`$ is a pair $`(S,Q)`$ with $`S\subseteq T`$ and $`Q`$ a prime power. It *separates* $`i`$ and $`j`$ if exactly one of them lies in $`S`$.

**Lemma 1.** For every $`G\ge1`$ and $`\varepsilon\gt0`$ there are distinct positive integers $`a_1,\dots,a_G`$, a positive integer $`\ell`$ and a finite list of cuts $`(S_c,Q_c)`$, $`c\in C`$, of $`\lbrace1,\dots,G\rbrace`$ such that

```math
\text{(i)}\quad \frac{\ell}{a_i}=\prod_{c\,:\,i\notin S_c}Q_c\quad\text{for all }i,
\qquad
\text{(ii)}\quad (a_i-a_j)^2\prod_{c\text{ separates }i,j}Q_c=a_ia_j\quad\text{for all }i\ne j,
```

and $`\sum_{c}Q_c^{-2}\le\varepsilon`$.

*Proof.* Use induction on $`G`$. For $`G=1`$ take $`a_1=\ell=1`$ and the empty list.

Suppose the statement holds for $`G`$, with the data above. Let $`T\ge2`$ be a parameter. For each prime $`p\le T`$ let $`q_p`$ be the least power of $`p`$ with $`q_p\ge T`$, so that $`T\le q_p\le T^2`$. Put

```math
X=\prod_{p\le T}q_p,\qquad L=\ell X,\qquad e_i=1+\frac{L}{a_i}\quad(1\le i\le G).
```

By (i), $`a_i`$ divides $`\ell`$, so $`e_i`$ is an integer. The new integers are $`b_0=L`$ and $`b_i=L+a_i=a_ie_i`$. They are distinct and positive. The new cuts of $`\lbrace0,1,\dots,G\rbrace`$ are

- $`(S_c\cup\lbrace0\rbrace,Q_c)`$ for each old cut,
- $`(\lbrace0\rbrace,q_p)`$ for each prime $`p\le T`$,
- $`(\lbrace i\rbrace,r^\mu)`$ for each $`i\ge1`$ and each prime power $`r^\mu`$ exactly dividing $`e_i`$.

Put $`\ell'=L\,e_1\cdots e_G`$.

*Condition (i).* The new cuts not containing $`0`$ are the cuts $`\lbrace i\rbrace`$, with total product $`e_1\cdots e_G=\ell'/b_0`$. The new cuts not containing a given $`i\ge1`$ are the old cuts with $`i\notin S_c`$, the cuts $`\lbrace0\rbrace`$ and the cuts $`\lbrace j\rbrace`$ with $`j\ne i`$. Their product is

```math
\frac{\ell}{a_i}\cdot X\cdot\prod_{j\ne i}e_j=\frac{L\,e_1\cdots e_G}{a_ie_i}=\frac{\ell'}{b_i}.
```

*Condition (ii).* The cuts separating $`0`$ from $`i\ge1`$ are the old cuts with $`i\notin S_c`$, the cuts $`\lbrace0\rbrace`$ and the cuts $`\lbrace i\rbrace`$. Since $`b_0-b_i=-a_i`$,

```math
(b_0-b_i)^2\cdot\frac{\ell}{a_i}\cdot X\cdot e_i=a_iLe_i=b_0b_i .
```

For $`i\ne j`$ in $`\lbrace1,\dots,G\rbrace`$ the separating cuts are the old ones separating $`i`$ and $`j`$, together with the cuts $`\lbrace i\rbrace`$ and $`\lbrace j\rbrace`$. Since $`b_i-b_j=a_i-a_j`$, condition (ii) for the old data gives $`(b_i-b_j)^2\prod Q=a_ia_je_ie_j=b_ib_j`$.

*The sum.* The old cuts contribute what they did before. The cuts $`\lbrace0\rbrace`$ contribute at most $`T\cdot T^{-2}=1/T`$. Every prime $`p\le T`$ divides $`X`$, which divides $`L/a_i`$, so $`e_i\equiv1\pmod p`$. Hence all prime factors of $`e_i`$ exceed $`T`$. As $`e_i\le2\ell X\le2\ell T^{2T}`$, there are at most $`2T+\log(2\ell)/\log T`$ of them, and the cuts $`\lbrace i\rbrace`$ contribute at most

```math
\frac1{T^2}\left(2T+\frac{\log(2\ell)}{\log T}\right).
```

For fixed old data all these new contributions tend to $`0`$ as $`T\to\infty`$. Start the induction step with old data whose sum is at most $`\varepsilon/2`$ and take $`T`$ large. $`\square`$

For example, $`T=2`$ turns $`a_1=1`$ into $`\lbrace2,3\rbrace`$. The construction keeps $`|a_i-a_j|=\gcd(a_i,a_j)`$, and the cuts record the prime valuations of the $`a_i`$. The proof uses only (i) and (ii).

## 2. The matrix

Fix $`G`$ and $`\varepsilon`$ and take the data of Lemma 1. For a prime power $`Q`$ let $`W`$ be the point-line incidence matrix of the projective plane of order $`Q`$ over the field with $`Q`$ elements. It is a square $`0/1`$ matrix of order $`v=Q^2+Q+1`$ with

```math
WW^{\mathsf T}=W^{\mathsf T}W=QI+J,\qquad WJ=JW=(Q+1)J.
```

So $`W`$ and $`W^{\mathsf T}`$ preserve the hyperplane $`\mathbf 1^\perp`$, and $`O=Q^{-1/2}W`$ restricts to an orthogonal map of $`\mathbf 1^\perp`$ with inverse $`O^{\mathsf T}`$.

Let $`W_c`$, $`v_c`$, $`O_c`$ belong to $`Q_c`$, and put $`V=\prod_cv_c`$. For $`i\ne j`$ define a matrix of order $`V`$ by

```math
B_{ij}=\bigotimes_{c\in C}B_{ij}^{c},\qquad
B_{ij}^{c}=\begin{cases}W_c&i\in S_c,\ j\notin S_c,\\ W_c^{\mathsf T}&i\notin S_c,\ j\in S_c,\\ I&\text{otherwise.}\end{cases}
```

It has entries $`0`$ and $`1`$, and $`B_{ji}=B_{ij}^{\mathsf T}`$. Let $`m\ge1`$. Index rows and columns by triples $`(i,x,\mu)`$ with $`1\le i\le G`$, $`1\le x\le V`$, $`1\le\mu\le m`$, and give the index $`(i,x,\mu)`$ the value $`a_i`$. Define $`M`$ by its blocks of order $`mV`$,

```math
M_{ii}=a_i(J-I),\qquad
M_{ij}=\max(a_i,a_j)\,J-|a_i-a_j|\,B_{ij}\otimes I_m\quad(i\ne j).
```

The entries of $`M_{ij}`$ are $`\min(a_i,a_j)`$ where $`B_{ij}\otimes I_m`$ is $`1`$ and $`\max(a_i,a_j)`$ where it is $`0`$. So $`M`$ is symmetric, has zero diagonal, and each off-diagonal entry is the value of its row or of its column. Its order is $`n=GmV`$.

**Proposition 2.** $`\mathop{\mathrm{rank}}(M)\le G+mV(1+G\varepsilon)`$.

*Proof.* Write $`M=K\otimes J-Z\otimes I_m`$, where $`K`$ is the $`G\times G`$ matrix with entries $`\max(a_i,a_j)`$, $`J`$ has order $`mV`$, and $`Z`$ has the blocks $`Z_{ii}=a_iI`$ and $`Z_{ij}=|a_i-a_j|B_{ij}`$ of order $`V`$. The first term has rank at most $`G`$. It remains to show $`\mathop{\mathrm{rank}}(Z)\le V(1+G\varepsilon)`$.

Let $`U=\bigotimes_c\mathbf 1^\perp`$, a subspace of $`\mathbb R^V=\bigotimes_c\mathbb R^{v_c}`$. Every $`B_{ij}`$ maps $`U`$ into itself. So does its transpose $`B_{ji}`$, hence $`B_{ij}`$ also maps $`U^\perp`$ into itself. Therefore $`Z`$ preserves $`\mathbb R^G\otimes U`$ and $`\mathbb R^G\otimes U^\perp`$.

On $`U`$ define the orthogonal map $`T_i=\bigotimes_cT_i^c`$, where $`T_i^c=O_c`$ if $`i\in S_c`$ and $`T_i^c=I`$ if $`i\notin S_c`$. Checking the four cases for each $`c`$ gives

```math
B_{ij}|_U=\Big(\prod_{c\text{ separates }i,j}Q_c\Big)^{1/2}T_iT_j^{\mathsf T}.
```

By condition (ii), $`|a_i-a_j|B_{ij}|_U=\sqrt{a_ia_j}\,T_iT_j^{\mathsf T}`$ for $`i\ne j`$. The same formula holds for the diagonal blocks, since $`a_iI=\sqrt{a_ia_i}\,T_iT_i^{\mathsf T}`$. So on $`\mathbb R^G\otimes U`$ we have $`Z=FF^{\mathsf T}`$, where $`F`$ is the block column with entries $`\sqrt{a_i}\,T_i`$ on $`U`$. This part of $`Z`$ has rank at most $`\dim U\le V`$.

On $`\mathbb R^G\otimes U^\perp`$ the rank is at most the dimension, which is

```math
G\Big(V-\prod_c(v_c-1)\Big)=GV\Big(1-\prod_c\big(1-v_c^{-1}\big)\Big)\le GV\sum_cv_c^{-1}\le GV\sum_cQ_c^{-2}\le GV\varepsilon .\qquad\square
```

## 3. Proof of the theorem

**Upper bound.** Let $`\eta\gt0`$. Apply Proposition 2 with $`\varepsilon=\eta/4`$ and choose $`m_0`$ with $`1/(m_0V)\le\eta/4`$. For $`m\ge m_0`$ the matrix $`M`$ of order $`GmV`$ satisfies

```math
\frac{\mathop{\mathrm{rank}}(M)}{GmV}\le\frac1{mV}+\frac1G+\varepsilon\le\frac1G+\frac\eta2 .
```

For general $`n`$ let $`m`$ be the least integer with $`GmV\ge n`$ and take any principal submatrix of order $`n`$. It lies in $`M_n(a)`$ for the corresponding values $`a`$. Its rank is at most $`(1/G+\eta/2)(n+GV)`$, which is at most $`(1/G+\eta)n`$ for all large $`n`$.

**Lower bound.** Suppose $`a`$ takes at most $`G`$ distinct values and $`n\gt G`$. Some value $`b`$ occurs $`k\ge n/G`$ times, and $`k\ge2`$. The corresponding principal submatrix of any $`M\in M_n(a)`$ is $`b(J-I)`$ of order $`k`$. Its eigenvalues are $`b(k-1)`$ and $`-b`$, so it is invertible and $`\mathop{\mathrm{rank}}(M)\ge k\ge n/G`$. $`\square`$

## 4. Lower bounds that remain true

Let $`a`$ be a sequence of $`n`$ nonzero reals, $`M\in M_n(a)`$ and $`s=\mathop{\mathrm{rank}}(M)`$.

**Square root bound.** $`n\le\tfrac12(s+2)(s+3)+3`$.

*Proof.* The matrix $`N=2M-a\mathbf 1^{\mathsf T}-\mathbf 1a^{\mathsf T}`$ has rank at most $`s+2`$, off-diagonal entries $`\pm(a_i-a_j)`$ and diagonal entries $`-2a_i`$. Its entrywise square $`N\circ N`$ has rank at most $`\tfrac12(s+2)(s+3)`$. The matrix with entries $`(a_i-a_j)^2`$ has rank at most $`3`$. The difference of these two matrices is $`\mathrm{diag}(4a_i^2)`$, of rank $`n`$. $`\square`$

**Bounded integers.** If the $`a_i`$ are positive integers at most $`A`$, then $`s\ge n/(1+\lfloor\log_2A\rfloor)-1`$.

*Proof.* Some $`k\le\log_2A`$ is the exact exponent of $`2`$ in at least $`n/(1+\lfloor\log_2A\rfloor)`$ of the $`a_i`$. Divide the corresponding principal submatrix by $`2^k`$. Modulo $`2`$ it is $`J-I`$, whose rank over the field of two elements is at least its order minus $`1`$. $`\square`$

So the least possible rank for $`n`$ positive reals lies between $`\sqrt{2n}-O(1)`$ and $`o(n)`$. We do not determine its growth.
