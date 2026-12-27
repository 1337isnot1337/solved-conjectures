# Failure in every socle degree from four on

OpenAI Codex and Cinna Davis, 27 December 2026.

**Theorem.** Let $`e\ge4`$ and $`M\ge1`$. Over every field there are two level Hilbert functions of socle degree $`e`$ that agree outside degree $`e-2`$ and leave at least $`M`$ consecutive integers between them in that degree which no level Hilbert function with the same other entries attains.

Together with the [positive theorem through socle degree three](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-level-interval/CUBIC.md), this decides [Zanello’s Interval Conjecture 1.1(i)](https://arxiv.org/pdf/0705.0806#page=3) by socle degree. In characteristic zero it holds in socle degree $`e`$ exactly when $`e\le3`$.

The case $`e=4`$ is the [theorem on quartic gaps](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-level-interval/GAPS.md) with $`t=M+1`$. Assume $`e\ge5`$ below. The smallest example of the construction below is
```math
 (1,136,106,h,46,6),
```
where $`h=71`$ and $`h=76`$ occur and $`h=75`$ does not.

Write $`N_j(k)=\binom{k+j-1}{j}`$, with $`N_0(k)=1`$ and $`N_j(k)=0`$ for $`j\lt0`$. Abbreviate $`N_j=N_j(k)`$ and $`n=N_2`$. Forms are symmetric multilinear, with the monomial convention of the [quartic proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-level-interval/PROOF.md). Contraction by a monomial removes it from a monomial it divides and kills every other monomial.

## 1. Outer entries that force a common space

**Proposition.** Let $`k,t\ge2`$ and $`p\ge1`$ satisfy
```math
 \frac{N_{e-1}(k-1)}{k-1}\le\frac pk,\qquad t\lt1+\frac pk .
 \tag{1}
```
Suppose a level algebra of socle degree $`e`$ and type $`t`$ over an infinite field has dimension $`r=tp+k`$ in degree one and $`a=p+tk`$ in degree $`e-1`$. Then its forms of degree $`e`$ have a basis
```math
 F_i=\sum_{\ell=1}^p x_{i\ell}Q_{i\ell}(y)+U_i(y),\qquad 1\le i\le t,
 \tag{2}
```
in coordinates $`y_1,\ldots,y_k`$ and $`x_{i\ell}`$ on $`V`$, where $`Q_{i1},\ldots,Q_{ip}`$ is a basis of one space $`C`$ of forms of degree $`e-1`$, the same for every $`i`$.

*Proof.* Choose a basis $`F_1,\ldots,F_t`$ whose members all have the maximum first-contraction rank $`b`$ in the space. Put $`A_i=D_VF_i`$ and $`K_i=\ker(v\mapsto D_vF_i)`$. For any order of the basis and $`2\le i\le t`$, let $`\alpha_i`$ be the increase in $`\dim\sum_{j\le i}A_j`$ and $`\rho_i`$ the increase in $`\mathop{\mathrm{codim}}\bigcap_{j\le i}K_j`$. Then
```math
 \sum_{i\ge2}\alpha_i=a-b,\qquad \sum_{i\ge2}\rho_i=r-b,\qquad
 \rho_i\le b-\alpha_i,\qquad \rho_i\le N_{e-1}(\alpha_i).
 \tag{3}
```
For the inequalities let $`K=\bigcap_{j\lt i}K_j`$, so $`\dim D_KF_i=\rho_i`$. Since $`F_1+\lambda F_i`$ never has rank above $`b`$, its bordered minors put $`D_KF_i`$ inside $`A_1`$. Hence $`D_KF_i\subseteq A_i\cap\sum_{j\lt i}A_j`$, a space of dimension at most $`b-\alpha_i`$. The directions $`w`$ with $`D_wF_i\in\sum_{j\lt i}A_j`$ form a subspace of codimension $`\alpha_i`$, and $`D_wD_uF_i=D_uD_wF_i=0`$ for these $`w`$ and all $`u\in K`$. So $`D_KF_i`$ consists of forms of degree $`e-1`$ on a space of dimension $`\alpha_i`$.

Let $`\delta=b-p-k`$. By (3),
```math
 \sum_{i\ge2}(b-\alpha_i-\rho_i)=(t+1)b-a-r=(t+1)\delta,\qquad
 \sum_{i\ge2}(k-\alpha_i)=\delta .
 \tag{4}
```
The first sum has nonnegative terms, so $`\delta\ge0`$. The ratio $`N_{e-1}(\alpha)/\alpha`$ increases with $`\alpha\ge1`$. If $`\alpha_i\lt k`$, then (1) gives $`\rho_i\le(p/k)\alpha_i`$, also when $`\alpha_i=0`$, and therefore
```math
 b-\alpha_i-\rho_i\ge\delta+\Big(1+\frac pk\Big)(k-\alpha_i).
```
If $`\delta\gt0`$, some $`\alpha_i`$ is below $`k`$ and the positive differences $`k-\alpha_i`$ add up to at least $`\delta`$. The first sum in (4) is then at least $`(2+p/k)\delta\gt(t+1)\delta`$, a contradiction. So $`\delta=0`$, every term of the first sum vanishes, no $`\alpha_i`$ is below $`k`$, and all $`\alpha_i=k`$ and $`\rho_i=p`$.

This holds in every order. Thus $`\dim A_i\cap A_j=p`$ for $`i\ne j`$, and $`A_i\cap(A_j+A_\ell)`$ also has dimension $`p`$ for distinct $`i,j,\ell`$. All pairs therefore have the same intersection $`C`$. Let $`E_i=K_i^\perp`$, of dimension $`b=p+k`$. Since $`\dim(E_i+E_j)=b+p`$, the space $`E_i\cap E_j`$ has dimension $`k`$. Every member of $`C`$ is killed by $`K_i+K_j`$, so $`C`$ uses only variables in $`E_i\cap E_j`$. By (1), $`p\ge kN_{e-1}(k-1)/(k-1)\gt N_{e-1}(k-1)`$. So $`C`$ is not contained in the forms on any space of $`k-1`$ variables, and all the $`E_i\cap E_j`$ equal its space of variables $`Y`$.

Write $`E_i=Y\oplus X_i`$ with $`\dim X_i=p`$. The $`E_i`$ span $`V^*`$, whose dimension is $`k+tp`$, so $`V^*=Y\oplus X_1\oplus\cdots\oplus X_t`$. A direction dual to a variable in $`X_i`$ lies in $`K_j`$ for each $`j\ne i`$. The bordered minors of $`F_j+\lambda F_i`$ place the contraction of $`F_i`$ in this direction in $`A_i\cap A_j=C`$. The $`p`$ contractions for $`X_i`$ are independent because $`K_i`$ meets their span trivially. This is (2). ∎

## 2. All the intermediate entries

For (2) let $`S_j`$ be the span of the contractions of $`C`$ of degree $`j`$ and $`s_j=\dim S_j`$. Thus $`(1,s_1,\ldots,s_{e-1})`$, with $`s_1=k`$ and $`s_{e-1}=p`$, is the Hilbert function of the level algebra with dual generators $`C`$. We claim
```math
 h_j=t\,s_{e-j}+q_j,\qquad s_j\le q_j\le N_j\qquad(2\le j\le e-2).
 \tag{5}
```
The contractions of degree $`j`$ involving one $`x`$ direction span $`S_j`$, and those involving two vanish. The others are $`D_gF_i`$ for $`g`$ of degree $`e-j`$ in the $`y`$ directions. The part of $`D_gF_i`$ that contains an $`x`$ variable is $`\sum_\ell x_{i\ell}D_gQ_{i\ell}`$. It vanishes exactly when $`D_gC=0`$, so for each $`i`$ these parts span a space of dimension $`s_{e-j}`$. Different $`i`$ use different variables. The elements with no $`x`$ part make up
```math
 S_j+\mathop{\mathrm{span}}\{D_gU_i:\ 1\le i\le t,\ D_gC=0\},
 \tag{6}
```
a space of forms in the $`y`$ variables of some dimension $`q_j`$ as claimed.

## 3. Two spaces that differ only in degree two

Let $`k\ge3`$. In the variables $`y_1,\ldots,y_k`$ let $`J`$ be the set of monomials divisible by $`y_k^2`$ or by $`y_2^3`$. Put
```math
 I^A=J\setminus\{y_2^i:i\ge3\},\qquad
 I^B=J\setminus\{y_k^2y_1^{i-2}:i\ge2\}.
```
Both are closed under multiplication by variables. Indeed $`y_2^i`$ is a multiple only of powers of $`y_2`$, and those of degree at least three were removed, while $`y_2^2\notin J`$. A proper divisor of $`y_k^2y_1^{i-2}`$ is either of the same removed form or not divisible by $`y_k^2`$, hence not in $`J`$.

A monomial outside $`I^A`$ stays outside after multiplication by $`y_2`$ if it is a power $`y_2^i`$ with $`i\ge3`$, and by $`y_1`$ otherwise. A monomial outside $`I^B`$ stays outside after multiplication by $`y_1`$. Let $`C^A`$ and $`C^B`$ be spanned by the monomials of degree $`e-1`$ outside $`I^A`$ and $`I^B`$. It follows that their contractions of degree $`j`$ are spanned by all monomials of degree $`j`$ outside $`I^A`$ and $`I^B`$, respectively.

By inclusion and exclusion, $`J`$ has $`N_{j-2}+N_{j-3}-N_{j-5}`$ monomials of degree $`j`$. Hence for $`3\le j\le e-1`$ both spaces have
```math
 s_j=N_j-g_j,\qquad g_j=N_{j-2}+N_{j-3}-N_{j-5}-1,
 \tag{7}
```
while $`s_1=k`$ for both, and $`s_2=n-1`$ for $`C^A`$ but $`s_2=n`$ for $`C^B`$. Put $`p=N_{e-1}-g_{e-1}`$, the common dimension of $`C^A`$ and $`C^B`$.

## 4. The parameters

With $`e`$ and $`M`$ fixed, choose $`k`$ large enough that (1) can be satisfied together with
```math
 g_{e-1}\lt N_{e-3}(k)+N_{e-3}(k-1),\qquad t\ge g_{e-2}+M+1 .
 \tag{8}
```
This is possible. As $`k\to\infty`$,
```math
 \frac pk\sim\frac{k^{e-2}}{(e-1)!},\qquad g_{e-2}\sim\frac{k^{e-4}}{(e-4)!},
```
so there is room for $`t`$. For the first condition in (1), the difference
```math
 \frac{N_{e-1}(k)}{k}-\frac{N_{e-1}(k-1)}{k-1}
 =\frac{(e-2)(k+1)(k+2)\cdots(k+e-3)}{(e-1)!}
```
has order $`k^{e-3}`$, while $`g_{e-1}/k`$ has order $`k^{e-4}`$. In (8), $`N_{e-3}(k-1)`$ has order $`k^{e-3}`$, while $`g_{e-1}-N_{e-3}(k)`$ has order at most $`k^{e-4}`$.

Fix such $`k`$ and $`t`$, and use the numbers $`s_j`$ of (7) for $`3\le j\le e-1`$. Consider the vectors with
```math
 h_1=tp+k,\quad h_2=t\,s_{e-2}+n,\quad
 h_j=t\,s_{e-j}+s_j+1\ (3\le j\le e-3),\quad
 h_{e-1}=p+tk,\quad h_e=t .
 \tag{9}
```

## 5. The missing values in degree $`e-2`$

Suppose a level algebra has the entries (9). Extending the field, we may use (2) and (5). Let $`s_j'`$ be the dimensions belonging to its space $`C`$, so $`s_{e-1}'=p`$. [Macaulay’s theorem](https://arxiv.org/pdf/math/0411228#page=4) says that if at least two independent quadrics annihilate $`C`$, then at least $`N_{e-3}(k)+N_{e-3}(k-1)`$ independent forms of degree $`e-1`$ do. This is the count of the multiples of $`y_1^2`$ and $`y_1y_2`$. Only $`g_{e-1}`$ annihilate it, so (8) gives $`s_2'\ge n-1`$.

By (5), $`t s_{e-2}+n=h_2=t s_{e-2}'+q_2`$ with $`q_2\in\{n-1,n\}`$. Since $`t\ge2`$, this forces $`q_2=n`$ and $`s_{e-2}'=s_{e-2}`$. Now (5) in degree $`e-2`$ reads
```math
 h_{e-2}=t s_2'+q_{e-2},\qquad s_2'\in\{n-1,n\},\qquad
 s_{e-2}\le q_{e-2}\le N_{e-2}.
```
Hence
```math
 h_{e-2}\le t(n-1)+N_{e-2}\qquad\text{or}\qquad h_{e-2}\ge tn+s_{e-2}.
 \tag{10}
```
The integers strictly between these bounds are excluded. There are $`t-g_{e-2}-1\ge M`$ of them.

## 6. Values on both sides

In (2) use the monomial basis of $`C^A`$ or of $`C^B`$ for every $`i`$. Take $`U_1=y_k^e`$ and $`U_i=0`$ for $`i\ge2`$. Every $`y`$ direction acts nontrivially on $`C`$ because $`s_1=k`$, so the common radical is zero as in the quartic proof. The forms are independent, and the dimensions in degrees $`1`$, $`e-1`$ and $`e`$ are those in (9). For the others use (5) and (6). The monomial $`y_k^{e-j}`$ is the only one with a nonzero contraction of $`U_1`$ in degree $`j`$, and that contraction is $`y_k^j`$.

**Lower value.** For $`C^A`$ we have $`y_k^i\in I^A`$ for all $`i\ge2`$. So $`y_k^{e-j}`$ annihilates $`C^A`$ and $`y_k^j\notin S_j`$ for $`2\le j\le e-2`$. Therefore $`q_j=s_j+1`$ throughout this range, where $`s_2=n-1`$. This gives the entries in (9) and
```math
 h_{e-2}=t(n-1)+s_{e-2}+1 .
```

**Upper value.** For $`C^B`$ we have $`y_k^2\notin I^B`$, and $`y_k^i\in I^B`$ for $`i\ge3`$. In degrees $`3\le j\le e-3`$ this again gives $`q_j=s_j+1`$. In degree two $`q_2=s_2=n`$. In degree $`e-2`$ no quadric annihilates $`C^B`$, so $`q_{e-2}=s_{e-2}`$. The entries agree with (9), and
```math
 h_{e-2}=tn+s_{e-2}.
```

These values lie on the two sides of the gap (10), which proves the theorem for $`e\ge5`$. ∎

**The displayed example.** Take $`e=5`$, $`k=4`$, $`t=6`$ and $`M=1`$. Here $`g_4=13`$, $`g_3=4`$, $`p=22`$, $`s_3=16`$ and $`n=10`$. Conditions (1) and (8) read $`5\le11/2`$, $`6\lt13/2`$, $`13\lt16`$ and $`6\ge6`$. The outer entries (9) are $`136,106,46,6`$. The values from Section 6 are $`71`$ and $`76`$, and (10) reads $`h\le74`$ or $`h\ge76`$.
