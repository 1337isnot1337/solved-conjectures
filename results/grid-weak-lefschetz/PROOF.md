# Nonsquare grids fail the weak Lefschetz property

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3606](https://github.com/1337isnot1337/solved-conjectures/issues/3606)

We prove [Conjecture 8.1](https://arxiv.org/pdf/2406.09571#page=13) of Favacchio and Migliore.

## 1. Statement

Let $`K`$ be a field of characteristic zero and $`R=K[x_1,\ldots,x_4]`$. Let $`Q`$ be a smooth quadric in $`\mathbb P^3`$, let $`\lambda_1,\ldots,\lambda_a`$ be lines of one ruling and $`\mu_1,\ldots,\mu_b`$ lines of the other, with $`2\le a\le b`$. The set $`X`$ of the $`ab`$ points $`\lambda_i\cap\mu_j`$ is an *$`a\times b`$ grid*. For $`d\ge1`$ let $`A=A_{X,d}`$ be the quotient of $`R`$ by the $`d`$-th powers of the $`ab`$ linear forms dual to the points of $`X`$.

A graded algebra $`A`$ has the *weak Lefschetz property* (WLP) if for a general linear form $`\ell`$ every map $`\times\ell:A_{j-1}\to A_j`$ is injective or surjective.

**Theorem 1.** If $`b>a\ge2`$ and $`d\ge a`$, then $`A_{X,d}`$ fails the WLP.

This is Conjecture 8.1. With the results of Favacchio and Migliore it gives a complete answer.

**Corollary 2.** Let $`2\le a\le b`$ and $`d\ge1`$. Then $`A_{X,d}`$ has the WLP if and only if $`d\le a-1`$, or $`a=b`$ and $`a-1`$ divides $`d`$.

We may extend $`K`$ and assume that it is algebraically closed. From now on $`2\le a\le b`$ and $`d\ge a`$. Put $`\delta=b-a\ge0`$ and write
```math
d=(a-1)q+r,\quad 1\le r\le a-1,\qquad t=d+q-1=aq+r-1,\qquad s_m=(a-1)m+r .
```
Then $`q\ge1`$. Let $`h(j)=\dim A_j`$ and $`c_j=\dim(A/\ell A)_j`$ for a general linear form $`\ell`$. We write $`x_+=\max(x,0)`$, and $`B(x)=\binom x2`$ for integers $`x\ge0`$ and $`B(x)=0`$ for $`x\lt 0`$. So forms of degree $`n`$ in three variables have dimension $`B(n+2)`$ for every integer $`n`$, and
```math
B(x+1)-B(x)=x_+,\qquad B(x+1)=\sum_{l=1}^{x}l\quad(x\ge0).
\tag{1}
```

**Plan.** We show that $`c_t\gt 0`$. So the WLP would force $`h(t)=V`$ with $`V=\sum_{j\le t}c_j`$. Division by powers of $`Q`$ gives an explicit bound $`h(t)\le U`$. We then prove $`U\lt V`$.

## 2. The value forced by the WLP

For $`j\lt d`$ we have $`A_j=R_j`$ and $`c_j=B(j+2)`$. The sum of these $`c_j`$ is $`\binom{d+2}3`$.

Let $`j=d+\beta-1`$ with $`1\le\beta\le q`$. Let $`P`$ be the point dual to $`\ell`$ and $`\overline X`$ the projection of $`X`$ from $`P`$ to a plane. As $`P`$ is general, the images of the $`\lambda_i`$ and $`\mu_j`$ are $`a+b`$ distinct lines, and the $`ab`$ points of $`\overline X`$ are distinct. Let $`F`$ and $`G`$ be the products of the equations of the first $`a`$ and the last $`b`$ lines. Then $`\overline X`$ is the complete intersection $`F=G=0`$. The algebra $`A/\ell A`$ is the quotient of a polynomial ring in three variables by the $`d`$-th powers of the linear forms dual to the points of $`\overline X`$. By Macaulay duality its part of degree $`d+\beta-1`$ has the dimension of the space of forms of this degree that vanish to order $`(d+\beta-1)-d+1=\beta`$ at the points of $`\overline X`$. Powers of a complete intersection have no embedded primes, so these forms are the elements of $`(F,G)^\beta`$:
```math
c_{d+\beta-1}=\dim[(F,G)^\beta]_{d+\beta-1}.
```
This is [[FM, Lemma 4.1(a)]](https://arxiv.org/pdf/2406.09571#page=5), where the printed exponent $`t`$ should be $`t+1`$, as in its proof.

The ideal $`(F,G)^\beta`$ has the generators $`F^{\beta-i}G^i`$, $`0\le i\le\beta`$. Its syzygies are free on the $`\beta`$ relations between consecutive generators, in the degrees $`a(\beta-i)+b(i+1)`$ with $`0\le i\le\beta-1`$. Put $`m=q-\beta`$. Then $`d+\beta-1=a\beta+s_m-1`$, and
```math
c_{d+\beta-1}=\sum_{i=0}^{\beta}B(s_m+1-\delta i)-\sum_{i=1}^{\beta}B(s_{m-1}-\delta i),\qquad s_{-1}=r+1-a\le0 .
\tag{2}
```
For $`\beta=q`$ the first term is $`B(r+1)\ge1`$ and the second sum is zero. So $`c_t\ge1`$. The algebra $`A/\ell A`$ is generated in degree one, so $`c_j\ge1`$ for all $`j\le t`$.

Suppose that $`A`$ has the WLP. For $`j\le t`$ the map $`\times\ell:A_{j-1}\to A_j`$ is not surjective, so it is injective and $`h(j)=h(j-1)+c_j`$. Hence $`h(t)=V`$, where
```math
V=\sum_{j=0}^tc_j=\binom{d+2}3+\sum_{\beta=1}^{q}c_{d+\beta-1}.
```

We sum (2) over $`m=0,\ldots,q-1`$, with $`\beta=q-m`$. The second sum is zero for $`m=0`$. For $`m\ge1`$ we combine it with the first sum for $`m-1`$. By (1) this gives
```math
V=\binom{d+2}3+\sum_{m=0}^{q-1}\left[B(s_m+1)+B(s_m+1-\delta(q-m))+\sum_{i=1}^{q-m-1}(s_m-\delta i)_+\right].
\tag{3}
```

## 3. An upper bound for $`h(t)`$

By Macaulay duality $`h(t)=\dim[I_X^{(q)}]_t`$, where $`I_X^{(\alpha)}`$ is the ideal of forms that vanish to order $`\alpha`$ at the points of $`X`$.

Let $`Z\subset\mathbb P^1\times\mathbb P^1`$ be the grid $`X`$ under $`Q\cong\mathbb P^1\times\mathbb P^1`$. Forms of degree $`j`$ restrict to bihomogeneous forms of bidegree $`(j,j)`$. Let $`\alpha\ge1`$ and $`H\in[I_X^{(\alpha)}]_j`$. The restriction $`H|_Q`$ vanishes to order $`\alpha`$ on $`Z`$. If $`H|_Q=0`$, then $`H=QH'`$, and $`H'\in I_X^{(\alpha-1)}`$ because $`Q`$ is smooth and vanishes to order exactly one at each point. So
```math
\dim[I_X^{(\alpha)}]_j\le\dim[I_X^{(\alpha-1)}]_{j-2}+\dim[I_Z^{(\alpha)}]_{(j,j)} .
```
We use this for $`\alpha=q,q-1,\ldots,1`$, starting with $`j=t`$. Note that $`t-2q=(a-2)q+r-1\ge0`$. This gives
```math
h(t)\le U:=\dim R_{t-2q}+\sum_{m=0}^{q-1}\zeta_m,\qquad \zeta_m=\dim[I_Z^{(q-m)}]_{(t-2m,\,t-2m)} .
\tag{4}
```

**The numbers $`\zeta_m`$.** Let $`f\in K[x_0,x_1]`$ and $`g\in K[y_0,y_1]`$ be the forms of degrees $`a`$ and $`b`$ that define $`Z`$. They form a regular sequence, so $`(f,g)^\beta`$ has no embedded primes. The form $`f`$ and the form $`g`$ have simple roots, so $`I_Z^{(\beta)}=(f,g)^\beta`$. Let $`\beta=q-m`$ and
```math
n=t-2m+1=a\beta+\sigma,\qquad \sigma=s_m-m=(a-2)m+r\ge1 .
```
The part of $`(f,g)^\beta`$ in bidegree $`(n-1,n-1)`$ is $`\sum_{i=0}^\beta \mathcal F_i\otimes\mathcal G_{\beta-i}`$, where $`\mathcal F_i=f^iK[x_0,x_1]_{n-1-ai}`$ and $`\mathcal G_i=g^iK[y_0,y_1]_{n-1-bi}`$. These are decreasing chains of subspaces with $`\dim\mathcal F_i=n-ai`$ for $`i\le\beta`$ and $`\dim\mathcal G_i=(n-bi)_+`$. With bases adapted to the two chains one counts
```math
\zeta_m=\sum_{i=0}^{\beta-1}(\dim\mathcal F_i-\dim\mathcal F_{i+1})\dim\mathcal G_{\beta-i}+\dim\mathcal F_\beta\dim\mathcal G_0
=a\sum_{i=1}^{\beta}(n-bi)_++n\sigma .
\tag{5}
```

**Reindexing.** Only the terms $`(n-bi)_+`$ depend on $`b`$. We have $`n-bi=\sigma+a(\beta-i)-\delta i`$. Put $`e=q-i`$ and $`u=\beta-i=e-m`$. Then $`0\le u\le e\le q-1`$, and
```math
n-bi=(a-2)(e-u)+r+au-\delta(q-e)=s_e-e+2u-\delta(q-e).
```
Every pair $`(e,u)`$ with $`0\le u\le e\le q-1`$ occurs exactly once. So
```math
U=U_0+a\sum_{e=0}^{q-1}\sum_{u=0}^{e}(s_e-e+2u-\delta(q-e))_+
\tag{6}
```
with a number $`U_0`$ that depends only on $`a,q,r`$.

## 4. The case $`\delta=0`$

**Lemma 3.** For $`b=a`$ we have $`V-U=q\binom{a-r}2`$.

*Proof.* Let $`b=a`$. Then (5) gives $`\zeta_m=n^2-a^2\binom{\beta+1}2`$. As $`\dim R_j=(j+1)^2+\dim R_{j-2}`$, we obtain
```math
U=\binom{t+3}3-a^2\sum_{\beta=1}^q\binom{\beta+1}2 .
```
Formula (2) gives $`c_{d+\beta-1}=(\beta+1)B(s_m+1)-\beta B(s_{m-1})`$ with $`s_{m-1}=s_m+1-a`$. The identity
```math
(\beta+1)\binom y2-\beta\binom{y-a}2=\binom{y+a\beta}2-a^2\binom{\beta+1}2
```
holds for polynomials in $`y`$. Let $`y=s_m+1`$. Then $`y+a\beta=d+\beta+1`$. If $`m\ge1`$, then $`s_{m-1}\ge0`$, so $`c_{d+\beta-1}`$ is the right side. If $`m=0`$, then $`B(s_{-1})=0`$, while the binomial coefficient of $`s_{-1}=r+1-a`$ is $`\binom{r+1-a}2=\binom{a-r}2`$. So $`c_t`$ is the right side plus $`q\binom{a-r}2`$. The numbers $`\binom{d+\beta+1}2`$, $`1\le\beta\le q`$, and $`\binom{d+2}3`$ add up to $`\binom{d+q+2}3=\binom{t+3}3`$. This proves the lemma. ∎

## 5. The comparison for $`\delta\ge1`$

Fix $`a,q,r`$ and let $`\delta`$ vary. For $`0\le e\le q-1`$ let $`x_e=\delta(q-e)`$, and consider two finite multisets of integers:

* $`L_e`$ consists of $`a`$ copies of each number $`s_e-e+2u`$ with $`0\le u\le e`$.
* $`M_e`$ consists of the numbers $`1,2,\ldots,s_e`$ and the numbers $`s_0,s_1,\ldots,s_{e-1}`$.

By (1), $`B(s_e+1-x_e)=\sum_{l=1}^{s_e}(l-x_e)_+`$. In the last sum of (3) we put $`i=q-e`$. The condition $`1\le i\le q-m-1`$ becomes $`m\lt e\le q-1`$. So (3) and (6) say
```math
V=V_0+\sum_{e=0}^{q-1}\sum_{z\in M_e}(z-x_e)_+,\qquad U=U_0+\sum_{e=0}^{q-1}\sum_{y\in L_e}(y-x_e)_+ ,
```
where $`V_0`$ and $`U_0`$ depend only on $`a,q,r`$. All elements of $`L_e`$ and $`M_e`$ are positive, since $`s_e-e=(a-2)e+r\ge r\ge1`$. We use $`(y-x)_+=y-\min(y,x)`$ for $`x\ge0`$ and compare with $`\delta=0`$, where all $`x_e`$ are zero. By Lemma 3
```math
V-U=q\binom{a-r}2+\sum_{e=0}^{q-1}\left[\sum_{y\in L_e}\min(y,x_e)-\sum_{z\in M_e}\min(z,x_e)\right].
\tag{7}
```

**Lemma 4.** There is an injective map $`M_e\to L_e`$ of multisets that sends every $`z`$ to some $`y\ge z`$. Exactly $`a-r`$ elements of $`L_e`$ are not in the image.

*Proof.* We have $`|L_e|=a(e+1)`$ and $`|M_e|=s_e+e=ae+r`$, which gives the second claim. For the first claim, list both multisets in decreasing order. It suffices to show for every integer $`v`$ that $`M_e`$ has at most as many elements $`\ge v`$ as $`L_e`$.

For $`v\le s_e-e`$ all elements of $`L_e`$ count, and $`|M_e|\lt |L_e|`$. For $`v\gt s_e`$ no element of $`M_e`$ counts. Let $`v=s_e-e+w`$ with $`1\le w\le e`$. In $`L_e`$ the numbers with $`2u\ge w`$ count. There are at least
```math
a\left(e+1-\frac{w+1}2\right)\ge2e+1-w
```
of them. In $`M_e`$ we count $`e-w+1`$ of the numbers $`1,\ldots,s_e`$. The number $`s_m=s_e-(a-1)(e-m)`$ with $`m\lt e`$ counts only if $`(a-1)(e-m)\le e-w`$. This allows at most $`e-w`$ values of $`m`$. The total is at most $`2e-2w+1\le2e+1-w`$. ∎

**Proof of Theorem 1.** Let $`b\gt a`$. Then $`x_e\ge1`$ for all $`e\le q-1`$. The function $`\min(\,\cdot\,,x_e)`$ is increasing, and it is at least 1 on $`L_e`$. By Lemma 4 every bracket in (7) is at least $`a-r`$. So
```math
V-h(t)\ge V-U\ge q\binom{a-r}2+q(a-r)=q\binom{a-r+1}2\ge1 .
```
By Section 2 the WLP would give $`h(t)=V`$. So $`A`$ fails the WLP. ∎

**Proof of Corollary 2.** For $`d\le a-1`$ the WLP holds by [[FM, Corollary 3.5]](https://arxiv.org/pdf/2406.09571#page=5). Let $`d\ge a`$. For $`b\gt a`$ the WLP fails by Theorem 1. For $`b=a`$ it holds if $`a-1`$ divides $`d`$, by [[FM, Theorem 6.4]](https://arxiv.org/pdf/2406.09571#page=10), and fails otherwise, by [[FM, Theorem 6.1]](https://arxiv.org/pdf/2406.09571#page=8). The failure also follows from Lemma 3: if $`a-1`$ does not divide $`d`$, then $`r\le a-2`$ and $`V-h(t)\ge q\binom{a-r}2\ge1`$. ∎

**Remark.** The number $`V-h(t)`$ is the sum of the dimensions of the kernels of $`\times\ell:A_{j-1}\to A_j`$ for $`j\le t`$. So these kernels have total dimension at least $`q\binom{a-r+1}2`$ if $`b\gt a`$. None of these maps is surjective.

## Source

[FM] G. Favacchio and J. Migliore, [*On the weak Lefschetz property for certain ideals generated by powers of linear forms*](https://arxiv.org/abs/2406.09571), Kyoto Journal of Mathematics, to appear. Their numbers $`q'`$ and $`r'`$ in Section 8 are our $`q`$ and $`r`$.
