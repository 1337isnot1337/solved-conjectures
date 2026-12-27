# Proof of Conjecture 5.4 of Banerjee, Bringmann and Keith

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

This continues the [proof of Conjecture 5.2](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bbk-q-product-monotonicity/PROOF.md) and uses its notation. Below, "the first proof" means that page. The source is K. Banerjee, K. Bringmann, W. J. Keith, *On a conjecture of Andrews and Bachraoui*, [arXiv:2601.04014v1](https://arxiv.org/abs/2601.04014v1), Section 5. Conjecture 5.4 there says that $`G_{k,n}=\sum_{j=0}^nz_{k,j}(q)/(1-q^{2j+1})`$ with $`z_{k,j}`$ that have nonnegative coefficients. The notation there omits that the $`z_{k,j}`$ depend on $`n`$ too. No family serves all $`n`$ at once: for $`k=1`$ we have $`G_{1,0}=1/(1-q)`$ and $`G_{1,1}=1/(1-q^3)`$, and their difference has negative coefficients.

**Theorem 3.** For all $`k\ge1`$ and $`n\ge0`$ there are polynomials $`z_{k,j}=z_{k,n,j}`$ with nonnegative integer coefficients such that

```math
G_{k,n}(q)=\frac{(q^{2k-1};q^2)_n}{(q;q^2)_{n+1}}=\sum_{j=0}^n\frac{z_{k,j}(q)}{1-q^{2j+1}} .
```

Call a power series *split* for $`a`$ if it equals $`\sum_{j=1}^aw_j(q)/(1-q^{2j+1})`$ with polynomials $`w_j`$ that have nonnegative integer coefficients. Sums of split series, and products of a split series with a polynomial with nonnegative integer coefficients, are split.

**Theorem 4.** If $`1\le a\lt b`$, then $`P_{a,b}`$ is split for $`a`$.

## 1. Theorem 4 implies Theorem 3

For $`k=1`$ we have $`G_{1,n}=1/(1-q^{2n+1})`$. Let $`k\ge n+1`$. By Section 1 of the first proof with $`a=i`$ and $`b=k+n-i-1`$,

```math
G_{k,n}=\frac1{1-q}+\sum_{i=1}^n\bigl(G_{k+n-i,\,i}-G_{k+n-i+1,\,i-1}\bigr),\qquad
G_{k+n-i,\,i}-G_{k+n-i+1,\,i-1}=q^{2a+1}(1+q)\sum_{l=0}^{b-a-1}q^{2l}\cdot P_{a,b} .
```

Here $`b-a=k+n-2i-1\ge0`$. If $`b=a`$ the difference is $`0`$, and otherwise Theorem 4 applies. So Theorem 3 holds for $`k\ge n+1`$. If $`2\le k\le n`$, then $`G_{k,n}=G_{n+2,k-2}`$ by Lemma 5.3 of the source, and $`n+2\ge(k-2)+1`$. This case is covered, and only $`j\le k-2`$ occurs.

Since $`P_{1,b}=1/(1-q^3)`$, let $`a\ge2`$ from now on.

## 2. Large $`b`$

**Lemma 1.** If the hypothesis of Lemma 2.1 of the first proof holds for $`(a,b)`$, then $`P_{a,b}`$ is split for $`a`$.

*Proof.* By the proof of that lemma, $`P_{a,b}`$ is the Hilbert series of $`L=R/(F_1,\dots,F_{a-1})`$, where $`R=\mathbb C[z_1,\dots,z_a]`$, $`\deg z_j=x_j=2j+1`$, and the $`F_j`$ form a homogeneous regular sequence. So $`L`$ is Cohen–Macaulay of dimension $`1`$, and no nonzero element of $`L`$ is annihilated by a power of the ideal $`(z_1,\dots,z_a)`$.

Let $`L_0=L`$ and let $`L_j`$ be the submodule of all elements of $`L_{j-1}`$ that are annihilated by a power of $`z_j`$. An element of $`L_a`$ is annihilated by a power of every $`z_j`$, so $`L_a=0`$. Put $`Q_j=L_{j-1}/L_j`$. Multiplication by $`z_j`$ is injective on $`Q_j`$, and $`\dim Q_j\le1`$. So $`Q_j/z_jQ_j`$ has dimension at most $`0`$, which means that it is a finite-dimensional vector space. Let $`w_j`$ be its Hilbert series, a polynomial with nonnegative integer coefficients. The exact sequence $`0\to Q_j(-x_j)\to Q_j\to Q_j/z_jQ_j\to0`$ shows that $`Q_j`$ has the Hilbert series $`w_j/(1-q^{x_j})`$. Adding over $`j`$ gives the claim. $`\square`$

By Proposition 2.2 of the first proof this proves Theorem 4 if $`b\ge2a^2-2a-1`$, and also if $`a\ge6`$ and $`b\ge a^2+3a`$. In particular $`a=2`$ is done.

## 3. A criterion

Let $`a\ge3`$, $`b\gt a`$ and $`N=(a-1)(b-1)`$. As in the first proof let $`c`$, $`R_\zeta`$, $`s_m`$ and $`D=2N-3`$ belong to $`P=P_{a,b}`$, and let $`y(m)=p_m-p_{m-3}`$ be the coefficients of $`(1-q^3)P`$, where $`p_j=0`$ for $`j\lt0`$. Let $`\Delta=\{3,5,\dots,2a+1\}`$. For $`d\in\Delta`$ let $`\Phi_d`$ be the sum of $`|R_\zeta|`$ over the poles $`\zeta`$ of order $`d`$, and

```math
\varphi_d(m)=\sum_{\mathrm{ord}\,\zeta=d}R_\zeta\zeta^{-m},\qquad\text{so}\qquad s_m=c+\sum_{d\in\Delta}\varphi_d(m),\quad|\varphi_d|\le\Phi_d .
```

For $`d\in\Delta`$, $`d\ge5`$, let $`\tau_d`$ be the number of $`e\in\Delta`$ with $`e\ne d`$ such that $`e\mid d`$ or $`d\mid e`$, and let $`\tau(a)=\sum_{d\ge5}\tau_d`$. Each pair $`\{e,d\}`$ is counted at most twice, so $`\tau(a)\le a^2`$.

**Lemma 2.** There are functions $`g_d:\mathbb Z\to\mathbb Z`$ for $`d\in\Delta`$ such that $`g_d`$ has period $`d`$, $`s_m=\sum_{d\in\Delta}g_d(m)`$ for all $`m`$, and $`\max g_d-\min g_d\le2\Phi_d+\tau_d`$ for $`d\ge5`$.

*Proof.* The sequence $`s`$ is periodic and equals $`p_m`$ for large $`m`$, so its values are integers.

*Step 1: integer functions $`g_d^0`$ with period $`d`$ and sum $`s`$.* Let $`C_e(q)`$ be the $`e`$-th cyclotomic polynomial and $`\Psi=\prod C_e`$ over all odd $`e\le2a+1`$, including $`e=1`$. For $`d\in\Delta`$ the polynomial $`1-q^d`$ divides $`\Psi`$ in $`\mathbb Z[q]`$. We claim that the quotients $`\Psi/(1-q^d)`$, $`d\in\Delta`$, generate the unit ideal of $`\mathbb Z[q]`$. Otherwise they lie in a maximal ideal. Its residue field is finite, of characteristic $`p`$, say, and all quotients vanish at the image $`\alpha`$ of $`q`$. As $`\Psi(0)=\pm1`$, $`\alpha\ne0`$. Let $`f`$ be the multiplicative order of $`\alpha`$, so $`p\nmid f`$. Modulo $`p`$ we have $`C_{e'p^i}=C_{e'}^{\phi(p^i)}`$ for $`p\nmid e'`$ (with Euler's function $`\phi`$), and $`\alpha`$ is a root of $`C_{e'}`$ only for $`e'=f`$, where it is a simple root.

* If $`f`$ is even or $`f\gt2a+1`$, then $`\Psi(\alpha)\ne0`$, a contradiction.
* Otherwise let $`I\ge0`$ be the largest integer such that $`fp^I`$ is odd and at most $`2a+1`$. The multiplicity of $`\alpha`$ in $`\Psi`$ is $`\sum_{i\le I}\phi(p^i)=p^I`$. If $`fp^I\ge3`$, take $`d=fp^I\in\Delta`$. The multiplicity of $`\alpha`$ in $`1-q^d`$ is also $`p^I`$. If $`fp^I=1`$, then $`\alpha=1`$ and $`p\ne3`$, and we take $`d=3`$. The multiplicity of $`1`$ in $`1-q^3`$ is $`1=p^I`$. In both cases $`\Psi/(1-q^d)`$ does not vanish at $`\alpha`$, a contradiction.

So $`1=\sum_du_d\Psi/(1-q^d)`$ with $`u_d\in\mathbb Z[q]`$. The series $`\mathcal S(q)=\sum_{m\ge0}s_mq^m`$ has at most simple poles, all at roots of $`\Psi`$, so $`T=\Psi\,\mathcal S`$ is a polynomial, with integer coefficients. Hence $`\mathcal S=\sum_dTu_d/(1-q^d)`$. Division with remainder gives $`\mathcal S=v+\sum_dr_d/(1-q^d)`$ with $`v,r_d\in\mathbb Z[q]`$ and $`\deg r_d\lt d`$. Here $`\mathcal S`$ and all $`r_d/(1-q^d)`$ vanish at $`q=\infty`$, so $`v=0`$. Let $`g_d^0`$ be the function with period $`d`$ whose values at $`0,\dots,d-1`$ are the coefficients of $`r_d`$. Then $`s_m=\sum_dg_d^0(m)`$ for $`m\ge0`$, and by periodicity for all $`m`$.

*Step 2: rounding.* Let $`\kappa_d=g_d^0-\varphi_d`$ for $`d\ge5`$ and $`\kappa_3=g_3^0-\varphi_3-c`$. These are real functions with $`\kappa_d`$ of period $`d`$ and $`\sum_d\kappa_d=0`$. For $`e\mid d`$ let $`\kappa_{d,e}`$ be the part of the Fourier expansion of $`\kappa_d`$ that belongs to the roots of unity of exact order $`e`$. It is real and has period $`e`$. The Fourier expansion is unique, so $`\sum_{d\in\Delta,\,e\mid d}\kappa_{d,e}=0`$ for every $`e`$.

For $`d\in\Delta`$ and a divisor $`e\lt d`$ with $`(d,e)\ne(3,1)`$ let $`f_{d,e}=\lfloor\kappa_{d,e}\rfloor`$, an integer function of period $`e`$. Start from the functions $`g_d^0`$. For each such pair subtract $`f_{d,e}`$ from the function with index $`d`$, and add it to the function with index $`e`$, or with index $`3`$ if $`e=1`$. The result is a family of integer functions $`g_d`$ of period $`d`$ with the same sum $`s`$. Write $`\lbrace\kappa\rbrace=\kappa-\lfloor\kappa\rfloor\in[0,1)`$. For $`d\ge5`$ we have $`\kappa_{d,d}=-\sum_{d'\gt d,\,d\mid d'}\kappa_{d',d}`$, and so

```math
g_d-\varphi_d=\kappa_d-\sum_{e\mid d,\,e\lt d}f_{d,e}+\sum_{d'\gt d,\,d\mid d'}f_{d',d}
=\sum_{e\mid d,\,e\lt d}\lbrace\kappa_{d,e}\rbrace-\sum_{d'\gt d,\,d\mid d'}\lbrace\kappa_{d',d}\rbrace .
```

The function $`\kappa_{d,1}`$ is constant. Each of the other $`\tau_d`$ terms has values in $`[0,1)`$ or in $`(-1,0]`$, so its maximum and minimum differ by less than $`1`$. $`\square`$

**Proposition 3.** Suppose that $`y(m)\ge0`$ for $`0\le m\le N`$, and that

```math
y(N-t)\ge2\sum_{d\in\Delta,\,d\ge5}\Phi_d+\tau(a)\qquad(t=0,1,2). \tag{3.1}
```

Then $`P_{a,b}`$ is split for $`a`$.

*Proof.* Take $`g_d`$ from Lemma 2. For $`d\ge5`$ let $`h_d(m)=0`$ for $`m\lt N-2`$ and $`h_d(m)=g_d(m)-\min g_d`$ for $`m\ge N-2`$. Then

```math
\sum_{m\ge0}h_d(m)q^m=\frac{w(q)}{1-q^d},\qquad w(q)=\sum_{m=N-2}^{N+d-3}h_d(m)q^m,
```

and $`w`$ has nonnegative integer coefficients. Let $`r(m)=p_m-\sum_{d\ge5}h_d(m)`$, with $`r(m)=0`$ for $`m\lt0`$. We show that $`r(m)-r(m-3)`$ is nonnegative for all $`m\ge0`$ and zero for $`m\gt2N`$. Then $`\sum r(m)q^m`$ is a polynomial with nonnegative integer coefficients divided by $`1-q^3`$, and the proposition follows.

* If $`m\lt N-2`$, then $`r(m)-r(m-3)=y(m)\ge0`$.
* If $`N-2\le m\le N`$, then $`r(m)-r(m-3)=y(m)-\sum_{d\ge5}(g_d(m)-\min g_d)\ge0`$ by Lemma 2 and (3.1).
* Let $`m\gt N`$. As $`g_3(m)=g_3(m-3)`$, we have $`\sum_{d\ge5}(h_d(m)-h_d(m-3))=s_m-s_{m-3}`$. So $`r(m)-r(m-3)=(p_m-s_m)-(p_{m-3}-s_{m-3})`$. By (1.1) of the first proof, $`s_m-p_m=p_{D-m}`$ for all $`m\ge0`$ if $`p_j=0`$ for $`j\lt0`$. Hence $`r(m)-r(m-3)=p_{D-m+3}-p_{D-m}=y(2N-m)`$. This is nonnegative for $`N\lt m\le2N`$ and zero for $`m\gt2N`$. $`\square`$

The numbers $`\Phi_d`$ are part of $`\Phi=\sum_{d\in\Delta}\Phi_d`$, which the first proof bounds.

## 4. The range $`3\le a\le80`$

By Section 2 the pairs $`a\lt b\lt2a^2-2a-1`$ for $`3\le a\le5`$ and $`a\lt b\lt a^2+3a`$ for $`6\le a\le80`$ remain. Put $`r=\lfloor\sqrt{(a-1)(b-1)(a+b+2)/3}\rfloor`$.

* For $`9\le a\le80`$ the program `steps.cpp` verifies in exact integer arithmetic that $`y(m)\ge0`$ for $`0\le m\le N`$ and $`y(N-t)\gt c/r`$ for $`t=0,1,2`$.
* For $`a\le8`$ the program `tails.py` computes these $`y(m)`$ in integers.
* `tails.py` proves (3.1) with these lower bounds for all remaining pairs except 48. For $`a\le44`$ it bounds each $`\Phi_d`$ from above, and for $`45\le a\le80`$ it uses Lemma 8.1 of the first proof.
* The 48 pairs are $`(3,b)`$ for $`4\le b\le10`$, $`(4,b)`$ for $`5\le b\le20`$ and $`b=22`$, $`(5,b)`$ for $`6\le b\le12`$ and $`b=14,16,17`$, $`(6,b)`$ for $`7\le b\le10`$, $`(7,b)`$ for $`8\le b\le11`$, $`(8,b)`$ for $`9\le b\le11`$, $`(9,10)`$, $`(9,11)`$ and $`(10,11)`$. For them `pairs.json` lists polynomials $`w_1,\dots,w_a`$ with nonnegative integer coefficients, and `tails.py` checks the identity

```math
\prod_{j=1}^{a-1}(1-q^{2b+1+2j})=\sum_{j=1}^aw_j(q)\prod_{i\ne j}(1-q^{2i+1}).
```

This proves Theorem 4 for $`a\le80`$.

## 5. The range $`a\ge81`$

By Section 2 let $`b\le a^2+3a-1`$. Section 8 of the first proof shows that $`y(m)\ge0`$ for $`0\le m\le N`$, and (8.1) there says

```math
y(N-t)\ge\frac{0.65\,c}{(a^2+4a)\sqrt a}\qquad(t=0,1,2).
```

By Lemma 8.1 of the first proof, $`2\Phi\le4\cdot10^{-11}c`$ at $`a=81`$, where the right side above is more than $`10^{-5}c`$, and the bound for $`\Phi/c`$ times $`(a^2+4a)\sqrt a`$ decreases for $`a\ge81`$. In the proof of that lemma, $`c\ge c_0\ge0.7\cdot4^a/(2a+1)^2`$. So $`\tau(a)/c\le a^2(2a+1)^2/(0.7\cdot4^a)`$, which is less than $`10^{-39}`$ at $`a=81`$, and its product with $`(a^2+4a)\sqrt a`$ also decreases. Hence (3.1) holds, and Proposition 3 proves Theorem 4 for $`a\ge81`$. $`\blacksquare`$

## 6. Computations

| File | Statement | Method |
|---|---|---|
| [`steps.cpp`](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bbk-nonnegative-numerators/steps.cpp) | $`y(m)\ge0`$ for $`m\le N`$ and $`y(N-t)\gt c/r`$ for $`9\le a\le80`$, $`a\lt b\lt a^2+3a`$ | for fixed $`a`$, iterates $`Y_{a,b}=Y_{a,b-1}\frac{1-q^{2a+2b-1}}{1-q^{2b+1}}`$ from $`Y_{a,1}=1`$ in integer arithmetic modulo $`2^{64K}`$, where $`Y_{a,b}=(1-q^3)P_{a,b}`$ |
| [`tails.py`](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bbk-nonnegative-numerators/tails.py) | the rest of Section 4 | integers, fractions, and integer tables of logarithms rounded outward (`mpmath.iv`) |
| [`pairs.json`](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bbk-nonnegative-numerators/pairs.json) | the polynomials $`w_j`$ for 48 pairs | found with an integer programming solver, checked by `tails.py` |

*Why arithmetic modulo $`2^{64K}`$ is exact.* Each of the $`2^{a-1}`$ terms of the numerator of $`Y_{a,b}`$ contributes to $`y(m)`$ at most the number of solutions of $`\sum_{j=2}^ax_jn_j=m'`$ for some $`m'\le m`$. The value of $`n_2`$ is determined by the others, so this is at most the number of solutions of $`\sum_{j\ge3}x_jn_j\le m`$, which is at most the volume of a simplex. Hence

```math
|y(m)|\le2^{a-1}\,\frac{(m+a^2+2a-8)^{a-2}}{(a-2)!\,\prod_{j=3}^a(2j+1)},
```

and $`K`$ is chosen such that this bound is below $`2^{64K-1}`$. The bound also holds for the intermediate products with $`b\le a`$.

*The bound for $`\Phi_d`$ in `tails.py`.* It uses the product formula for $`|R_\zeta|/c`$ from the proof of Lemma 8.1. If $`b`$ is replaced by $`b+kd`$, only the product over the $`M_j`$ with $`d\nmid M_j`$ in the denominator changes. Each quotient $`M_j/(M_j+2kd)`$ is at most the quotient for the largest $`M_j`$, which is $`(2a+2b-1)/(2a+2b-1+2kd)`$. So the values for $`a\le b\lt a+d`$ give bounds for all $`b`$.
