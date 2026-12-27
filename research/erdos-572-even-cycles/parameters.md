# Eight-cycles in every first-coordinate lift over odd fields

Let $`q=p^m`$ be odd with $`m\ge2`$, and let $`g:\mathbb F_q^2\to\mathbb F_q`$ be any function. Join $`(x,u,v,z)`$ and $`(y,s,t,r)`$ in two copies of $`\mathbb F_q^4`$ when

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g(x,y).
```

**Theorem.** This graph contains a simple eight-cycle.

[Theorem 1 of Hughes](https://mathdiscoveries.org/static/papers/generalized-quadrangle-c8-lift/2026-12-13-v8/generalized-quadrangle-c8-lift-2026-12-13-v8-paper.pdf#page=2) is the same statement for prime $`q\ge5`$. The text following it leaves the proper odd prime powers open. The two results together cover every odd $`q\gt3`$.

Characteristic three is the [ternary theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/all-three.md). Characteristics five, seven, eleven and thirteen are the corollary of the [one-position reduction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/overlap.md). That reduction also brings a graph without eight-cycles in characteristic $`p\ge17`$ down to two integers satisfying one congruence. Here we take four more coefficients of the same moment identity and show that no such integers exist. We work in the notation of the reduction, and all field calculations are in $`\mathbb F_p`$.

The theorem concerns a last equation in the first coordinates only. [Problem 11 of Lazebnik and Wang](https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds28/pdf/#page=15), where the last equation may use the other coordinates and the first two may change, stays open, as does [Erdős problem 572](https://www.erdosproblems.com/572).

Let $`p\ge17`$ be prime and $`d=(p-1)/2`$. The remaining parameters are positive integers $`a,b`$ with $`c=a+b\le d`$ and

```math
R(a,b)=\frac{(2c)!a!b!}{(2a)!(2b)!c!}=(-1)^{ds}
\tag{1}
```

where $`s`$ is the length of the common final run. We have $`a,b\ge2`$, since $`R(a,1)=2a+1`$ is neither sign. Put

```math
\lambda=d-\max(a,b),\qquad k=\min(a,b).
```

In particular $`\lambda\ge k\ge2`$.

## 1. Symmetric polynomials for the paired weights

Use an integer $`r\ge0`$ with $`2r\lt\lambda`$. In (3) of the one-position reduction, use the total $`K=q-Q-2rQ`$, decreasing only the exceptional digit. Condition (4) there holds since both $`q-1-N`$ and $`q-1-D`$ are at least $`\lambda Q`$. The right side vanishes since the exceptional point digit $`d+a`$ is less than $`2d-2r`$. No carry can come from the prefix, and none can leave the exceptional position, since $`2(d+a)\lt2d-2r+p`$. At every higher position the sole split is $`d,d`$.

Define $`w=z^{-1}(1-z)^2`$ and the rising factorial $`(x)_i=x(x+1)\cdots(x+i-1)`$, including $`(x)_0=1`$. At the exceptional position the point weights, centered by subtracting $`d-r`$ from the split index, have generating polynomial proportional to

```math
w^a\sum_{i=0}^r \binom ri \frac{(x+r-1/2)_i}{4^i(x)_i}\,w^i ,
\qquad x=a+1 .
\tag{2}
```

The same formula applies to the direction weights with $`b,y=b+1`$. All proportionality factors here are nonzero.

To prove (2), let

```math
S_j^m(z)=\sum_h\binom mh\binom m{j-h}z^h .
```

Complementing both indices, the centered polynomial is $`z^{-a-r} S_{2a+2r}^{d+a}(z)`$. The coefficient of $`(z-1)^i`$ in $`S_j^m`$ is $`\binom mi\binom{2m-i}{j-i}`$ by convolution. In $`S_{2a+2r}^{d+a}`$ this vanishes for $`i\lt2a`$. For $`i=2a+h`$ it is $`(-1)^h\binom{d+a}{2a+h}\binom{2r}h`$. This is a fixed multiple of

```math
(-1)^h\binom{d-a}h\binom{2a+2r}{2r-h},
```

the coefficient of $`(z-1)^h`$ in $`S_{2r}^{d-a}`$. Indeed the multiple is $`\binom{d+a}{2a}/\binom{2a+2r}{2r}`$. Thus it remains to expand $`z^{-r} S_{2r}^m(z)`$ for $`m=d-a`$.

Taking the coefficient of $`T^{2r}`$ in $`(1+(z^{1/2}+z^{-1/2})T+T^2)^m`$ gives $`U(4+w)`$, with

```math
U(v)=\sum_{j=0}^r \binom m{2j}\binom{m-2j}{r-j}v^j.
```

By the ratio of successive coefficients,

```math
(4v-v^2)U''+(2+(m-1)v)U'-r(m-r)U=0 .
```

Consequently the coefficients $`h_i=[w^i]U(4+w)`$ satisfy

```math
2i(2m-2i+1)h_i=(r-i+1)(m-r-i+1)h_{i-1}
\qquad(1\le i\le r).
```

Since $`m=1/2-x`$ in the field and $`h_0=\binom{2m}{2r}\ne0`$, this proves (2).

## 2. Necessary polynomial equations

The ordinary and alternating scalar products of the Laurent coefficients of $`w^a,w^b`$, with signs taken at their centered indices, are respectively

```math
S=(-1)^c\binom{2c}c,\qquad
A=(-1)^c\frac{(2a)!(2b)!}{a!b!c!}
```

by (5) in the one-position reduction. Replacing $`a,b`$ by $`a+i,b+j`$ scales these expressions by

```math
(-4)^{i+j}\frac{(C-1/2)_{i+j}}{(C)_{i+j}},
\qquad
(-4)^{i+j}\frac{(x-1/2)_i(y-1/2)_j}{(C)_{i+j}}
\tag{3}
```

respectively, with $`C=c+1=x+y-1`$. These hold even if the first new product vanishes since $`c+2r\lt p`$.

For the two polynomials (2) denote the corresponding products by $`S_r,A_r`$. In the original indices the alternating sign includes the factor $`(-1)^{ds-r}`$ from the centers of all $`s`$ positions. Thus the odd coincidence identity requires $`S_r=(-1)^{ds-r}A_r`$. At $`r=0`$ this is (1). Hence $`S_r/S=(-1)^r A_r/A`$.

Substitute (2) and (3), then clear the nonzero factors $`(x)_r(y)_r(C)_{2r}`$. This gives $`W_r(x,y)=0`$, where the symmetric polynomial is

```math
\begin{aligned}
W_r(x,y)={}&\sum_{i,j=0}^r (-1)^{i+j}\binom ri\binom rj
(x+r-1/2)_i(y+r-1/2)_j\\
&\quad\cdot (x+i)_{r-i}(y+j)_{r-j}(C+i+j)_{2r-i-j}\\
&\quad\cdot\left((C-1/2)_{i+j}-(-1)^r(x-1/2)_i(y-1/2)_j\right).
\end{aligned}
\tag{4}
```

In particular, writing $`u=xy`$, $`v=x+y`$, the equation $`8W_1=0`$ for $`\lambda\ge3`$ is

```math
8u^2+10u+2-(8u+1)v=0 .
\tag{5}
```

## 3. Near the ends of the range

If $`\lambda=2`$ then $`k=2`$ and $`R(a,b)=8/3`$, impossible since $`p\ge17`$. For $`3\le\lambda\le8`$, substitute $`\{x,y\}=\{1/2-\lambda,k+1\}`$ into (5). Thus $`p`$ divides the integer

```math
B=2(2\lambda-1)(k+1)((4\lambda+2)k-1)+2\lambda+1-2k.
```

On the other hand, by (1),

```math
R(a,b)=(-1)^k\frac{U}{V},\qquad
U=\prod_{i=1}^k2(\lambda-i+1),\qquad
V=\prod_{i=1}^k(2i-1).
```

So $`p`$ must divide $`\gcd(B,U^2-V^2)`$. The following short calculation discards factors less than seventeen.

```python
from math import gcd, prod

for lam in range(3, 9):
    for k in range(2, lam + 1):
        B = 2*(2*lam-1)*(k+1)*((4*lam+2)*k-1) + 2*lam+1-2*k
        U = prod(2*(lam-i+1) for i in range(1, k+1))
        V = prod(2*i-1 for i in range(1, k+1))
        g = gcd(B, U*U-V*V)
        for j in (2, 3, 5, 7, 11, 13):
            while g % j == 0:
                g //= j
        if g > 1:
            print(lam, k, g)
```

The only output is $`(5,5,193)`$. In this case $`d=96`$ is even, while $`R=-256/63=-1`$ modulo 193, contradicting (1).

## 4. Eliminating the two parameters

Now $`\lambda\ge9`$, so $`W_1,W_2,W_3,W_4`$ all vanish at $`x=a+1`$, $`y=b+1`$. As integers

```math
3\le x,y\le d-8 .
\tag{6}
```

Put $`A=8u^2+10u+2`$ and $`B=8u+1`$, so (5) says $`Bv=A`$. If $`B=0`$ then $`u=-1/8`$ and $`A=7/8\ne0`$, a contradiction. Hence $`v=A/B`$.

The polynomial $`W_r`$ has total degree at most $`4r`$ in $`x,y`$. Substituting $`v=A/B`$ in its expression through $`u,v`$ and multiplying by $`(2B)^{4r}`$ gives an integer polynomial in $`u`$ of degree at most $`8r`$. For $`r=2,3,4`$ these are

```math
\begin{aligned}
(2B)^{8}W_2&=-8(8u+1)^5(4u-3)(u+1)\,q_2(u),\\
(2B)^{12}W_3&=-8(8u+1)^7(4u-3)\,q_3(u),\\
(2B)^{16}W_4&=-16(8u+1)^9(4u-3)\,q_4(u),
\end{aligned}
```

where $`q_2=1024u^4+4736u^3-80u^2-312u-27`$, and $`q_3,q_4`$ are integer polynomials of degrees 9 and 13 printed by the [checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/parameters_check.py).

The linear factors cannot vanish. If $`4u=3`$ then $`A=14`$ and $`B=7`$, so $`v=2`$ and $`\{x,y\}=\{1/2,3/2\}`$. These are the residues of $`d+1,d+2`$, outside (6). If $`u=-1`$ then $`A=0`$, so $`v=0`$ and $`\{x,y\}=\{1,-1\}`$, again outside (6).

Hence $`u`$ is a common root of $`q_2,q_3,q_4`$ in $`\mathbb F_p`$. Then $`p`$ divides the Sylvester determinants of both $`(q_2,q_3)`$ and $`(q_2,q_4)`$. These are nonzero integers with

```math
\gcd\big(\operatorname{Res}(q_2,q_3),\operatorname{Res}(q_2,q_4)\big)=2^{91}\,3^{11}\,7^5 .
```

No prime $`p\ge17`$ divides this number. This contradiction proves the theorem.

## 5. Checks

The [checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/parameters_check.py) needs only the Python standard library and takes less than a second. Run `python3 parameters_check.py`. It uses integers throughout. It repeats the table in Section 3, interpolates the cleared polynomials at $`8r+1`$ integers, divides out the linear factors exactly and computes both determinants by fraction-free elimination.

Two further calculations test the argument by other routes and are not used in the proof.

- [Local sums](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/local_check.py) compares $`W_r=0`$ with the original sums of products of four binomial coefficients in 3,191 cases with $`p\lt60`$. It then tests every pair $`a,b`$ for each prime from 5 to 199 directly from those sums. The only pair left is $`\{a,b\}=\{3,2\}`$ at $`p=11`$, which the one-position reduction excludes by another identity.
- [Leading pairs](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/leading_pairs_check.py) uses none of the digit theorems. It takes every pair of leading exponents $`N,D`$ with the top digit of $`N`$ greater than $`d`$ and $`L\lt D\lt q-1`$, and tests the two quadratic moment identities at all admissible totals. No pair passes for $`q=5^2,7^2,11^2,13^2,17^2,19^2,23^2,5^3,7^3`$.
