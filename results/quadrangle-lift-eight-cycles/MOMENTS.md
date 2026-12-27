# A two-moment lemma over an odd field

This is the scalar polynomial calculation used in [Path moments](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/PATHS.md) and on the [first ternary page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ternary/START.md).

**Lemma.** Let $`F=\mathbb F_q`$ have odd characteristic $`p`$, with $`q>3`$, and let $`a:F\to F`$ have sum zero. Write $`\mathcal H(V)=\sum V_i^2+(\sum V_i)^2`$. Suppose the following two lists have $`\mathcal H=0`$ for every $`M\in F`$ and every nonsquare $`C\in F^\times`$:

```math
\begin{aligned}
E_s&=\frac{-t\,a(M+s)+s\,a(M+t)}{s-t}-a(M),
& s\in F^\times,\quad t=C/s,
\\ J_d&=\frac{a(M+d)-a(M-d)}{2d},
& d\in F^\times .
\end{aligned}
```

Then the reduced polynomial representing $`a`$ has degree at most two.

## 1. The coefficient identities

Write $`L=(q-1)/2`$, and let $`N=\deg a`$. We can assume $`N\ge3`$ and make $`a`$ monic. The sum-zero assumption gives $`N\le q-2`$ by summing powers over $`F`$. Set $`A_r=A_r(M)=[X^r]a(M+X)`$. In $`E_s`$ the coefficients of $`A_0,A_1`$ vanish. For $`r\ge2`$ the coefficient of $`A_r`$ is

```math
E_{s,r}=-\sum_{j=1}^{r-1} s^{r-j}t^j
       =-\sum_{j=1}^{r-1}s^{r-2j}C^j .
```

We sum over $`s\ne0`$, so only multiples of $`2L`$ in the exponent of $`s`$ contribute, with a factor $`-1`$. Thus $`\sum_s E_{s,r}`$ is $`C^{r/2}`$ for even $`r`$, zero for odd $`r`$. If $`r+l=2k\le2L`$, the only surviving exponent in $`\sum_s E_{s,r} E_{s,l}`$ is zero, with $`\min(r,l)-1`$ occurrences. Odd totals never contribute.

Represent functions on the nonsquares by the basis $`C^1,\ldots,C^L`$, using $`C^L=-1`$. These powers are independent since there are $`L`$ nonsquares and multiplication by $`C`$ is invertible there. For $`1\le k\le L`$ the coefficient of $`C^k`$ in $`\mathcal H(E)`$ is

```math
\sum_{\substack{r+l=2k\\r,l\ge1}} h(r,l) A_r A_l
   +\text{a linear combination of }A_r A_l\text{ with }r+l=2k+2L,
\qquad
h(r,l)=1+\mathbf1_{2\mid r}-\min(r,l).
\tag{1}
```

Indeed every nonzero field sum has $`r+l-2(j+j')`$ divisible by $`2L`$, so $`j+j'`$ is congruent to $`(r+l)/2`$ modulo $`L`$. This also explains why no other total contributes. The formula for $`h`$ gives zero if one index is 1 or 2. For the second list we have exactly

```math
\mathcal H(J)=-\sum_{\substack{r+l=q+1\\r,l\ {\rm odd}}} A_r A_l ,
\tag{2}
```

since $`J_d=\sum_{r\ {\rm odd}} A_r d^{r-1}`$ and the constant contribution cancels.

If $`N\le L`$, the extra terms in (1) are absent. Let $`k`$ be the least index at least three with $`A_k`$ nonzero as a polynomial. It is either 3 or a power of $`p`$. Indeed a monomial of degree at least three either has units digit at least three or has a nonzero higher digit, which supplies a nonzero derivative at the corresponding power of $`p`$. More precisely the least subexponent of size at least three obtained by selecting base-$`p`$ digits is 3 in the former case and the least available higher power otherwise. Different monomials cannot cancel in a fixed derivative. Here and below the digit rule for binomial coefficients follows by expanding $`(1+X)^n=\prod_j(1+X^{p^j})^{n_j}`$ for digits $`n_j`$.

In (1) only $`h(k,k)A_k^2`$ can survive. The multiplier is $`-2`$ for $`k=3`$ and $`1`$ in the field for higher powers of $`p`$. The degree in $`M`$ is below $`q`$, giving a contradiction to vanishing. It remains to treat $`L\lt N\le q-2`$.

## 2. A leading coefficient for large degree

Choose $`N-L\le k\le L`$. The degree in $`M`$ in (1) is at most $`2N-2k\le q-1`$, and the extra terms are of strictly smaller degree. Consequently

```math
0=G_k=\sum_{\substack{r+l=2k\\r,l\ge1}} h(r,l)\binom Nr\binom Nl .
```

We use the following expression in the field:

```math
G_k=\frac{(-1)^k}{2}\binom Nk+
(N-k)\binom{N-1}{k-1}\binom Nk-4\binom N{2k}.
\tag{3}
```

To derive it, allow $`r=0`$ or $`l=0`$ and then subtract their contributions $`4\binom N{2k}`$. Write $`h=3/2-k+(-1)^r/2+|r-k|`$. Convolution gives $`\binom{2N}{2k}=0`$ modulo $`p`$, since $`2N-q\lt2k\lt q`$ and $`q\le2N\lt2q`$. The signed convolution is $`(-1)^k\binom Nk`$. The absolute-value convolution over the integers equals $`(N-k)\binom{N-1}{k-1}\binom Nk`$. Indeed, with $`W_r=\binom Nr\binom N{2k-r}`$, sum

```math
2N(r-k)W_r=r(N-2k+r)W_r-(r+1)(N-2k+r+1)W_{r+1}
```

over $`r>k`$ and use symmetry. This calculation takes place before reduction, so it requires no division by $`N`$ in the field.

## 3. Choosing the exponent

Put $`d=(p-1)/2`$, $`b=(q/p-1)/2`$, so $`L=bp+d`$. Write $`N=Ap+t`$, $`0\le t\lt p`$. We first treat $`A\lt2b`$. Split $`A=u+v`$ digit by digit without carries, taking the digits of $`v`$ to be the minimum of the corresponding digit of $`A`$ and $`d`$. Thus $`u\le v\le b`$, $`u\lt b`$.

If $`u\lt v`$, take $`k=vp`$. Then $`N/2\lt k\le L`$, $`N-k=up+t\le L`$ and $`\binom Nk\ne0`$. The middle term of (3) vanishes. If $`t=0`$ its factor $`N-k`$ is zero in the field. Otherwise $`\binom{N-1}{k-1}=0`$ by the units digit. The last term vanishes since $`2k>N`$, a contradiction. This argument uses only a carry-free split with $`u\lt v\le b`$.

If $`u=v`$ and $`t>0`$, take $`k=vp+t`$. Again the first term alone survives, since $`N-k=up`$. When $`u=v`$ and $`t=0`$, all digits of $`N`$ are zero or $`p-1`$. If a zero digit occurs above a nonzero digit, move one unit of the latter digit from $`u`$ to $`v`$. The higher zero keeps $`v\lt b`$, so the unequal split works. Otherwise $`N=q-p^a`$ for some $`1\le a\lt m`$. At $`k=N/2`$ we have $`(-1)^k\binom Nk=1`$ by the digit rule, and (3) gives $`-7/2`$, leaving only $`p=7`$.

It remains to treat $`A=2b`$, so $`N=q-p+t`$. The case $`t=0`$ has the same calculation at $`k=N/2`$, again leaving just $`p=7`$. For $`1\le t\le d`$ use $`k=bp+t`$ as above. For $`d\lt t\le p-2`$, take $`k=bp+j`$ with $`t/2\lt j\le d`$. The last term of (3) vanishes, and after division by $`(-1)^k\binom Nk`$ we obtain

```math
0=\frac12+Q_j,\qquad Q_j=(-1)^j(t-j)\binom{t-1}{j-1}.
```

Two consecutive admissible values cannot both work, since $`Q_{j+1}/Q_j=-(t-j-1)/j`$ cannot equal one. The only possibilities with just one value are $`t=p-3,p-2`$. With $`j=d`$ we obtain $`1/2+Q_j=11/32,5/16`$, respectively, by substituting $`d=-1/2`$ in the field and using the digit rule. For $`p=11,t=8`$, take $`k=bp+4=N/2`$ instead. Formula (3) gives $`2+32-4=30\ne0`$ modulo eleven.

The remaining possibility $`p=5,N=q-2`$ contradicts (2). The coefficient of $`M^{q-5}`$ in the sum there, ignoring the overall minus sign, is

```math
\sum_{\substack{3\le r\le q-2\\ r\ {\rm odd}}}(r+1)(2-r).
```

Here $`\binom{q-2}{r}=(-1)^r(r+1)`$ in the field. The sum has $`(q-3)/2\equiv1`$ terms modulo five. Each full block of five sums to zero, leaving the first term $`-4\ne0`$. The exponent $`q-5`$ is the maximum possible and is below $`q`$, as required.

The only remaining case, $`p=7`$ and $`N=q-7^a`$, is ruled out by [the exceptional-degree calculation](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/SEVEN.md). This completes the proof of the lemma.
