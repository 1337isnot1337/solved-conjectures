# A fourth-power moment in characteristic five

Over $`F=\mathbb F_q`$, $`q=5^m`$, consider the incidence equations

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g_y(x).
```

As in the [leading digit theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/digits.md), remove powers of $`x`$ with coefficient independent of $`y`$, then select $`N`$ of maximal digit sum, breaking ties by largest ordinary exponent.

**Theorem.** In the absence of a simple eight-cycle, $`N`$ must have at least two base-five digits greater than two.

In particular the graph always contains an eight-cycle if the columns have degree at most five in prime-field coordinates after subtraction of a common function. The coefficient functions in the direction variable are arbitrary. This settles the indicated lift question for $`q=25`$ by the [degree bound for column differences](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/small.md). The unrestricted question for arbitrary proper odd extensions remains open.

## The two leading powers

Suppose the contrary. By the [simultaneous restriction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/leading-pair.md), $`N`$ has one digit four and all other digits at most two. Choose $`A`$ of greatest digit sum in the coefficient of $`x^N`$, breaking ties by ordinary degree. Its digits include a four or at least two threes, and $`A<q-1`$.

Use the first quadratic path moment in that proof. The directions are $`M+Rs,M+Rt`$, where $`s\in F^\times`$, $`t=C/s`$ with $`C`$ nonsquare, and the steps are $`\tau T,(1-\tau)T`$ with $`\tau=-t/(s-t)`$. At first point coordinate $`U`$, subtract the displacement along $`M`$. In the moment take the exponents of $`T,U`$ to be $`4P,2N-4P`$ where $`P`$ is the place value of the four. We will specify the analogous exponents of $`R,M`$ below.

Apply inverse Frobenius on the extracted field identities to move this place to the units position, rotating all digit indices together. We write the rotated digits of $`A`$ as $`a_i`$. Put

```math
Y=\sum_i \max(0,2a_i-4)\,5^i,\qquad h=Y/2,\qquad L=(q-1)/2.
```

In particular $`4\le Y<q-1`$. Use total exponent $`Y`$ for $`R`$, and the complementary digits for $`M`$ in the two copies of $`A`$. These specifications refer to rotated indices, so the coefficient before applying Frobenius uses the same digits in the original positions. Neither the split in $`U,T`$ nor the split in $`M,R`$ loses digit sum. Thus only two copies of the leading pair enter, by the weight and tie argument in the simultaneous restriction.

Write $`b_r=(-1)^r\binom Yr`$. The paired binomial multipliers for $`R`$ exponents $`r,Y-r`$ are $`b_r`$ up to one common nonzero factor. This is the smallest split identity in the [direction argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/dual.md). The multipliers for $`T`$ exponents $`j,4-j`$ are all one, since $`\binom4j=(-1)^j`$ in the field. Each factor has positive exponents in both $`T,R`$. Omitting common nonzero factors, the selected identity is therefore

```math
0=\sum_{r=1}^{Y-1} b_r\sum_{j=1}^3
\mathcal B(E_{j,r},E_{4-j,Y-r}),\qquad
E_{j,r}(s)=t^r+\tau^j(s^r-t^r)
\tag{1}
```

where $`\mathcal B(V,W)=\sum_s V_s W_s+(\sum_s V_s)(\sum_s W_s)`$. All computations of the right hand side below are divided by $`C^h`$.

## Single sums

Write $`u=s^2/C=s/t`$, so $`\tau=1/(1-u)`$. Put $`I(j,e)=\sum_s\tau^j u^e`$. For $`0\le e<L`$ and $`0\le j\le q-1`$,

```math
I(j,e)=(-1)^j\left(\binom{e+L}j-\binom ej\right)-\mathbf1_{e=0},
\qquad I(j,e+L)=-I(j,e).
\tag{2}
```

Indeed $`u`$ ranges twice over the nonsquares. For $`v=\tau\ne0,1`$ the multiplicity is $`1-((v-1)/v)^L`$. Expand $`v^j(1-1/v)^e`$ and subtract the analogous expansion with $`e+L`$ in place of $`e`$. Summing over $`v\ne0`$ selects the exponent zero with multiplier $`-1`$. At $`j=q-1`$ the additional constant-index terms cancel. Removing $`v=1`$ accounts for the last term in (2).

Odd $`r`$ give zero single sums by negation. For even $`0<r<q-1`$ put $`Z_{j,r}=C^{-r/2}\sum_s E_{j,r}(s)`$. By (2),

```math
Z_{j,r}=I(j,r/2)-I(j,-r/2),\qquad
(Z_{1,r},Z_{2,r},Z_{3,r},Z_{4,r})=
\left(1,1,1+\frac{r(r+1)}8,1+\frac{r(r+1)}4\right).
\tag{3}
```

For example the four entries result by expanding $`(-1)^j`$ times

```math
\binom{L+r/2}j-\binom{r/2}j-\binom{L-r/2}j+\binom{2L-r/2}j
```

using $`L=-1/2`$ in the field. Only factorials up to four occur.

## Sums of products

For $`r+l=Y`$, expand the product of $`E_{j,r},E_{4-j,l}`$ first with $`j=0,1,2,3,4`$ and then subtract the endpoint terms. Since $`\sum_{j=0}^4\tau^j=(1-\tau)^4`$ and $`5=0`$, the sum over the three interior indices is

```math
((1-\tau)^4+\tau^4-1)(s^rt^l+s^lt^r)
  -2((1-\tau)^4t^Y+\tau^4s^Y).
```

Under $`s\leftrightarrow t`$ we have $`u\leftrightarrow1/u`$ and $`\tau\leftrightarrow1-\tau`$. Thus the normalized sum over $`s`$ is

```math
2\left(I(4,r-h)+I(4,h-r)-I(0,r-h)-2I(4,h)\right).
\tag{4}
```

Now $`I(0,r-h)=-\mathbf1_{r=h}`$ for $`0\le r\le Y`$. The full binomial sum satisfies

```math
\sum_{r=0}^{Y} b_r I(4,r-h)
=\sum_s u^{-h}(1-u)^{Y-4}
=-(-1)^h\binom{Y-4}h .
```

Only the exponent zero can occur as a multiple of $`L`$, because $`h<L`$. Set $`B=b_h`$ and $`D=(-1)^h\binom{Y-4}h`$. Summing (4) with $`b_r`$ for $`1\le r\le Y-1`$, removing the endpoints from the full sum and using $`\sum_{r=1}^{Y-1} b_r=-2`$, gives

```math
4Z_{4,Y}+2B-4D .
\tag{5}
```

## Products of sums

By (3) their contribution to (1), after normalization, is

```math
\begin{aligned}
&\sum_{\substack{0<r<Y\\r\text{ even}}}\binom Yr
\left(3+\frac{r(r+1)+(Y-r)(Y-r+1)}8\right)\\
&\qquad=3(2^{Y-1}-2)+Y(Y+3)2^{Y-5}-\frac{Y(Y+1)}4.
\end{aligned}
```

This follows by the even binomial sums of $`1,r,r(r-1)`$, which including endpoints are $`2^{Y-1},Y2^{Y-2},Y(Y-1)2^{Y-3}`$ since $`Y\ge4`$. Combining with (5) gives

```math
0=-2+\frac34Y(Y+1)+3\cdot2^{Y-1}+Y(Y+3)2^{Y-5}+2B-4D.
\tag{6}
```

Let $`v`$ count the digits of $`Y`$ equal to two, and let $`e`$ be its units digit. Then $`2^Y=(-1)^v`$ and $`B=3^v`$ by the digit rule. Also

```math
D/B=
\begin{cases}
1/2&e=0,\\
3/4&e=2,\\
0&e=4.
\end{cases}
```

Indeed in subtracting four, any borrow decreases a positive even digit $`2a`$ by one, giving the ratio $`\binom{2a-1}a/\binom{2a}a=1/2`$. The intervening digits of $`h`$ are zero. In the units position $`e=2`$ gives the additional ratio $`3/2`$, and $`e=4`$ leaves too small a digit.

For $`e=0`$ the right side of (6) is $`-2+4(-1)^v`$, never zero. For $`e=4`$ it is $`-2+3(-1)^v+2\cdot3^v`$, giving $`3,1,4,4`$ at $`v=0,1,2,3`$ modulo four. For $`e=2`$ it is $`4(-1)^v-3^v`$, vanishing only at $`v\equiv2\pmod4`$.

## The second split

In this last case $`a_0=3`$. Increase the units digit of the $`R`$ exponent from two to four, decreasing that of the $`M`$ exponent accordingly. Both splits are admissible. The units factor now has polynomial

```math
\sum_j\binom3j\binom3{4-j}X^j=3X(1-X)^2 .
```

After removing a nonzero common multiplier, the identity uses $`b_r`$ for $`0\le r\le Y`$ and indices $`r+1,Y-r+1`$ in the two lists. The new normalization is by $`C^{h+1}`$. In (4) the difference $`r-h`$ stays unchanged. The final term there now cancels since all $`b_r`$ sum to zero. The sum of products consequently becomes $`2B-4D=-B`$.

The products of sums now use odd $`r`$, with $`b_r=-\binom Yr`$. By (3) their normalized sum is

```math
-\sum_{r\text{ odd}}\binom Yr
 \left(3+\frac{(r+1)(r+2)+(Y-r+1)(Y-r+2)}8\right)
=-3\cdot2^{Y-1}-(Y^2+7Y+8)2^{Y-5}.
```

Here $`Y=2`$ in the field, $`2^Y=1`$ and $`B=4`$. The last expression is $`3`$ in the field. Adding $`-B`$ gives $`4\ne0`$, the required contradiction.
