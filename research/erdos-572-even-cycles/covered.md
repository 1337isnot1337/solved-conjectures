# A final direction run covered by maximal point digits

In the [first-coordinate lift question](https://doi.org/10.5281/zenodo.25618738), write $`q=p^m`$, $`p\ge5`$ prime, $`m\ge2`$, $`d=(p-1)/2`$ and $`L=(q-1)/2`$. The graph on two copies of $`\mathbb F_q^4`$ has equations

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g(x,y).
```

Subtract a reference column $`g(x,y_0)`$ by changing the last point coordinate and use reduced field polynomials. Assume there is no simple eight-cycle. Use a common output Frobenius rotation in which the largest ordinary point power $`N`$ has top digit greater than $`d`$. Such a rotation exists by the [leading digit theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/digits.md). Let $`D`$ be the largest ordinary exponent of the coefficient of $`x^N`$ as a polynomial in $`y`$. We have $`L\lt D\lt q-1`$ as in the [final run proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/maximal.md).

**Theorem.** On the final run of digits of $`D`$ at least $`d`$, through the most significant digit, there is a position at which $`N`$ has digit less than $`p-1`$.

The theorem restricts the two leading powers simultaneously. It leaves the general higher-characteristic lift question and [Erdős problem 572](https://www.erdosproblems.com/572) open.

## 1. Separating two groups of digits

Suppose to the contrary that the final run of $`D`$ has length $`s`$ and that $`N`$ is maximal at all $`s`$ positions. Put

```math
P=p^s,\quad Q=q/P,\quad f=(P-1)/2,\quad e=(Q-1)/2,\quad L=eP+f .
```

The final run of $`N`$ of digits at least $`d`$ must extend farther, by the final run theorem. In its additional positions some digit is strictly between $`d`$ and $`2d`$. In particular $`Q\ge p`$. Write $`n_i=d+a_i`$ for the point digits in these additional positions, indexed by $`0\le i\lt m-s`$ in the original order. In all positions below the final run of $`N`$ set $`n_i=0`$ for the calculation. Let $`B`$ be the integer given by the $`s`$ digits of the final run of $`D`$, in their original relative order. We have $`B\gt f`$ since $`D\gt L`$.

Use the first path family of [the two-power argument, Section 2](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/medium.md). In each exponent erase the prefix through its last digit below $`d`$ by giving that block total zero. The doubled value of each such prefix is below its block radix. In the $`s`$ common positions take point totals $`p-1`$, and in the additional positions take point totals

```math
2a_i\le K_i\le 2d,\qquad K=\sum_i K_i p^i
```

with zero at all erased positions. Here $`K\gt0`$ because of the intermediate digit. For the direction variable take the least total in every remaining position, so the block total is $`H=2B-(P-1)=2h`$, with $`1\le h\le f`$.

These choices isolate two copies of $`N`$, then two copies of $`D`$, by ordinary total degree. In each block of radix $`b`$, the local power $`n`$ and total $`k`$ satisfy $`0\le 2n-k\lt b`$. Thus no carry can leave a block if none entered, since $`k+b\gt2n`$. This also proves that both requested exponents in each pair are at most $`q-1`$. We may now apply Frobenius to the extracted identity, moving the common positions to the **low** block. The binomial multipliers are unchanged by the digit rule. There is no requirement of maximality in the new order.

The point indices are now

```math
j=iP+v,\quad k=(K-i)P+P-1-v,\qquad 0\le v\lt P,\quad 0\le i\le K ,
```

with $`j,k\gt0`$. Let $`n=\sum_i n_i p^i`$. The point weight is $`w_i=\binom ni\binom n{K-i}`$, independent of $`v`$, since the low block contributes one. Take direction indices $`r,l=H-r`$, both positive, with $`b_r=\binom Br\binom B{H-r}`$. In particular $`\beta=b_h\ne0`$ by the digit rule.

## 2. The moment after the separation

Define

```math
V=\sum_{i=0}^K w_i(-1)^i\binom ei,\qquad
G=(-1)^K\sum_{i=0}^K w_i\binom ei\binom e{K-i}.
```

We will obtain the identity

```math
0=-2\beta\left(w_0+[h\ \mathrm{even}](G+w_0)\right)
+7[h=f]\left(V+(-1)^K w_0\binom eK\right).
\tag{1}
```

Here brackets denote indicators. The second summand can occur only for $`B=P-1`$, when every $`b_r=1`$.

For the calculation take $`C`$ nonsquare, $`z\ne0`$, $`t=C/z`$, $`\tau=1/(1-z^2/C)`$, $`u=z^2/C`$. The lists are $`E_{j,r}=t^r+\tau^j(z^r-t^r)`$. Sum their products and add the products of their sums, weighted by $`w_i b_r`$ and divided by $`C^h`$. The result is zero by the extracted identity. Write

```math
I(a,b)=\sum_{z\ne0}\tau^a u^b .
```

For $`0\lt a\le q-1`$, $`-L\lt b\lt L`$, the [field sum formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/four.md) gives

```math
I(a,b)=(-1)^a\left(\binom{L+b}a-\binom{b^\sharp}a\right),
\qquad b^\sharp=\begin{cases}b&b\gt0,\\ q-1+b&b\le0.\end{cases}
```

Also $`I(0,b)=-[b=0]`$ in this range.

### Sums of products

First allow $`j=0`$ or $`k=0`$ in the formula for $`E`$. On summing over $`v`$ the terms independent of $`v`$ disappear because $`P=0`$ in the field. This includes the term with $`\tau^{j+k}`$. Since

```math
\sum_{v=0}^{P-1}\tau^v=(1-\tau)^{P-1}=\tau^{P-1}u^{P-1},
```

the two remaining terms contribute equally by symmetry of the weights. Their combined sum is

```math
2\sum_{i=0}^K w_i\sum_{r=1}^{H-1}b_r
  \big(I((i+1)P-1,P-1+r-h)-I((i+1)P-1,P-1-h)\big).
```

All second arguments are positive and below $`L`$ since $`Q\ge5`$. In the first $`I`$, the top $`L+P-1+r-h`$ does not end in the block $`P-1`$, since $`0\lt f+r-h\lt P`$. The other top has that ending just for $`r=h`$, when only $`i=0`$ contributes. The second $`I`$ is $`[h=f](-1)^i\binom ei`$. If $`h=f`$ the interior weights sum to $`P-2=-2`$. The result is therefore

```math
-2\beta w_0+4[h=f]V .
```

At $`j=0`$, $`E_{0,r}=z^r`$, and the paired index is $`T=KP+P-1`$. The normalized product sum is

```math
I(0,r-h)+I(T,h)-I(T,r-h)
= [h=f](-1)^K\binom eK .
```

Indeed $`L+r-h`$ does not end in $`P-1`$ in the interior, and $`(r-h)^\sharp`$ has this ending just at the center. There $`I(T,0)=-1=I(0,0)`$ since $`\binom{q-1}T=(-1)^T`$. Subtracting both endpoint sums gives

```math
-2\beta w_0+4[h=f]\left(V+(-1)^K w_0\binom eK\right).
\tag{2}
```

### Products of sums

Only even $`r`$ contribute by negation. For them the individual sum divided by $`C^{r/2}`$ is $`(-1)^j`$ times a signed sum of binomials with bottom $`j`$. The four tops, signs and their high and low blocks are

| Label | Sign | Top | High | Low |
| --- | --- | --- | --- | --- |
| A | + | $`L+r/2`$ | $`e`$ | $`f+r/2`$ |
| B | − | $`r/2`$ | $`0`$ | $`r/2`$ |
| C | − | $`L-r/2`$ | $`e`$ | $`f-r/2`$ |
| D | + | $`q-1-r/2`$ | $`Q-1`$ | $`P-1-r/2`$ |

This follows from $`I(j,r/2)-I(j,-r/2)`$. At $`j=0`$ the signed sum is zero, as is the sum of $`z^r`$, so the endpoints can be included. Convolution in $`v`$ of two low binomials with tops $`a,b`$ gives $`\binom{a+b}{P-1}=[a+b=P-1]`$ by the digit rule. Using $`l=2h-r`$ for the second top, the only possibilities in the interior are as follows, including reversals.

- AC and BD require $`r=h`$. They contribute $`-2[h\ \mathrm{even}]\beta(G+w_0)`$, using $`\binom{Q-1}K=(-1)^K`$.
- AB and CD require $`h=f`$. They give $`-2((-1)^K w_0\binom eK+V)`$ per even $`r`$, since $`(-1)^K\binom{Q-1}{K-i}=(-1)^i`$. There are $`(P-3)/2=-3/2`$ such indices in the field count. Every weight is one in this case.

Together with (2) this proves (1).

## 3. Excluding all choices

First take every additional digit at its greatest total $`2d`$. Then $`w_0=0`$ by the intermediate point digit. Also $`G\ne0`$, since in each additional position the two indices must both equal $`d`$ for the two binomials from $`e`$ to be nonzero. In contrast, taking all the least totals $`2a_i`$ gives $`w_0\ne0`$. Thus if $`h\lt f`$, use the greatest totals for even $`h`$ and the least for odd $`h`$ to contradict (1).

Suppose $`h=f`$. If $`h`$ is odd, the least totals yield

```math
7\binom eK=1 .
```

Indeed $`K`$ is even and $`V=w_0\binom eK`$, since at each digit the weights are $`\binom{n_i}{2a_i}(-1)^j\binom{2a_i}j`$ and the resulting sum is $`\binom{d+2a_i}{2a_i}=\binom d{2a_i}`$ in the field. Here we use $`\binom{d+t}t=(-1)^t\binom dt`$ for $`0\le t\lt p`$. In particular $`p\ne7`$ and $`2a_i\le d`$ throughout.

At a single position with digit $`n=d+a`$, define

```math
F(t)=\sum_j(-1)^j\binom nj\binom dj t^j .
```

The local factors of $`V,G`$ at total $`k`$ are the coefficients of $`t^k`$ in $`(1+t)^n F(t)`$ and $`F(t)^2`$, respectively. This follows from the digit rule and the absence of carries. For the first polynomial at $`k=2d`$ the coefficient is

```math
(-1)^{d-a}\binom n{2a}\binom{d+2a}{d+a}.
\tag{3}
```

In fact the paired weight at $`j=d-a+u`$ is $`\binom n{2a}(-1)^u\binom{2a}u`$ by consecutive ratios, so (3) follows by convolution. It is nonzero exactly for $`2a\le d`$. Consequently the greatest totals give $`7V\ne0`$ when $`h`$ is odd, contradicting (1).

It remains that $`h=f`$ is even. With all greatest totals (1) implies $`7V=2G\ne0`$. Thus $`2a_i\le d`$ throughout by (3). Choose a digit with $`a\gt0`$ and keep the other totals greatest. For every $`n\lt k\le 2d`$ we still have $`w_0=0`$. Accordingly there is a single nonzero scalar $`c`$ such that

```math
(1+t)^n F(t)-cF(t)^2
```

has zero coefficients in degrees $`n+1,\ldots,2d`$. The same holds after putting $`t=z-1`$. Indeed the polynomial has the form $`U(t)+t^pW(t)`$, with both degrees at most $`n`$, and $`(z-1)^p=z^p-1`$.

Write $`F(z-1)=\sum c_j z^j`$. Convolution gives

```math
c_j=(-1)^j\binom nj\binom{n+d-j}{d-j}
=\begin{cases}
0&j\lt a,\\
(-1)^d\binom nj\binom{d-a}{j-a}&a\le j\le d .
\end{cases}
```

For $`p\ge7`$ we have $`d-a\ge2`$. The coefficients at degrees $`2d-1,2d`$ require

```math
\frac{(d-a)(d-2a)}{(2a+1)(a+1)}
=\frac{c_{d-a-1}}{c_{d-a}}
=\frac{2c_{d-1}}{c_d}
=\frac{2d(d-a)}{a+1}.
```

The equality would give $`d-2a=2d(2a+1)=-2a-1`$, impossible.

For $`p=5`$ every additional digit is two or three, with at least one three. Take the greatest total at just one three and the least elsewhere. Then $`w_0=0`$. The local pairs of values $`(V,G)`$ are $`(3,4)`$ at the chosen three, $`(3,2)`$ at every other three, and $`(1,1)`$ at two, by the two coefficient formulas. Thus $`V/G=\pm2`$, contradicting $`7V=2G`$ in characteristic five. This proves the theorem.
