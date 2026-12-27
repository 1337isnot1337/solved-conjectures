# Progression runs in the attainable sums

OpenAI Codex and Cinna Davis, 27 December 2026.

A proposed partial result for [Letac’s dice question](https://github.com/1337isnot1337/solved-conjectures/issues/1491). Suppose the sum of two independent finite integer dice is uniform on its support and one die has just one label of probability below the maximum. Use [the structure of the most likely labels](https://github.com/1337isnot1337/solved-conjectures/blob/befbb14afb12366f8b10ffe00763c4d94ca1023d/results/letac-unfair-dice/translated-supports.md) and [twinheterodox, version 1](https://hexagonmath.org/pdf/2612.03716v1) (OL). The full problem remains open here.

Translate both minima to zero, divide each die’s probabilities by its maximum and orient both dice so the first has its lighter label at $`t`$, with $`0\lt t\lt s=m-t`$ and $`m`$ its span. Its normalized polynomial is $`U+a x^t`$ where $`0\lt a<1`$ has degree $`d\ge5`$ and the most likely labels are the exponents of

```math
 U=\prod_{i=1}^h R_i,\qquad
 R_i=1+x^{D_i}+\cdots+x^{(q_i-1)D_i},\qquad D_{i+1}\gt Q_i=q_iD_i.
```

Here $`h\ge2`$, the $`q_i`$ are at least two and the digits are unique. The inequality holds for $`1\le i\lt h`$, and $`Q_h=q_hD_h`$ as well. Use $`B`$ for the other die and $`C=(U+a x^t)B`$ for the binary product, with subscripts or lower case letters denoting coefficients and zero at negative indices. By OL the monic product $`N`$ of all conjugate factors of $`U+a x^t`$ divides $`C`$ in the integers. Write $`C=NH`$. In particular $`\deg C=dm+\deg H`$. Put $`T=C/U`$ as a formal series. No nonzero $`T_j`$ for $`j\lt dt`$ can correspond to $`b_j=0`$, by expanding $`B=T/(1+a x^t/U)`$ as a polynomial in $`a`$ up to that index. The same expansion gives $`T_j=1`$ when $`b_j=1`$ for $`j\lt dt`$.

## A single progression

Fix a digit $`i`$ and abbreviate $`R=R_i`$, $`D=D_i`$, $`q=q_i`$ and $`Q=qD`$. In the attainable totals consider a maximal progression $`J`$ of step $`D`$, listing its terms from zero in progression order. Write $`J_r`$ for the terms with ordinals congruent to $`r`$ modulo $`q`$. Put $`W=(U/R)B`$. Each positive coefficient of $`W`$ starts a full string of $`q`$ attainable totals at step $`D`$. If one of these totals belongs to $`J`$ then the entire string belongs to $`J`$. Consequently

```math
 |J_r|-a\sum_{v\in J_r} b_{v-t}=\sum_{v\in J}W_v
```

for every $`r`$. If $`|J|`$ is not divisible by $`q`$ then $`1/a`$ is an algebraic integer, by subtracting two of these equations. In fact $`J`$ must meet the middle part of the product on at least $`\min(p,q-p)`$ terms, where $`p`$ is the remainder of $`|J|`$ on division by $`q`$. The middle part means the integer interval from $`dt`$ to $`dt+\deg H`$.

To see this use the integral basis of the order $`\mathbb Z[a]`$ in OL (3), with basis elements $`v_0,\ldots,v_{d-1}`$ denoted by $`q_j`$ there. Its last element satisfies $`a v_{d-1}=e_d`$, the nonzero norm of $`a`$, and the last coordinate of $`b_j`$ is $`H_{j-(d-1)t}`$. Hence two distinct residue class sizes have different sums of $`H_{v-dt}`$. These sums are constant among classes of each size, so at least the smaller number of classes has nonzero sum. This proves the assertion.

In particular $`S=C/R`$ is binary through all indices strictly below $`dt`$, and throughout if $`a`$ is not an algebraic unit. In a fixed residue class modulo $`D`$, every completed run wholly below $`dt`$ has length divisible by $`q`$, so divide it into strings of $`q`$ consecutive terms in that class. If a run straddles $`dt`$, use the same division from its first term until the threshold. The starting positions of the strings give exactly the quotient in this range, by uniqueness of formal division. The reflected argument applies at the other end with $`ds`$ in place of $`dt`$.

## A first failure of simultaneous division

Suppose $`w\le 2t`$ is the first negative coefficient of $`T`$. As $`UT=C`$, the earlier coefficients are all binary. We have $`b_w>0`$ and hence $`C_w=1`$. Thus there are at least two distinct positive unit exponents $`u`$ with $`T_{w-u}=1`$. Call these the incoming exponents. Each $`b_{w-u}>0`$, and each is less than one since $`b_w`$ also contributes at $`w`$. Below $`t`$ the partner is binary. Thus $`0\lt u\le w-t`$. The incoming exponents have pairwise disjoint digit supports, since otherwise decreasing one common positive digit in both exponents gives two earlier contributions to a coefficient below $`w`$.

Write $`X=w-t`$ and choose the largest digit $`i`$ used anywhere in the incoming exponents. Let $`u`$ be the unique one using it, and write $`u=jD+p`$ with $`1\le j\lt q`$. Consider all offsets $`v`$ using only digits below $`i`$ and such that adding $`v`$ to $`p`$ works digit by digit without overflow. This set $`L`$ contains zero and another incoming exponent. Each $`v\in L`$ satisfies $`0\le v\lt D\le t`$, since the span of the smaller digits is strictly below $`D`$.

At $`w+v-jD\lt w`$ the coefficient of $`S=(U/R)T`$ is at least one via $`T_{w-u}`$ and the exponent $`p+v`$. It equals one by the preceding section. At $`w+v<3t`$ the coefficient of $`S`$ must therefore be zero, since $`C=RS`$ is binary there. But $`W_{w+v}\ge b_w>0`$, by the exponent $`v`$ in $`U/R`$. Thus $`S=W+a x^t B/R`$ implies a strictly negative coefficient of $`B/R`$ at $`X+v`$. The expansion

```math
 [z^n] B(z)/R(z)=\sum_{k\ge0}(b_{n-kQ}-b_{n-D-kQ})
```

gives an integer $`k_v\ge0`$ with $`b_{X+v-D-k_v Q}>0`$. This weight is one since its index is below $`t`$. Two offsets cannot use the same $`k_v`$, as their difference is a nonzero unit difference. Two partner units at that difference would overfill a total. We conclude

```math
 w-t\ge D+(|L|-1)Q-\max L\gt (|L|-1)Q .
```

In particular digit $`i`$ cannot be the largest one occurring among the incoming exponents if $`Q_i\ge t`$. If $`h=2`$ this excludes any first negative coefficient through $`2t`$ since both digits must be used and $`Q_h>m`$. The argument extends to all $`h`$ with $`Q_2\ge t`$.

## The full quotient cannot be binary

Suppose $`T`$ is everywhere nonnegative. Since $`C=UT`$, this would make $`T`$ a binary polynomial. The conjugate product $`N`$ is coprime to $`U`$ since none of its factors vanish at a zero of $`U`$. Thus $`U`$ divides $`H`$. For $`J=N^* H`$ from OL (no longer the earlier run), $`J/U=N^*(H/U)`$ is a binary polynomial too. Indeed the latter integer polynomial has the same coefficient sum and sum of squares as $`T=N(H/U)`$ by reversal of $`N`$.

Use $`r=D_1`$, $`\delta=s-t`$ and the first departure $`4\le k\lt d`$ from OL (19), so $`F(y)=1-y+f_k y^k+\cdots`$ with $`f_k`$ a nonzero integer. Equation (20) there, divided by $`U`$ and read at $`kt+r`$, gives

```math
 J_{kt+r}-C_{kt+r}+T_{(k-1)t+r}-(J/U)_{kt+r-s}
   =(1-k-J_{r-k\delta})f_k .
```

Here $`C_r=1`$, $`r\lt t`$, and $`U`$ first differs from one at $`r`$. The left has magnitude at most two while the right has magnitude at least three. This contradiction proves that $`T`$ has a negative coefficient somewhere. The missing step is to rule out a later failure of simultaneous division.
