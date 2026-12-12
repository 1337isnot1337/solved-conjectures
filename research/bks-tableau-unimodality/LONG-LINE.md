# All coefficients when a line contains four fifths of the cells

**Proposed theorem towards [Billey–Konvalinka–Swanson 8.1](https://arxiv.org/pdf/1905.00975#page=24).** Write $`L`$ for the longer of the first row and first column and put $`m=n-L`$. For every straight shape with

```math
 m\ge27,\qquad L\ge4m,
```

the shifted major-index coefficients satisfy $`f_{k-1}\le f_k`$ for **every** $`1\le k\le\lfloor D/2\rfloor`$. Thus the original coefficient sequence is unimodal by symmetry. The theorem allows $`m`$ to tend to infinity. It does not require a numerical test on the individual diagrams.

After transposition write $`\lambda=(L,\nu)`$. Use [first-row cancellation](PROOF.md) with zero padding,

```math
 F(q)=\sum_{k=0}^D f_k q^k=
 \frac{\prod_{i=1}^m(1-q^{a_i})}{\prod_{h\in\nu}(1-q^h)},
 \qquad a_i=L+i-\nu_i.
 \tag{L1}
```

Each cell in $`\nu`$ contributes its hook with multiplicity. The sorted hooks are termwise at most $`1,\ldots,m`$, by pairing each hook in row order with the number of cells still to be processed.

Use the unique tilt $`t\gt0`$ with mean $`k-1/2`$ for the probabilities proportional to $`f_j e^{-jt}`$. As [before](MIDDLE.md), existence and uniqueness follow from symmetry, positive variance and the constant term one. Set

```math
 s=nt,\quad y=mt,\quad y_0=\max(2,(\log m)/2).
```

Here is the division of the proof.

* For $`s\le5`$ use [the wider interval theorem (B5)](BAND.md), including its interval checks. We have $`n\ge135`$.
* For $`s\ge5`$ and $`y\le y_0`$ use [the integral estimate](LONG-LINE-ARCS.md) below. It gives strict increase.
* For $`y\ge y_0`$ we use a recurrence for restricted partitions. It gives a uniform bound on all the subtractions in the coefficient formula, including near the very beginning of the sequence. We give that argument here.

## Growth of restricted partitions

Let $`H`$ be a multiset of $`d\gt0`$ positive integers that generates every integer at least two by addition. Define

```math
 P_j=[q^j]\prod_{h\in H}(1-q^h)^{-1},\qquad
 D_H(v)=\sum_{h\in H}\frac{h}{e^{vh}-1},\qquad
 R=2+\frac{\sum_{h\in H} h+D_H(v)}d
```

for $`v\gt0`$, with $`P_j=0`$ for $`j\lt0`$. We claim

```math
 P_{j-b}\le e^{-v(b-R)}P_j
 \quad\text{for integers}\quad 0\le j\le D_H(v),\quad b\ge2 .
 \tag{L2}
```

The estimate approximates exponential growth over a long interval and allows flat behavior over a short initial length $`R`$.

Adding a fixed representation of $`b`$ gives $`P_{j-b}\le P_j`$. This proves (L2) for $`b\le R`$. The claim is automatic for $`b\gt j`$. Fix the starting index $`i=j-b\ge0`$ and proceed by induction on the offset $`b`$, assuming $`b\gt R`$. Logarithmic differentiation gives

```math
 jP_j=\sum_{h\in H}\sum_{\ell\ge1} hP_{j-\ell h}.
```

For the terms with $`\ell h\lt b-R`$ use the induction hypothesis in the form $`P_{i+b-\ell h}\ge P_i e^{v(b-\ell h-R)}`$. For $`b-R\le\ell h\le b-2`$ use $`P_{i+b-\ell h}\ge P_i`$. Discard all other terms.

We show the second range pays for the entire missing part of the exponential sum, including indices beyond $`j`$. For each $`h`$ let $`u_h\in[0,h)`$ be the excess of the first multiple at least $`b-R`$ over $`b-R`$. The multiple is positive since $`b\gt R`$. The weight of the second range for this $`h`$ is at least $`R-2-u_h`$ by counting multiples. The missing exponential sum for this $`h`$ is

```math
 \sum_{\ell h\ge b-R} h e^{v(b-R-\ell h)}
 =\frac{h e^{-vu_h}}{1-e^{-vh}}.
```

By convexity the function $`u+h e^{-vu}/(1-e^{-vh})`$ on $`[0,h]`$ is bounded above by its common endpoint value $`h+h/(e^{vh}-1)`$. Summing over $`H`$ and using the definition of $`R`$ proves the comparison. Consequently

```math
 jP_j\ge P_i e^{v(b-R)}D_H(v)\ge jP_i e^{v(b-R)},
```

as required. This proof uses no division by a potentially zero coefficient.

## Application at large tilt

Take $`H`$ to be the hooks of $`\nu`$ with one copy of one removed. Here $`d=m-1`$. If $`\nu`$ has two or more corners, at least one weight one remains. If it is a rectangle, its hooks include both two and three, since $`m\ge27`$. Thus the generating hypothesis of (L2) holds in every case.

Set $`U=m/y_0`$, $`v=0.9/U`$. We have $`U\ge13.5`$. For $`y_0=2`$ this follows from $`m\ge27`$, and otherwise use the increase of $`2m/\log m`$ from $`e^4`$ on. We need $`k\le D_H(v)`$. By the tilted mean identity from (L1),

```math
 k\le D_H(1/U)+U+1/2
```

since $`t\ge1/U`$ and the numerator factors only lower the mean. Write

```math
 g(u)=\left(\frac{u/2}{\sinh(u/2)}\right)^2.
```

This function decreases on the positive axis and $`g(1)\gt0.9`$. There are at least $`\lfloor U\rfloor-1\ge U-2`$ weights of $`H`$ at most $`U`$ by the sorted hook bound. For each such weight

```math
 \frac{h}{e^{vh}-1}-\frac{h}{e^{h/U}-1}
 =\int_v^{1/U}\frac{g(wh)}{w^2}\,dw
 \ge 0.9(1/v-U)=U/10.
```

Thus the total gain is at least $`U(U-2)/10\gt U+1/2`$ even at $`U=13.5`$. This proves the required condition.

The sorted bound also gives $`\sum_{h\in H}h\le(m-1)(m+2)/2`$. Since $`D_H(v)\le d/v`$ and $`v\ge1.8/m`$,

```math
 R\le 2+(m+2)/2+m/1.8\lt1.17m .
```

Put $`c=vm=0.9y_0`$. As $`L\ge4m`$, (L2) applies to shifts $`a_i\ge3m+1`$ with total factor

```math
 \begin{aligned}
 \sum_i e^{-v(a_i-R)}
 &\le e^{-2.83c}\sum_i e^{c\nu_i/m}
 \le e^{-2.83c}(m-1+e^c)
 \\ &\le e^{-(2.83-20/9)c}+e^{-1.83c}\lt0.4 .
 \end{aligned}
```

The second inequality is the chord bound for the exponential on $`[0,1]`$ and $`\sum\nu_i=m`$. The last uses $`\log m\le20c/9`$ and $`c\ge1.8`$.

Finally the desired difference is the coefficient of

```math
 (1-q)F(q)=\prod_i(1-q^{a_i})\sum_j P_jq^j.
```

For $`b=0,\ldots,m`$ let $`T_b`$ be the sum of $`P_{k-\sum_{i\in I}a_i}`$ over subsets $`I`$ of size $`b`$. Adding one new index to a subset gives $`(b+1)T_{b+1}\le0.4T_b`$ by (L2) and the preceding bound. If the current coefficient has negative index, all further terms vanish. Thus the alternating sum $`T_0-T_1+T_2-\cdots`$ is nonnegative. This completes the large-tilt case.

## Verification

The [integral part](LONG-LINE-ARCS.md) uses elementary scalar comparisons. The [optional checker](check_long_line.py) encloses them using Python 3.12, `python-flint==0.9.0` and assertions enabled.

```sh
python3 check_long_line.py
```

I ran these checks at 80 bits and again at 160 bits. Both passed. The separate [middle proof](BAND.md) still requires its computer-assisted estimates.

As [supplementary checks](check_growth.py) I tested (L2) on all 587 multisets of two through six weights from 1 through 6 which either contain 1 or contain both 2 and 3. At the five exponential parameters 0.05, 0.09, 0.13, 0.21 and 0.31 I expanded the reciprocal product through degree 130 and compared the largest applicable coefficient ratios for shifts from the ceiling of the threshold on. This covered 2,357,449 comparisons. I also expanded the full shifted hook product directly for 84 diagrams with 27 through 60 cells off a longest row and first row of length four times that number or five times that number plus one. All 317,284 comparisons passed. These are author checks only. No independent review or Lean verification.

[Tracking issue #1709](https://github.com/1337isnot1337/solved-conjectures/issues/1709) · [Overview](README.md)
