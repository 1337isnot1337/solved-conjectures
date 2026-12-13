# Entropy of one and two legal words

This supplies the strict entropy estimates for [the moment calculation](MOMENTS.md). Use natural logarithms, with $`0\log 0=0`$. Write $`D`$ for relative entropy and $`u`$ for the uniform distribution on the indicated finite set.

A word of length four is legal if it has a singleton letter. For an alphabet of three letters there are 24 words of multiplicity pattern $`3+1`$ and 36 of pattern $`2+1+1`$. Write $`f=60/81=20/27`$. On a two-letter alphabet there are eight legal words, a proportion $`1/2`$.

## The local inequalities

Let $`\nu`$ be any law on legal words on three letters, or on ordered pairs of such words. For pairs, view the result as a word on the nine ordered pairs of letters. Let $`p`$ be the law of a uniformly selected position. For a single word we also allow a two-letter alphabet. Then

```math
 \begin{aligned}
 D(\nu\Vert u_{\rm legal})&\ge 4D(p\Vert u) &&\text{for one word},
 \\ D(\nu\Vert u_{\rm legal})&\ge \frac{847}{250}D(p\Vert u) &&\text{for a pair}.
 \end{aligned} \tag{1}
```

The uniform reference law on pairs is the product of the uniform legal laws. Let $`P(p)`$ be the probability of legality, in both coordinates for a pair, for four independent draws from $`p`$. Comparing $`\nu`$ with those draws conditioned on legality gives

```math
 D(\nu\Vert u_{\rm legal})\ge
 4D(p\Vert u)-\log\frac{P(p)}{P(u)}. \tag{2}
```

Indeed the expectation of the log probability of a word under independent draws is $`4\sum p_i\log p_i`$, without any exchangeability assumption. A word of positive $`\nu`$-probability certifies $`P(p)>0`$.

For two letters with probabilities $`x,1-x`$, put $`t=x(1-x)\le1/4`$. Then $`P(p)=4t(1-2t)\le 1/2`$. We next bound the other two cases.

## Quartic estimates

For a three-letter law $`r`$ put $`V(r)=\sum_i(r_i-1/3)^2`$. We use

```math
 \sum_i (2r_i-1)^4-\frac1{27}\ \ge\ \frac{56}{27}V(r). \tag{3}
```

Indeed let $`a_i=r_i-1/3`$ and $`V=V(r)`$. Since $`\sum a_i=0`$, $`\sum a_i^4=V^2/2`$. Cauchy–Schwarz on $`\sum a_i(a_i^2-V/3)`$ gives $`\sum a_i^3\le V^{3/2}/\sqrt6`$. The left side of (3) is

```math
 \frac83 V-\frac{32}{3}\sum_i a_i^3+8V^2
 \ge V\left(\frac83-\frac{32}{3\sqrt6}\sqrt V+8V\right)
 \ge\frac{56}{27}V .
```

Write $`s_i(x)=2\mathbf1_{\{x=i\}}-1`$. For four letters $`x_1,\ldots,x_4`$ the legality indicator is

```math
 \frac14\left(3-\sum_{i=1}^3\prod_{\ell=1}^4s_i(x_\ell)\right).
```

Zero or two of the three counts are odd. Legality is precisely the latter case. Thus (3) shows $`P(r)\le f`$ for a single three-letter word, proving the first part of (1).

For a pair law $`p=(p_{ij})`$, let $`r,c`$ be the row and column marginals. Set

```math
 X=\sum_{ij}(p_{ij}-1/9)^2,\quad R=V(r)+V(c),\quad
 z_{ij}=1-2r_i-2c_j+4p_{ij}.
```

These $`z_{ij}`$ are the expectations of the products of the two signs at one position. Multiplying the two indicators gives

```math
 16P(p)=9-3\sum_i(2r_i-1)^4-3\sum_j(2c_j-1)^4+\sum_{ij}z_{ij}^4 .
```

By expansion $`\sum z_{ij}=1`$ and $`\sum(z_{ij}-1/9)^2=16X-4R`$. For $`-1\le z\le1`$, $`t=1/9`$,

```math
 z^4-t^4-4t^3(z-t)=(z-t)^2\big((z+t)^2+2t^2\big)
 \le \frac{34}{27}(z-t)^2.
```

Subtract the uniform value and apply (3) to obtain

```math
 P(p)-f^2\le\frac{34}{27}X-\frac{19}{27}R
 \le\frac{34}{27}(X-R/2). \tag{4}
```

## An entropy bound including the margins

We prove

```math
 D(p\Vert u_9)\ge \frac{15}{4}(X-R/2). \tag{5}
```

Put $`g(x)=x\log x-x+1`$. For any nonnegative $`x_1,x_2,x_3`$,

```math
 F=\sum_i g(x_i)+\frac56\sum_{i\lt j}(x_i-1)(x_j-1)\ge0. \tag{6}
```

To see the application, take $`x_j=9p_{ij}`$ along each row and sum (6) divided by nine. Expanding the pair products gives $`D(p\Vert u_9)\ge(15/4)(X-V(r))`$. The column argument and averaging give (5).

For (6), $`F`$ attains its minimum, since the pair products are bounded below in sum by a linear function and $`g`$ grows superlinearly. No coordinate at a minimum vanishes, by the right derivative of $`g`$ there. At a stationary point $`\log x_i-(5/6)x_i`$ is the same for all three indices. Hence at most two values occur. If all agree, stationarity forces all to be one. Otherwise the larger value exceeds $`6/5`$. It cannot occur twice at a minimum, since varying two such coordinates by opposite increments has negative second derivative.

Write the values as $`x,y,y`$, with $`x>6/5`$. Stationarity gives $`\log x=(5/3)(1-y)`$, so $`0<t=1-y\lt1`$. Substitution reduces (6) to

```math
 1+\frac53 t+\frac56 t^2+2g(1-t)-e^{5t/3}\ge0. \tag{7}
```

Here is a short rational verification. Divide the left side by $`t^2`$. Use $`g(1-t)=\sum_{i\ge2}t^i/(i(i-1))`$ through index ten. For the exponential tail from index eleven, bound ratios after its first term by $`5/36`$ and $`t^{11}`$ by $`t^{10}`$. Thus a lower bound on $`[0,1]`$ is

```math
 B(t)=\frac56+
 \sum_{i=2}^{10}\left(\frac2{i(i-1)}-\frac{(5/3)^i}{i!}\right)t^{i-2}
 -\frac{(5/3)^{11}}{11!(1-5/36)}t^8 .
```

For $`j=0,1,2,3`$, write $`B((j+u)/4)=\sum_{\ell=0}^8 b_\ell u^\ell`$. The nine degree-eight Bernstein coefficients are
$`\sum_{\ell=0}^k b_\ell\binom{k}{\ell}/\binom{8}{\ell}`$ for $`0\le k\le8`$. Their minima on the four respective intervals exceed $`3/10, 9/50, 1/20, 1/2000`$ by direct substitution. The basis polynomials $`\binom{8}{k} u^k(1-u)^{8-k}`$ are nonnegative and sum to one. This proves (7). [Exact arithmetic](check.py) reproduces all 36 comparisons.

Combining (4), (5) and $`\log x\le x-1`$ gives

```math
 \log(P(p)/f^2)\le\frac{34}{27f^2}\frac4{15}D(p\Vert u_9)
 =\frac{153}{250}D(p\Vert u_9).
```

Together with (2) this proves (1).

## Edge symmetry

For each single alphabet of size $`k=3`$ or $`4`$, let $`K`$ move a color uniformly to a different color. For pairs take the product of two such transitions for $`k=4`$. In this subsection let $`\pi`$ denote a law on the center colors or pairs, and $`p_i`$ the conditional law of a neighbor given center $`i`$. Require $`\rho_{ij}=\pi_i p_i(j)`$ to be symmetric and supported on allowed transitions. Put

```math
 d=D(\pi\Vert u),\qquad h=\sum_i\pi_i D(p_i\Vert K_i).
```

The second marginal of $`\rho`$ is $`\pi`$. By projecting to it in the divergence from $`\pi_i K_{ij}`$,

```math
 h\ge D(\pi\Vert\pi K)
 =d-\sum_j\pi_j\log\frac{(\pi K)_j}{u_j}.
```

In the single case $`(\pi K)_j=(1-\pi_j)/(k-1)`$. The subtracted sum is nonpositive by $`\log x\le x-1`$ and $`\sum\pi_j^2\ge 1/k`$. Thus $`h\ge d`$.

In the pair case suppose **both individual color margins of the center law are uniform**. Then $`(\pi K)_j=1/16+(\pi_j-1/16)/9`$ by inclusion-exclusion. The subtracted sum is at most $`(16/9)\sum_j(\pi_j-1/16)^2`$. For any law $`q`$ on four points,

```math
 D(q\Vert u_4)\ge \frac85\sum (q_i-1/4)^2. \tag{8}
```

Indeed minimize the difference. As in (6) the minimum is interior, with $`\log q_i-(16/5)q_i`$ constant. If nonuniform, the larger value exceeds $`5/16`$ and occurs once by the opposite-increments argument. For $`q=(x,(1-x)/3,(1-x)/3,(1-x)/3)`$ the difference has derivative

```math
 \log\frac{3x}{1-x}-\frac{64}{15}(x-1/4).
```

On $`[1/4,1)`$ this derivative starts at zero, increases to $`3/8`$, decreases to $`5/8`$ and then increases, as seen from its derivative $`1/(x(1-x))-64/15`$. Its value at $`5/8`$ is $`\log 5-8/5>0`$ (for instance use the first five terms of $`2\sum_{j\ge0}(2/3)^{2j+1}/(2j+1)`$). This proves (8).

Apply (8) to the four conditional rows $`4\pi_{i,\cdot}`$, averaging with weights $`1/4`$. Thus $`d\ge(32/5)\sum_j(\pi_j-1/16)^2`$ and

```math
 h\ge\frac{13}{18}d. \tag{9}
```

The strict margin needed in the pair case is small but positive,
$`(847/250-2)(13/18)=4511/4500>1`$. The [moment proof](MOMENTS.md) uses (9) only for limiting laws with uniform margins.
