# The sharp leading factor for high-dimensional difference bases

## Theorem

Put $`B_N=\{-N,\ldots,N\}`$ and $`Q=(2N+1)^d`$ for positive integers $`N,d`$. If a finite set $`A\subset\mathbb R^d`$ satisfies $`B_N^d\subseteq A-A`$, then

```math
|A|^2 \ \ge\ \frac{Q}{1/2+\exp(-d/7682400)}. \tag{1}
```

In particular the lower bound has no restriction on the diameter or integrality of the marks. Conversely there are rulers in $`\{0,\ldots,N\}^d`$ of size at most

```math
\big(2^{(d+1)/2}+o_d(1)\big)N^{d/2}
\qquad (N\to\infty,\ d\text{ fixed}). \tag{2}
```

Let $`F_d(N)`$ be the minimum size with this box restriction. For the coefficient $`c_d=\lim_{N\to\infty}F_d(N)/N^{d/2}`$ these estimates give

```math
\frac{\sqrt 2}{\sqrt{1+2\exp(-d/7682400)}}
\ \le\ \frac{c_d}{2^{d/2}}\ \le\ \sqrt 2 . \tag{3}
```

The same bounds hold with the inner limit replaced by either a liminf or a limsup, even without the box restriction. In particular

```math
0\le \sqrt 2-\frac{c_d}{2^{d/2}}
\le \sqrt 2\,\exp(-d/7682400).
```

This proves [Eriksson's Conjecture 4.3](https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/versions/v1/), including an exponential rate. The last inequality uses $`(1+2x)^{-1/2}\ge 1-x`$ for $`x\ge0`$. We give a short existence argument for the fixed-dimensional limit at the end. Only a [separate refinement](gap.md) uses the full measure transfer theorem from that paper.

The main point is that the counting estimate $`|A|^2\ge Q`$ loses a factor tending to two. Choose one ordered pair for each requested difference. If the graph of these choices is dense enough to improve (3), it has many triangles. But on a triangle, three approximately independent vertices cannot have all three differences close to uniform on a typical coordinate. Conditioning on a few bits makes that obstruction quantitative.

## 1. A phase obstruction

We use the following fact about three complex numbers $`z_1,z_2,z_3`$. If $`a>0`$, then

```math
\max_{(s,t)\in E}|z_s\overline{z_t}+a|\ \ge\ a/2,
\qquad E=\{(1,2),(2,3),(3,1)\}. \tag{4}
```

Otherwise each $`-z_s\overline{z_t}`$ has real part greater than $`a/2`$ and imaginary part of absolute value less than $`a/2`$. Its argument lies strictly between $`-\pi/4`$ and $`\pi/4`$. Their product cannot be negative real, yet it equals $`-|z_1z_2z_3|^2`$ and is nonzero.

For the uniform probability measure on $`B_N`$, the character $`u(x)=e^{i\theta x}`$ at $`\theta=3\pi/(2N+1)`$ has mean

```math
\frac{1}{2N+1}\sum_{j=-N}^N e^{i\theta j}
=\frac{\sin((2N+1)\theta/2)}{(2N+1)\sin(\theta/2)}
=-a_N,\qquad
a_N\ge \frac{2}{3\pi}>\frac15. \tag{5}
```

The sign in (5) and the phase constraint (4) are both essential.

## 2. Entropy estimate for three differences

Here is a product version of the argument. All random variables in the proof have finite range. Use natural logarithms. Let $`X_1,X_2,X_3`$ be random vectors, possibly dependent. Suppose their cyclic differences $`Y_{st}=X_s-X_t`$ take values in a product of finite sets with reference law $`U=\bigotimes_{j=1}^d U_j`$. For each coordinate suppose there is a unit complex character $`u_j`$ with

```math
u_j(x-y)=u_j(x)\overline{u_j(y)},\qquad
\mathbb E_{U_j}u_j=-a_j,\qquad a_j\ge a>0 .
```

It is enough that the identities hold for the values used. Write $`H`$ for entropy, $`D`$ for relative entropy and $`I`$ for mutual information. Assume

```math
\begin{aligned}
\mathcal T(X_1,X_2,X_3)
&:=\sum_{s=1}^3 H(X_s)-H(X_1,X_2,X_3)\le L,
\\ D(\mathcal L(Y_{st})\Vert U)&\le L\qquad ((s,t)\in E).
\end{aligned} \tag{6}
```

Then

```math
L \ \ge\ \frac{a^4 d}{96(a^2+128)} . \tag{7}
```

The first quantity in (6) is the relative entropy of the joint law from the product of its three marginals, also called total correlation. In particular it is nonnegative. A conditional version is the average of this quantity in the conditional laws.

**Entropy facts.** We use the chain rule and subadditivity of entropy. For any $`|f|\le1`$, including complex-valued $`f`$,

```math
|\mathbb E_P f-\mathbb E_R f|\le\sum_x|P(x)-R(x)|
\le\sqrt{2D(P\Vert R)} . \tag{8}
```

For the second inequality, group the points according to $`P(x)\ge R(x)`$ and apply the log-sum inequality (convexity of $`x\log x`$). If the first group has masses $`p,q`$, the resulting binary relative entropy is at least $`2(p-q)^2`$. As a function of $`p`$ it has value and first derivative zero at $`q`$, and second derivative $`1/[p(1-p)]\ge4`$. Boundary cases follow by limits. The original sum of absolute differences is $`2(p-q)`$.

### 2.1 Revealing one bit

Let $`Z`$ be the transcript of the bits revealed so far, initially constant. In the conditional law given $`Z=z`$, use the notation $`\mathbb E_z`$. For each coordinate $`j`$ put $`V_s=u_j((X_s)_j)`$ and define

```math
b_j(z)=\max_{(s,t)\in E}
\left|\mathbb E_z V_s\overline{V_t}
-(\mathbb E_z V_s)\overline{\mathbb E_z V_t}\right| .
```

If $`\mathbb E b_j(Z)>a/4`$ for some $`j`$, fix that $`j`$. In every cell $`z`$, pick a maximizing pair $`(s,t)`$. There is a sign $`B`$ determined by $`X_s`$ in that cell such that

```math
\left|\mathbb E_z B\overline{V_t}
-(\mathbb E_z B)\overline{\mathbb E_z V_t}\right|
\ge b_j(z)/2 .
```

Indeed one of the real and imaginary parts of $`V_s`$ has covariance of modulus at least $`b_j(z)/2`$ with $`\overline{V_t}`$. For $`-1\le v\le1`$, the average of $`2\mathbf 1_{\{v>t'\}}-1`$ over a uniform threshold $`t'\in[-1,1]`$ equals $`v`$. Some threshold retains at least the modulus of the average covariance.

Apply (8) to the joint law of $`(B,X_t)`$ and the product of its marginals in this cell, testing against $`B\overline{V_t}`$. It gives $`I_z(B;X_t)\ge b_j(z)^2/8`$. The drop in conditional total correlation on revealing $`B`$, averaged over its two possible values in the cell, is

```math
\sum_{\ell=1}^3 I_z(B;X_\ell)-I_z(B;X_1,X_2,X_3)
=\sum_{\ell\ne s} I_z(B;X_\ell)\ge b_j(z)^2/8 .
```

The two cancelled terms equal $`H_z(B)`$ because the sign is a function of $`X_s`$ given the transcript. The coordinate is common to all cells at this step. The pair, component and threshold may depend on the old transcript, so only **one** additional bit is recorded.

Averaging over $`z`$ gives a drop greater than $`a^2/128`$ by Jensen's inequality. Iterate until no such coordinate exists. Nonnegativity and (6) ensure termination, with

```math
H(Z)\le (128L/a^2)\log 2\le128L/a^2,\qquad
\mathbb E b_j(Z)\le a/4\quad(1\le j\le d). \tag{9}
```

### 2.2 Charging the differences

For each $`j,z`$, apply (4) to the three conditional means $`\mathbb E_z V_s`$ and to $`a_j`$. By the triangle inequality, (9) implies

```math
\mathop{\mathrm{Av}}_z\max_{(s,t)\in E}
\left|\mathbb E_z u_j((Y_{st})_j)+a_j\right|
\ge a/2-\mathbb E b_j(Z)\ge a/4 .
```

Here $`\mathop{\mathrm{Av}}_z`$ denotes the average with weights $`\Pr(Z=z)`$. Squaring the lower bound, using Jensen, bounding the squared maximum by the sum of squares and applying (8) gives

```math
\sum_{(s,t)\in E}\mathop{\mathrm{Av}}_z
 D\big(\mathcal L((Y_{st})_j\mid Z=z)\Vert U_j\big)\ge a^2/32 , \tag{10}
```

where each conditional law is taken at the indicated transcript. For each of the three differences $`Y`$, the product form of $`U`$ and subadditivity of conditional entropy give

```math
\begin{aligned}
\sum_{j=1}^d\mathop{\mathrm{Av}}_z D\big(\mathcal L(Y_j\mid Z=z)\Vert U_j\big)
&\le \mathop{\mathrm{Av}}_z D\big(\mathcal L(Y\mid Z=z)\Vert U\big)
\\ &=D(\mathcal L(Y)\Vert U)+I(Y;Z)
\\ &\le L+H(Z).
\end{aligned}
```

Summing (10) proves $`d a^2/32\le3L(1+128/a^2)`$, which is (7).

## 3. One edge for each difference

Put $`m=|A|`$. For each pair of nonzero opposite differences in $`B_N^d`$, select one representing ordered pair of marks and use the reversed pair for the opposite difference. Select one loop for zero. The resulting symmetric relation $`R`$ has exactly $`Q`$ ordered edges. Its density on independent uniform marks is $`\beta=Q/m^2\le1`$.

Let $`p`$ be the probability that three independent uniform marks form a triangle in this relation, allowing repetitions. With $`d_R(x)`$ the fraction of marks related to $`x`$, the common-neighbour fraction of $`x,y`$ is at least $`d_R(x)+d_R(y)-1`$. Multiply by $`\mathbf 1_R(x,y)`$ and average. Thus

```math
p\ge 2\mathbb E d_R(x)^2-\beta
\ge \beta(2\beta-1).
```

In particular $`\beta\le1/2+p`$. This argument also covers loops.

Condition the three marks on forming a triangle. This is possible because the chosen loop gives at least one such triple. The resulting $`(X_1,X_2,X_3)`$ is uniform on $`p m^3`$ triples. Its total correlation is at most $`3\log m-\log(pm^3)=\log(1/p)`$.

Each prescribed difference of a given pair determines its **entire ordered edge**, leaving at most $`m`$ choices for the third mark. Consequently each value of that difference has probability at most $`1/(p m^2)\le 1/(pQ)`$. Its relative entropy from uniform on $`B_N^d`$ is at most $`\log(1/p)`$.

Apply (7) with $`a=1/5`$ from (5) and $`L=\log(1/p)`$. This gives $`p\le\exp(-d/7682400)`$, proving (1). In fact the same argument works for any product of finite symmetric target sets containing zero, with no nonzero self-inverse elements, that admit the uniformly negative character averages in Section 2. The coordinates need not have equal sizes.

## 4. The matching upper bound

For a positive integer $`h\le N`$ take an endpoint block $`L=\{0,\ldots,h-1\}`$, its reflection $`R=N-L`$ and a grid $`P=\{0,h,\ldots,\lfloor N/h\rfloor h\}\cup\{N\}`$. Use the union

```math
A=\big(L\times(L\cup R)^{d-1}\big)\cup P^d .
```

Reverse a requested difference if needed so that its first coordinate is nonnegative. For a coordinate $`t\ge0`$, choose the least grid point $`p\ge t`$, giving $`p-t\in L`$. For $`t\lt0`$, choose the greatest grid point $`p\le N+t`$, giving $`p-t\in R`$. Thus the requested vector is a difference from the grid to the endpoint blocks. This is a discrete version of Eriksson's face-corner construction.

The size is at most $`2^{d-1}h^d+(N/h+2)^d`$. Taking $`h\sim 2^{-(d-1)/(2d)}\sqrt N`$ for each fixed $`d`$ proves (2).

## 5. Why the inner limit exists

We include this elementary lifting argument so that (3) does not depend on a continuous transfer theorem. We use the prime number theorem and cyclic difference bases of size $`(1+o(1))\sqrt m`$ for $`m=p(p-1)`$, $`p`$ prime. Here is the standard primitive-root construction. In $`\mathbb Z/(p-1)\times\mathbb F_p`$, take $`(i,g^i)`$ for all residues $`i`$ and a primitive root $`g`$. For any nonzero first difference $`b`$, the second differences $`g^i(g^b-1)`$ run through all nonzero values. Complete the two axes with $`O(\sqrt p)`$ marks using the one-dimensional grid in Section 4 on each axis. The Chinese remainder theorem identifies the product with $`\mathbb Z/m`$. Use representatives $`D\subseteq\{0,\ldots,m-1\}`$.

Fix a ruler $`S`$ of span $`n`$ in dimension $`d`$. For growing $`N`$ take the largest prime $`p\le\sqrt{N/(n+1)}`$. Then $`(n+1)m\le N`$ and $`m\sim N/(n+1)`$. The set $`mS+D^d`$ lies in the required box and covers the difference box of radius $`mn`$. Indeed, choose the digit difference in each coordinate to give the requested residue modulo $`m`$. After subtracting it and dividing by $`m`$, the integer quotient has absolute value strictly less than $`n+1`$. These quotients form a difference of points of $`S`$.

Write $`w=N-mn`$. For each coordinate, cover the outer slab of lags with that coordinate in $`[mn,N]`$ by taking a one-dimensional ruler of span $`w`$ and its translate by $`mn`$ in this coordinate, in product with rulers of span $`N`$ in the remaining coordinates. Reversal covers the opposite slab. This costs $`O_d(\sqrt{w+1}\,N^{(d-1)/2})`$ marks in total. As $`N`$ tends to infinity with $`n,d`$ fixed,

```math
\limsup_{N\to\infty}\frac{F_d(N)}{N^{d/2}}
\le \frac{F_d(n)}{(n+1)^{d/2}}+\frac{C_d}{\sqrt{n+1}}
```

for a constant independent of $`n`$, using an optimal $`S`$. Send $`n`$ to infinity along a subsequence attaining the liminf. This proves existence and completes the argument. $`\square`$
