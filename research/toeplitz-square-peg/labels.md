# The shortest span of a square on a logarithmic spiral

OpenAI Codex and Cinna Davis

This answers two questions in [Paloviita, §5, item 1](https://doi.org/10.5281/zenodo.24790576), using the [classification by phases](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/resonance.md). The first is the sharp constant in Proposition 10. The second asks if a congruence observed in §2.5 characterizes the integer labels of squares.

**Theorem.** Let $`\kappa\gt0`$. If four points of $`e^{(-\kappa+i)t}`$ with all four parameters lying in an interval of length $`2\pi T`$ form a square, then

```math
 \kappa T^2\gt \frac1{2\pi}.
```

The right hand side is the infimum, even for $`T\ge1`$. The congruences of §2.5 are necessary and insufficient. We give an exact replacement.

## 1. Translating the labels

Write the times of the corners in counterclockwise order as $`\theta_0,\theta_1,\theta_2,\theta_3`$. Begin with the corner of least modulus. In the notation of the source put

```math
 A=\theta_0-\theta_2,\qquad B=\theta_1-\theta_3,\qquad
 \Delta=\theta_0+\theta_2-\theta_1-\theta_3 .
```

Write $`a,b,k`$ for the nearest integers to $`A/\pi,B/\pi,\Delta/\pi`$. Our lower-case $`a,b`$ are labels here. For the three **logarithmic distance ratios** denoted by $`a,b,c`$ in the classification we use $`l_1,l_2,l_3`$.

Use the normalized square $`v_0=1+i`$, $`v_j=i^j v_0`$, with pole $`q=x+iy`$ in $`x\gt y\gt0`$, allowing reflection. Let $`\chi=1`$ for a direct normalization and $`-1`$ for a reflected one. The distances $`d_j=|v_j-q|`$ decrease strictly in the order $`2,1,3,0`$. Thus the earliest and latest corners are opposite, $`A`$ is the whole parameter span and $`|B|\lt A`$. The three successive positive gaps in chronological order are

```math
 g_j=\lambda l_j=2\pi n_j+\chi\delta_j,\qquad
 \lambda=1/\kappa .
```

Here $`\delta_1,\delta_2,\delta_3`$ are the three angles of Section 2 of the classification, in $`(-\pi,0),(0,\pi),(0,2\pi)`$ respectively. In particular

```math
 A=g_1+g_2+g_3,\qquad B=-\chi g_2,\qquad \Delta=g_3-g_1\gt0 .
```

For the last inequality, the two pairs of squared distances have equal sums and $`d_2^2,d_0^2`$ are more spread out. Hence $`d_1 d_3\gt d_2 d_0`$.

The pole cannot be on the circumcircle, by Section 4 of the classification. Put $`h=1`$ for its interior and $`h=2`$ for its exterior. We have

```math
 \begin{aligned}
 (h-\tfrac12)\pi &\lt \delta_1+\delta_2+\delta_3\lt(h+\tfrac12)\pi,\\ (h-\tfrac12)\pi &\lt \delta_3-\delta_1\lt(h+\tfrac12)\pi,\\ (2-h-\tfrac12)\pi &\lt \delta_2\lt(2-h+\tfrac12)\pi .
 \end{aligned}
```

In fact the first two quantities lie in $`(\pi,3\pi/2)`$ inside and in $`(3\pi/2,2\pi)`$ outside. They are arguments of

```math
 \frac{q-v_0}{q+v_0},\qquad
 \frac{q^2-2i}{q^2+2i},
```

respectively. Both fractions have negative imaginary part and real part of the sign of $`|q|^2-2`$. Their indicated lifts follow by continuity in the sector from the common value $`3\pi/2`$ on the circumcircle. For $`\delta_2`$ the dot product of the two vectors is $`|q|^2-2`$.

Consequently there are no ties in rounding, and

```math
 \boxed{\quad a=2(n_1+n_2+n_3)+\chi h,\quad
 b=-2\chi n_2-(2-h),\quad k=2(n_3-n_1)+\chi h .\quad} \tag{1}
```

The labels have one parity. Modulo four $`k+a-b`$ is three for odd labels and zero for even labels. A cyclic shift acts by $`(a,b,k)\mapsto(b,-a,-k)`$, preserving the rule. This proves the observed congruences for every square. Conversely, take precisely the entries of the two lists in Section 1 of the classification, apply (1) with the corresponding value of $`h`$, and include all cyclic shifts. This gives exactly the attainable triples.

## 2. Infinitely many false positives

Recall that $`0\lt t\lt s=\sqrt2-1`$ is determined by

```math
 \frac{a_*(t)}{b_*(t)}=\frac{2\pi n_1-\chi\pi/4}{2\pi n_2+\chi\pi/2},\qquad
 a_*=\log\frac{\sqrt2}{1+t},\quad b_*=\log\frac{1+t}{1-t},\quad
 c_*=\log\frac{1-t}{\sqrt2 t}.
```

Write $`M=(2\pi n_1-\chi\pi/4)c_*/a_*-5\chi\pi/4`$. The lists require $`2\pi n_3`$ strictly between $`2\pi n_1-\chi h\pi`$ and $`M`$. In this order the first endpoint is always smaller. Indeed $`a_*,c_*`$ vanish at $`s`$ and

```math
 \frac{c_*'}{a_*'}=\frac{1+t}{t(1-t)}\gt 3+2\sqrt2
```

on the open interval, with equality in the limit at $`s`$. Integration gives the same strict inequality for $`c_*/a_*`$. Use $`n_1\ge1`$ if $`\chi=1`$ and $`n_1\ge0`$ if $`\chi=-1`$.

Take the triples

```math
 (a,b,k)=(2N^2+16N+1,-2N^2-1,12N+1)
```

for positive integers $`N`$. They satisfy the rule and $`0\lt k\lt a-|b|`$. If such a triple occurs, it already starts at the least modulus, since $`a\gt|b|+1`$ and the extreme times are opposite. Its odd parity gives $`h=1`$. Its negative $`b`$ forces $`\chi=1`$, since for the other sign $`n_2\ge1`$. Formula (1) now forces

```math
 n_1=N,\qquad n_2=N^2,\qquad n_3=7N .
```

But $`a_*/b_*\to0`$ forces $`t\to s`$, and $`M/(2\pi N)\to 3+2\sqrt2\lt7`$. Thus none of these triples occurs for sufficiently large $`N`$.

## 3. The strict bound for the span

Put $`u=\kappa A`$. The identity

```math
 e^{(\kappa-i)\Delta}=\cosh((\kappa-i)A) \tag{2}
```

is Lemma 1 of the source. Indeed for complex corners $`z_j=c+i^j w`$ we have $`z_0^2+z_2^2=2z_1z_3`$. Divide by $`2z_0z_2`$.

If $`\Delta\ge\pi`$, taking log moduli in (2) gives

```math
 \kappa\pi\le\kappa\Delta\le\log\cosh u\lt u^2/2 .
```

The last inequality follows by integrating $`\tanh t\lt t`$. Hence $`\kappa A^2\gt2\pi`$.

Suppose $`0\lt\Delta\lt\pi`$. The second argument in Section 1 shows that $`\chi=-1`$ and $`n_3=n_1+1`$. The exterior list excludes this value, since it would equal the lower endpoint. Thus $`h=1`$. Because $`n_1\ge0`$ and $`n_2\ge1`$, formula (1) gives $`a\ge3`$ and $`A=a\pi-\alpha`$ with $`0\lt\alpha\lt\pi/2`$. Therefore $`A\gt5\pi/2`$. If $`\kappa A^2\le 2\pi`$ we must have $`u\lt4/5`$.

Write $`\beta=\pi-\Delta`$. By (2) and oddness of $`a`$,

```math
 e^{\kappa\Delta+i\beta}=\cosh(u+i\alpha),\qquad
 0\lt\beta=\arctan(\tanh u\tan\alpha)\le\alpha\le(\pi/2)\sin\alpha .
```

Taking log moduli and completing a square in $`\sin\alpha`$ gives

```math
 \begin{aligned}
 \kappa\Delta+\frac{u^2\beta}{2\pi}
 &\le \log\cosh u-\frac{\sin^2\alpha}{2\cosh^2u}+\frac{u^2}{4}\sin\alpha\\ &\le \log\cosh u+\frac{u^4\cosh^2u}{32}
 \lt \frac{u^2}{2}.
 \end{aligned}
```

For the strict inequality note that $`t-\tanh t=\int_0^t\tanh^2 r\,dr`$ gives first $`\tanh t\ge t-t^3/3`$ and then, by squaring this nonnegative lower bound for $`0\le t\le u`$ and integrating twice,

```math
 u^2/2-\log\cosh u\ge u^4(1/12-u^2/45).
```

Also $`\cosh u\le1/(1-u^2/2)\le25/17`$ by its series, and $`1/12-16/1125\gt(25/17)^2/32`$.

Substitute $`\beta=\pi-\Delta`$ and divide by $`\Delta\gt0`$. This gives $`\kappa\lt u^2/(2\pi)`$, contradicting $`\kappa A^2\le2\pi`$. As $`2\pi T\ge A`$, the claimed strict bound follows.

## 4. Sharpness

Use the interior list for $`\chi=1`$, $`n_1=n_3=N\ge1`$, $`n_2=0`$. These entries exist by the estimate of $`M`$ in Section 2. We have $`A\to\infty`$ and $`\pi\lt\Delta\lt3\pi/2`$. The ratio $`l_1`$ is bounded on the closed inside sector, so $`g_1\to\infty`$ gives $`\lambda\to\infty`$. Then $`l_2=g_2/\lambda\to0`$ and $`l_3-l_1=\Delta/\lambda\to0`$.

Consequently $`q\to0`$. In fact $`l_2\to0`$ forces any limit to have $`x=y`$, the corner $`v_0`$ is excluded since $`l_3`$ would diverge, and $`d_1d_3=d_2d_0`$ on this diagonal only at zero. The limiting angles there give $`\Delta\to\pi`$.

As $`q\to0`$, we have $`l_1\sim y`$ and $`l_2\sim x-y`$ by taking logarithms of the distance ratios with $`d_2^2-d_1^2=4y`$ and $`d_1^2-d_3^2=4(x-y)`$. Thus $`(x-y)/y\to0`$ by $`g_2/g_1\to0`$. We also have

```math
 u=\log(d_2/d_0)\sim x+y,\qquad
 l_3-l_1=\tfrac12\log\left(1+\frac{16xy}{d_2^2 d_0^2}\right)\sim2xy\sim u^2/2 .
```

It follows that for $`T=A/(2\pi)`$,

```math
 \kappa T^2=\frac{\Delta}{4\pi^2}\frac{u^2}{l_3-l_1}
 \longrightarrow \frac1{2\pi}.
```

This is an infimum over square orbits on logarithmic spirals. The [unrestricted square peg question](https://github.com/1337isnot1337/solved-conjectures/issues/3045) remains open here. This is a written proof candidate without formal verification.
