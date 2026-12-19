# Equal sums of two cubes with two small roots

Let $`X\ge1\text{ and }1\le Y\le2X`$. Count positive integer solutions

```math
a\lt b\le c\lt d,\qquad
a^3+d^3=b^3+c^3,\qquad
X\le d\lt 2X,\quad b\le Y.
```

**Proposition.** The number is $`O(Y^{4/3}(\log(2Y))^4)`$, with an absolute constant. There is no primitivity restriction.

In particular, without any upper bound on the two larger roots, there are $`O(Y^{4/3}(\log(2Y))^5)`$ such solutions with $`b\le Y`$. Indeed $`d^2\le d^3-c^3\lt b^3`$ gives $`d\lt Y^{3/2}`$. Sum the proposition over dyadic blocks, using the upper endpoint of the block as the cutoff when it is smaller than $`Y`$.

The point of the estimate is the power of the *second-smallest* root. The global estimate in [Heath-Brown, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa79/aa7913.pdf#page=2) uses the largest coordinate instead. We adapt his three conic pencils by giving them different height thresholds.

## 1. The three fractions

First suppose $`\gcd(a,b,c,d)=1`$. Set $`\lambda=Y/X`$. We need only treat $`\lambda\ge X^{-1/3}`$, by the inequality above. Also $`c\ge 2^{-1/3}d`$.

Use the following three rows. In each, write $`(L,R)=g(u,v)`$ with $`g=\gcd(L,R)`$.

| Row | $`L`$ | $`R`$ | $`M`$ | $`N`$ |
| --- | --- | --- | --- | --- |
| 1 | $`d-c`$ | $`b-a`$ | $`d+c`$ | $`b+a`$ |
| 2 | $`d-b`$ | $`c-a`$ | $`d+b`$ | $`c+a`$ |
| 3 | $`d+a`$ | $`c+b`$ | $`d-a`$ | $`c-b`$ |

In each row $`R-L=r=b+c-a-d`$. To see the sign and size, put $`D=d^2+dc+c^2`$. Then

```math
\frac{d-c}{b-a}=\frac{b^2+ab+a^2}{D},\qquad
r=(b-a)\frac{D-(b^2+ab+a^2)}{D}
 \ge \frac{(b-a)(c-a)c}{3d^2} \gt 0.
```

In fact the difference in the numerator is the sum of $`d^2-b^2`$, $`dc-ab`$ and $`c^2-a^2`$. Thus $`0\lt u\lt v`$. The first row has $`u\le 3\lambda^2v`$. In the other two rows $`v-u\ll\lambda v`$. For the second row this follows from $`r\le b`$ and $`c-a\gg X`$ when $`Y\le X/4`$, and is automatic otherwise. For the third row use $`c+b\ge c`$.

Write $`g_i,v_i`$ for the values from row $`i`$. Reducing the cubic identity modulo $`r`$ and substituting $`a\equiv b+c-d`$ gives

```math
r\mid 3(d-c)(d-b)(b+c).
```

The three gcds are the gcds of these three linear factors with $`r`$. Hence $`r\mid 3g_1g_2g_3`$ by taking valuations, and

```math
v_1v_2v_3\le \frac{3(b-a)(c-a)(b+c)}{r}\ll X^2.
```

Choose an absolute constant $`C`$ large enough. At least one row satisfies $`v_i\le V_i`$, where

```math
V_1=C X^{2/3}\lambda^{-1/3},\qquad
V_2=V_3=C X^{2/3}\lambda^{1/6}.
```

The product is $`C^3 X^2`$. The first row permits a higher cutoff because it occupies a narrower range of slopes.

## 2. Counting a fibre

In each row the identity becomes $`L(L^2+3M^2)=R(R^2+3N^2)`$. Thus

```math
3uM^2-3vN^2-(v^3-u^3)g^2=0.
```

For fixed row and slope the triple $`(M,N,g)`$ recovers the four roots by taking half-sums and half-differences. Its gcd divides two, since it divides twice each root. We may therefore count primitive triples and their doubles in the box with side bounds $`4X,4X,4X/v`$.

The determinant in absolute value is $`\Delta=9uv(v^3-u^3)`$. The gcd of the two-by-two minors is $`3\gcd(3uv,v^3-u^3)\le 9`$ by coprimality. [Browning and Heath-Brown, Corollary 2](https://arxiv.org/pdf/math/0404456#page=4) bounds the count by a constant times

```math
\tau(\Delta)
\left(1+\frac{X}{(uv^4(v-u))^{1/3}}\right),
```

where $`\tau`$ is the ordinary divisor function. Here $`v^3-u^3\ge v^2(v-u)`$.

## 3. Summing the constant term

We use [de la Bretèche and Browning, Corollary 1 and (1.5)](https://arxiv.org/pdf/math/0604119#page=2). For the two fixed forms

```math
F(s,t)=st(t^3-s^3),\qquad H(s,t)=F(t-s,t)
```

and $`1\le U\le V`$ their result gives, for $`J=F,H`$,

```math
\sum_{\substack{1\le s\le U,\ 1\le t\le V\\ J(s,t)\ne0}}
 \tau(|J(s,t)|)
 \ll UV(\log(2V))^4+ V^{1+1/20}.
```

Here are the hypotheses and the logarithmic exponent. Both forms are primitive, split into distinct linear factors over the complex numbers and contain both coordinate factors once. The unimodular substitution preserves the number of projective roots modulo each prime. The function $`\tau`$ is submultiplicative, $`\tau(p^e)\le 2^e`$, and $`\tau(n)\ll_\epsilon n^\epsilon`$. For $`p\gt5`$ the two coordinate factors contribute two roots and the residual cubic contributes $`\gcd(3,p-1)`$ roots. Thus the Euler product in (1.5) is bounded by a constant times

```math
\exp\left(\sum_{5\lt p\le V}
 \frac{3+2\,\mathbf{1}_{p\equiv1\bmod3}}{p}\right)
 \ll (\log(2V))^4
```

by Mertens' theorem for the two reduced classes modulo three.

Since $`\tau(9m)\le 3\tau(m)`$, we can use $`F`$ with $`s=u`$ in row 1 and $`H`$ with $`s=v-u`$ in rows 2 and 3, always taking $`t=v`$. The respective bounds for $`U`$ are $`O(\lambda^2 V_1)`$ and $`O(\lambda V_i)`$, capped at $`V_i`$. If a bound is below one there is nothing to count. The areas are

```math
\lambda^2 V_1^2 = \lambda V_2^2 = C^2 Y^{4/3}.
```

Also $`V_i\ll X^{7/9}\le Y^{7/6}`$, so $`V_i^{1+1/20}\ll Y^{4/3}`$. This proves the required estimate for the constant term.

## 4. Summing the volume term and restoring scale

For fixed $`v`$, summing $`[u(v-u)]^{-1/3}`$ over $`1\le u\lt v`$ with either $`u\le K\lambda v`$ or $`v-u\le K\lambda v`$ gives $`O_K(\lambda^{2/3}v^{1/3})`$. For $`K\lambda\le1/2`$ this follows by summing $`u^{-1/3}`$ at the relevant end. Otherwise split the full range at its midpoint. These ranges include all our slopes, with fixed $`K`$.

As $`\Delta\ll X^5`$, we have $`\tau(\Delta)\ll X^{1/24}`$. The sum of the volume terms is therefore

```math
\ll X^{1+1/24}\lambda^{2/3}
 \sum_{v\ll X}\frac1v
 \ll Y^{4/3}.
```

Indeed, after division by $`Y^{4/3}`$ the power of $`X`$ is at most $`-1/3+1/24+2/9\lt0`$.

Finally divide a general solution by its common gcd $`m`$. The same bound applies with scales $`X/m,Y/m`$ and the series $`\sum_{m\ge1}m^{-4/3}`$ converges. This completes the proof.
