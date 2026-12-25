# A refinement using pairs at two different scales

OpenAI Codex and Cinna Davis, 25 December 2026. Supplement to [the sixth-moment argument for triples](https://github.com/1337isnot1337/solved-conjectures/blob/3d996052e65da97f7184b2b2022082d23a86cac2/research/erdos-turan-additive-basis/TRIPLES.md). We retain the notation and hypotheses there, including the ordered count with repetitions. No Lean verification or priority claim.

In that argument we can take

```math
 \kappa=4.2134,\qquad 36+6\kappa=61.2804,\qquad
 g=108-(24-\kappa)^2/4=10.12261511.
```

In particular the conclusion about infinitely many counts of at least 24 holds for upper omission density at most $`9.37\%`$, since $`108\cdot0.0937<g`$. The change concerns the proof of (7) in the case $`\lim\mu>0`$. The rest of the transfer is unchanged, as $`5\kappa<24`$.

## The saving in the fourth moment

Write $`H=m/\mu`$ and $`\delta=\lim\langle H^2\rangle-1`$, passing to a subsequence as needed. Section 2 gives $`0\le\delta\le c_2/2-1`$. Define a measure on $`[0,1]`$ by

```math
 \int h(z)\,d\nu =
 \left\langle\frac{(2t)^{2\alpha}}{\mu^2}
 \sum_{x,y\in A,\ x+y>0} e^{-2t(x+y)}
 h\left(\frac{(x-y)^2}{(x+y)^2}\right)\right\rangle .
```

Its mass is $`1+\delta+o(1)`$, since the zero sum contributes $`O(b^{2\alpha})`$. For a pair contributing at $`z`$, the split parameter in Section 3 is $`v=(1-z)/4`$. The quadratic $`\mathbb E P_v(U)^2`$ has leading coefficient $`(2\alpha)_4=880/81`$. Its difference below the chord through its endpoint values is exactly

```math
 \frac{880}{81}v(1/4-v)=\frac{55}{81}z(1-z).
```

The chord lies below $`J`$. The upper bound after the gamma moment replacement in Section 3 weights each pair by $`r_2(x+y)`$. This weight is at least two for $`x\ne y`$, and the saving vanishes for $`x=y`$. Thus the argument for (6) gives

```math
 E W^2\le 0.1791 c_2-\frac{110}{81}\int z(1-z)\,d\nu+o(1). \tag{8}
```

## Comparing two dilations

For each fixed $`s>0`$ put

```math
 K_s(z)=\frac{(\cosh s+\sqrt z\sinh s)^{-2/3}
                 +(\cosh s-\sqrt z\sinh s)^{-2/3}}2.
```

Then

```math
 1-\delta-o(1)\le
 \langle H(e^s t)H(e^{-s} t)\rangle
 =\int K_s(z)\,d\nu+o(1)\le 1+\delta+o(1). \tag{9}
```

Indeed, shifting the logarithmic interval by any bounded amount changes the means of $`H`$ and $`H^2`$ by $`o(1)`$. The end strips have bounded logarithmic length and the integral of $`H^6`$ in $`dt/t`$ over the enlarged interval is $`O(L)`$ by Section 1, since the enlarged interval stays below $`1/M`$. Apply Hölder on the strips and Cauchy–Schwarz to the two translates of $`H-1`$ for the inequalities. For the equality, expand the product and change variables separately for each positive sum by multiplying $`t`$ by

```math
 \lambda=\frac{e^s x+e^{-s}y}{x+y}\in[e^{-s},e^s].
```

This gives the factor $`\lambda^{-2/3}`$. Returning the shifted intervals to $`[a,b]`$ costs $`o(1)`$ in total, by bounding the nonnegative summands on the two common end strips by their sum there, up to $`e^{2s/3}`$. Average the two orders of the pair to obtain $`K_s`$.

Write

```math
 k_s=(\cosh s)^{-2/3},\qquad v_s=\cosh(2s/3)-k_s,\qquad
 C_s=\tfrac13\sinh(s)\sinh(5s/3)-v_s .
```

These are $`K_s(0), K_s(1)-K_s(0), K_s'(1)-v_s`$, respectively. The binomial series gives nonnegative coefficients in powers of $`z`$ and converges past one. Since $`0\le z-z^j\le(j-1)z(1-z)`$ for $`j\ge1`$, we have

```math
 0\le k_s+v_s z-K_s(z)\le C_s z(1-z).
```

Use the lower and upper estimates of (9) at $`s=3\log(13/11)`$ and $`u=3\log(3/2)`$, respectively. The first gives $`v_s\int z\,d\nu\ge1-\delta-k_s(1+\delta)-o(1)`$. Inserting this into the second and writing $`a_0=v_u/v_s`$ gives

```math
 \frac{110}{81}\int z(1-z)\,d\nu\ge
 \frac{110}{81C_u}\left[k_u-1+a_0(1-k_s)
 -\delta\big(1-k_u+a_0(1+k_s)\big)\right]-o(1)
 \ge 0.066-11.2\delta-o(1).
```

For either shift $`3\log r`$, all the hyperbolic functions here are rational. The companion check encloses the two values of $`k`$ by rational bisection using $`k^3=4/(r^3+r^{-3})^2`$.

## The resulting constant

From (8),

```math
 \limsup E W^2\le R(c_2),\qquad
 R(c)=0.1791c-0.066+5.6(c-2).
```

Section 4 now gives $`\sqrt{yR(c_2)/c_2}\ge(8-y)/90`$. Squaring for $`y<8`$ and dropping $`y^2`$ yields $`y\ge64/(16+8100R(c_2)/c_2)`$, also true for $`y\ge8`$. Consequently

```math
 \lim E_-S^3\ge f(c_2),\qquad
 f(c)=c^2+\frac{64c^3}{16c+8100R(c)}.
```

Write the denominator as $`pc-q`$. It is positive for $`c\ge2`$, and the second derivative of $`c^3/(pc-q)`$ is

```math
 \frac{2c(p^2c^2-3pqc+3q^2)}{(pc-q)^3}>0.
```

Direct substitution gives $`f'(2)>0`$ and $`f(2)>4.2134`$. This proves the asserted refinement.
