# A fixed diagram below the longest row

Use the notation of [the theorem](PROOF.md), with $`\nu`$ fixed of size $`m\ge5`$, $`L\to\infty`$, $`k\to\infty`$ and $`k\le D/2`$. Put

```math
 B(q)=\frac1{\prod_{h\in\nu}(1-q^h)},\qquad
 A=\frac1{\prod_{h\in\nu}h}.
```

We need accurate first and second differences of its coefficients. Take $`d=0,1,2`$. Then as $`a\to\infty`$,

```math
 [q^a](1-q)^d B(q)
 = A\,\frac{a^{m-d-1}}{(m-d-1)!}+o(a^{m-d-1}).
 \tag{4}
```

Indeed the pole at one has order $`m-d`$ with leading term $`A(1-q)^{d-m}`$. Any root of unity of order $`e\ge2`$ occurs in at most $`\lfloor m/e\rfloor`$ factors in the denominator. This follows at once from the polynomial hook formula for $`\nu`$, whose numerator has exactly that order of vanishing. Since $`\lfloor m/2\rfloor\lt m-2`$, partial fractions prove (4).

## Sublinear indices

If $`k/L\to0`$, (1) shows that $`F`$ agrees with $`B`$ through degree $`k+1`$. Set $`a=f_k`$, $`b=f_k-f_{k-1}`$, $`c=f_{k+1}-f_k`$. Then $`a^2-f_{k-1}f_{k+1}=bc-a(c-b)`$. Dividing by $`A^2 k^{2m-4}`$ and using (4), the limit is

```math
 \frac{1}{((m-2)!)^2}-\frac{1}{(m-1)!(m-3)!}\gt0 .
```

## Indices proportional to the longest row

Otherwise pass to a subsequence with $`k/L\to x\in(0,m/2]`$, since $`D=mL+O_\nu(1)`$. Let $`g_m`$ be the density of a sum of $`m`$ independent uniforms on $`[0,1]`$. Inclusion-exclusion on the simplex clipped by that cube, followed by differentiation, gives

```math
 g_m^{(d)}(x)=\frac1{(m-1-d)!}
 \sum_{j=0}^m (-1)^j\binom mj (x-j)_+^{m-1-d}
 \qquad(0\le d\le2),
```

where $`u_+=\max(u,0)`$. Every size-$`j`$ subset of $`S`$ sums to $`jL+O_\nu(1)`$. Expanding the numerator in (1) and using (4) gives

```math
 \frac{[q^{k+\ell}](1-q)^d F(q)}{A L^{m-1-d}}
 \longrightarrow g_m^{(d)}(x)\qquad(\ell=0,1).
```

At knots $`x=j`$ the affected arguments in (4) are $`o(L)`$, contributing zero in the limit by the corresponding polynomial growth bound. Negative arguments always give zero. Thus the same determinant divided by $`A^2L^{2m-4}`$ tends to $`(g'_m(x))^2-g_m(x)g''_m(x)`$.

## Strict differential inequality

For completeness this limit is strictly positive throughout $`(0,m)`$. The triangular density $`g_2`$ has strictly decreasing logarithmic derivative off the knot, with a downward jump there. Suppose $`g=g_{s-1}`$ has this property, with $`s\ge3`$, and extend it by zero. Then

```math
 g_s(y)=\int_{y-1}^y g(z)\,dz,\qquad
 g_s'(y)=g(y)-g(y-1).
```

The number $`b=g_s'(y)/g_s(y)`$ is the average of $`g'/g`$ with weight $`g`$ on the intersection of that interval with $`(0,s-1)`$. At each positive endpoint value of $`g`$, the logarithmic derivative, where defined, is strictly smaller than $`b`$ on the right and strictly larger on the left. At a point outside the support $`g=g'=0`$. At least one endpoint value is positive. Hence $`g_s''(y)=g'(y)-g'(y-1)\lt b g_s'(y)`$ whenever the indicated derivatives exist. For $`s=3`$ this proves strict decrease of the continuous logarithmic derivative across all pieces. For $`s\ge4`$ the endpoint derivatives exist everywhere, including at the ends of the support of $`g`$. Induction proves the inequality at every required point.

Both limits therefore contradict a failure of strict log-concavity.
