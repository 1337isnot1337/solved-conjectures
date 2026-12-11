# The pair-distance distribution alone permits the counting bound in three dimensions

The counting argument for [Erdős 670](https://www.erdosproblems.com/670) gives diameter at least $`\binom n2-1`$. Can one improve the coefficient by considering all limiting distributions of pair distances in fixed dimension, keeping only the density bound forced by separation? Already in dimension three the answer to this relaxation is no.

## What the relaxation keeps

Suppose a sequence of separated sets of orders $`n\to\infty`$ in fixed dimension has diameters $`D_n`$ with $`D_n/n^2\to C\lt\infty`$. Translate a point to zero, scale by $`1/D_n`$ and take a weakly convergent subsequence of the empirical probability measures on the closed unit ball. The limit $`\mu`$ has support of diameter at most one.

For independent samples from $`\mu`$ the distance law is dominated by $`2C`$ times Lebesgue measure on $`[0,1]`$. Indeed the corresponding empirical laws converge weakly, by convergence of the product measures and continuity of distance. An interval of length $`\ell`$ contains at most $`1+D_n\ell`$ normalized distances of distinct unordered pairs. Counting both orders and possible diagonal samples gives the bound $`2(1+D_n\ell)/n^2+1/n`$. Pass first to open intervals in the relative topology and then to arbitrary Borel sets. At $`C=1/2`$ this forces the uniform distribution.

## An exact realization

**Proposition.** There is a probability measure of support diameter one on the sphere of radius $`1/2`$ in $`\mathbb R^3`$ for which two independent samples have distance exactly uniform on $`[0,1]`$.

Use normalized area $`\sigma`$ on the unit two-sphere. The Poisson kernel for the unit ball, with respect to this area, is

```math
 K_r(u,v)=\frac{1-r^2}{(1-2r\,u\cdot v+r^2)^{3/2}},\qquad 0\le r\lt1.
```

Its integral in either variable is one. It satisfies

```math
 \int K_r(u,w)K_s(w,v)\,d\sigma(w)=K_{rs}(u,v).
```

Indeed $`z\mapsto (1-|z|^2)/|z-v|^3`$ is harmonic in the open unit ball. Apply the Poisson integral formula to the continuous harmonic function obtained by substituting $`sz`$ for $`z`$ and evaluate at $`ru`$.

Fix a pole $`w`$. Draw $`T\gt0`$ with density $`e^{-t}/\sqrt{\pi t}`$, put $`r=e^{-2T}`$ and choose $`U`$ with conditional density $`K_r(w,u)`$ against $`\sigma`$. Our probability is the law of $`U/2`$. Its support is the entire sphere because every conditional density is positive.

Draw a second sample independently using $`S`$ and $`V`$ with the same fixed pole. The distance law is unchanged if we now average over a common uniformly random pole, by rotational invariance. This averaging is applied **after** defining the independent samples at a fixed pole. Conditional on $`T,S`$, the averaged pair has density $`K_{\exp(-2(T+S))}(u,v)`$ against $`\sigma\times\sigma`$ by the integral identity.

The sum $`T+S`$ has density $`e^{-t}`$ on $`t\gt0`$ since $`\int_0^t [x(t-x)]^{-1/2}\,dx=\pi`$. Hence $`q=\exp(-2(T+S))`$ has density $`1/(2\sqrt q)`$ on $`(0,1)`$. At $`z=u\cdot v\lt1`$ the averaged density becomes

```math
\begin{aligned}
 \int_0^1\frac{1-q^2}{2\sqrt q\,(1-2qz+q^2)^{3/2}}\,dq
 &=\left[\frac{\sqrt q}{\sqrt{1-2qz+q^2}}\right]_0^1
 \\ &=\frac{1}{\sqrt{2-2z}}.
\end{aligned}
```

Under $`\sigma\times\sigma`$ the dot product is uniform on $`[-1,1]`$, so the distance $`D=|U-V|/2=\sqrt{(1-z)/2}`$ has density $`2D`$ on $`[0,1]`$. The displayed factor is $`1/(2D)`$. This proves the proposition.

The same relaxation therefore achieves $`1/2`$ in four dimensions by isometric inclusion. For contrast, on a line the relaxation forces $`C\ge1`$. To see this, convolve $`\mu`$ with the uniform probability on $`[0,h]`$. The squared integral of the resulting density is

```math
 \iint\frac{(h-|x-y|)_+}{h^2}\,d\mu(x)\,d\mu(y)\le C
```

by the distance-law bound. Its support has length at most $`1+h`$, so Cauchy–Schwarz gives $`C\ge 1/(1+h)`$ for all $`h\in(0,1]`$. The uniform probability on the unit interval gives the bound $`C=1`$.

This construction gives no control of the smallest gap among the distances of a finite sample. It rules out deriving a better constant in dimension at least three from the stated relaxation by itself.
