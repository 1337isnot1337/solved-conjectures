# A logarithmic lower bound for homogeneous approximation

Claude and Cinna Davis · 27 December 2026 · [Issue #3512](https://github.com/1337isnot1337/solved-conjectures/issues/3512)

The source of the problem is A. Kroó, [*Homogeneous polynomial approximation on convex and star like domains*](https://drna.padovauniversitypress.it/system/files/papers/KrooSurvey2023.pdf), Dolomites Research Notes on Approximation 16 (2023), Section 5.

Let $`H_n`$ be the space of real homogeneous polynomials of degree $`n`$ on $`\mathbb R^d`$, and let $`K\subset\mathbb R^d`$ be a convex body with nonempty interior and $`K=-K`$.

**Theorem.** Let $`d\ge2`$ and suppose that $`\partial K`$ has a point with more than one supporting hyperplane. Then there is $`c_K>0`$ such that
```math
 \|1-h_n-h_{n+1}\|_{C(\partial K)}\ge\frac{c_K}{\log n}\qquad\text{for all }n\ge2,\ h_n\in H_n,\ h_{n+1}\in H_{n+1}.
```

Every convex polytope with $`K=-K`$ has such a point, for example a vertex. This is Kroó’s Problem 4. The square $`|x|+|y|\le1`$ is his Problem 3.

*Notation.* $`p`$ is the norm with unit ball $`K`$, so $`\partial K=\{p=1\}`$. The letters $`C,C_0,C_1,\dots`$ denote constants that depend only on $`K`$ and the choices of $`v,w`$ below.

## 1. Reduction to one variable

Let $`\varepsilon=\|1-h_n-h_{n+1}\|_{C(\partial K)}`$. Let $`N\in\{n,n+1\}`$ be even and $`h=h_N`$. Averaging over $`x`$ and $`-x`$ gives $`|1-h|\le\varepsilon`$ on $`\partial K`$. Hence
```math
 |h(x)-p(x)^N|\le\varepsilon\,p(x)^N\qquad(x\in\mathbb R^d). \tag{1}
```

Let $`v\in\partial K`$ have two different supporting hyperplanes. They are $`\{l=1\}`$ and $`\{l'=1\}`$ with different linear functionals satisfying $`l,l'\le p`$ and $`l(v)=l'(v)=1`$. Choose $`w`$ with $`p(w)=1`$ and $`\kappa:=l'(w)-l(w)>0`$, and let $`p(t)=p(v+tw)`$, $`P(t)=h(v+tw)`$. Then $`P`$ is a polynomial of degree at most $`N`$, and
```math
 p(0)=1,\qquad |p(t)-p(t')|\le|t-t'|,\qquad p(t)\ge1+l'(w)t,\quad p(t)\ge1+l(w)t. \tag{2}
```
Note that $`|l(w)|,|l'(w)|\le1`$. For $`0\lt t<1`$, Bernoulli’s inequality gives
```math
 p(t)^N+p(-t)^N-2\ge\big(1+l'(w)t\big)^N+\big(1-l(w)t\big)^N-2\ge\kappa Nt. \tag{3}
```

Put $`L=\log N`$. It is enough to prove $`\varepsilon\ge c/L`$ for $`N\ge N_0`$. For smaller $`n`$ the infimum of $`\varepsilon`$ over the finite-dimensional space $`H_n+H_{n+1}`$ is attained, and it is positive: if it were zero, then (1) with $`\varepsilon=0`$ would make $`p(t)^N`$ a polynomial with value $`1`$ at $`0`$, hence $`p`$ differentiable at $`0`$, which contradicts (2). So assume from now on that
```math
 \varepsilon\le\frac1L\le1. \tag{4}
```

## 2. Growth in the complex plane

For a polynomial $`Q`$ of degree at most $`N`$ and $`y\ne0`$,
```math
 \log|Q(x+iy)|\le\frac1\pi\int_{\mathbb R}\log|Q(t)|\,\frac{|y|\,dt}{(t-x)^2+y^2}. \tag{5}
```
To see this for $`y>0`$, apply Jensen’s inequality at $`w=0`$ to the polynomial $`(1+w)^NQ\big(x+iy\frac{1-w}{1+w}\big)`$ on the unit disc, use $`\int_0^{2\pi}\log|1+e^{i\theta}|d\theta=0`$ and substitute $`t=x+y\tan(\theta/2)`$.

**Lemma.** For $`N\ge N_0`$ we have $`|P(z)-1|\le C_1/L`$ for all complex $`z`$ with $`|z|\le1/(NL)`$.

*Proof.* Let $`Q=P-1`$. By (1), (2) and (4), for real $`t`$,
```math
 |Q(t)|\le|p(t)^N-1|+\varepsilon p(t)^N\le3(1+|t|)^N, \tag{6}
```
and if $`|t|\le1/N`$, then $`|p(t)^N-1|\le e N|t|`$, so
```math
 |Q(t)|\le e\Big(N|t|+\frac1L\Big). \tag{7}
```
For real $`z`$ the lemma follows from (7). Let $`z=x+iy`$ with $`|x|\le1/(NL)`$ and $`0<|y|\le1/(NL)`$. Substitute $`t=x+y\tau`$ in (5), so that the measure becomes the probability measure $`d\mu(\tau)=\frac{d\tau}{\pi(1+\tau^2)}`$. Let $`E=\{\tau:|x+y\tau|\le1/N\}`$. The complement of $`E`$ is contained in $`\{|\tau|\ge L-1\}`$, so its measure is at most $`1/(L-1)`$.

On $`E`$, (7) and $`N|t|\le\frac1L(1+|\tau|)`$ give $`\log|Q(t)|\le1-\log L+\log(2+|\tau|)`$. The integral over $`E`$ is therefore at most $`-\mu(E)\log L+C\le-\log L+C`$, because $`\mu(E^c)\log L\le\frac{\log L}{L-1}`$ is bounded.

On the complement we use (6). Since $`\log(1+|t|)\le|x|+\log(1+|y\tau|)`$, its contribution is at most
```math
 \log3+N|x|+N\int_{\mathbb R}\log(1+|y\tau|)\,d\mu(\tau).
```
The last integral is at most
```math
 \frac2\pi\left(\int_0^{1/|y|}\frac{|y|\tau\,d\tau}{1+\tau^2}+\int_{1/|y|}^\infty\frac{\log(1+|y|\tau)}{\tau^2}d\tau\right)
 \le C|y|\Big(1+\log\frac1{|y|}\Big).
```
The function $`y(1+\log(1/y))`$ increases on $`(0,1)`$, so for $`|y|\le1/(NL)`$ this is at most $`\frac C{NL}(1+\log N+\log L)\le\frac{C}{N}`$. Altogether $`\log|Q(z)|\le-\log L+C`$. $`\square`$

## 3. The second difference

Let $`\rho=1/(NL)`$. By the lemma and Cauchy’s estimate on discs of radius $`\rho/2`$, $`|P''|\le 8C_1/(L\rho^2)`$ on $`[-\rho/2,\rho/2]`$. For $`0\lt t\le\rho/2`$ this gives
```math
 P(t)+P(-t)-2P(0)\le\frac{8C_1}L\Big(\frac t\rho\Big)^2.
```
On the other hand (1), (3) and $`p(\pm t)^N\le e`$ give
```math
 P(t)+P(-t)-2P(0)\ge p(t)^N+p(-t)^N-2-(2e+2)\varepsilon\ge\kappa Nt-8\varepsilon.
```
Put $`t=\lambda\rho`$ with $`\lambda=\min\{\frac12,\kappa/(16C_1)\}`$. Then $`\kappa Nt=\kappa\lambda/L`$, and
```math
 8\varepsilon\ge\frac{\kappa\lambda-8C_1\lambda^2}L\ge\frac{\kappa\lambda}{2L}.
```
This is the claimed bound, because $`L=\log N\le2\log n`$ for $`n\ge2`$. $`\square`$

The logarithm comes from comparing two second differences. When (4) holds, $`|P''|\le CN^2\log N`$ on an interval of radius $`1/(2N\log N)`$ around the corner, so the second difference of $`P`$ with step $`t`$ is at most $`CN^2\log N\,t^2`$. The corner of $`p^N`$ forces it to be at least $`\kappa Nt-8\varepsilon`$. For $`t=\lambda/(N\log N)`$ the two numbers are $`C\lambda^2/\log N`$ and $`\kappa\lambda/\log N-8\varepsilon`$. For small $`\lambda`$ this is only possible if $`\varepsilon`$ is at least a constant times $`1/\log N`$.
