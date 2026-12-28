# Paths of finite length that end at a non-peak point

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Let $`K\subset\mathbb C`$ be compact, and let $`R(K)`$ be the algebra of all uniform limits on $`K`$ of rational functions with poles outside $`K`$. A point $`x_0\in K`$ is a *peak point* for $`R(K)`$ if there is $`f\in R(K)`$ with $`f(x_0)=1`$ and $`|f|\lt1`$ on $`K\setminus\{x_0\}`$. B. Øksendal asked whether for each non-peak point $`x_0`$ there is a continuous curve in $`K`$ that terminates at $`x_0`$ ([Problem 7.47 of Hayman and Lingham](https://arxiv.org/pdf/1809.07200v2#page=175)). We show that the answer is yes and that the curve can have finite length.

A probability measure $`\mu`$ on $`K`$ *represents* $`x_0`$ if $`\int f\,d\mu=f(x_0)`$ for all $`f\in R(K)`$. A point $`x_0`$ is a peak point if and only if the unit mass $`\delta_{x_0}`$ is the only probability measure on $`K`$ that represents it ([G, Chapter II]). So for a non-peak point there is a representing measure $`\mu\ne\delta_{x_0}`$. If $`c=\mu(\{x_0\})`$, then $`c\lt1`$, and $`(\mu-c\,\delta_{x_0})/(1-c)`$ is a representing measure without mass at $`x_0`$.

By a *path* we mean a Lipschitz map $`\gamma:[0,1]\to\mathbb C`$. For a Borel set $`A`$ let

```math
\ell(\gamma\cap A)=\int_0^11_A(\gamma(s))\,|\gamma'(s)|\,ds
```

be the length of $`\gamma`$ in $`A`$, and let $`\ell(\gamma)=\ell(\gamma\cap\mathbb C)`$. We write $`dA`$ for the area and $`|K|`$ for the area of $`K`$.

**Theorem 1.** Let $`K\subset\mathbb C`$ be compact, let $`x_0\in K`$ be a non-peak point for $`R(K)`$, and let $`\mu`$ be a probability measure on $`K`$ that represents $`x_0`$ and has $`\mu(\{x_0\})=0`$. There is a random path $`\gamma`$ with values in $`K`$ and $`\gamma(0)=x_0`$, whose end $`\gamma(1)`$ has the law $`\mu`$, such that

```math
\mathbf E\,\ell(\gamma)\le2\sqrt{|K|/\pi}.
```

In particular $`\mu`$-almost every point of $`K`$ is joined to $`x_0`$ by a path of finite length in $`K`$. Such a path is not constant because $`\mu(\{x_0\})=0`$, and it contains a simple arc with the same ends. Run backwards, it is a curve in $`K`$ that terminates at $`x_0`$, as asked.

The *Gleason parts* of $`R(K)`$ are the classes of the equivalence relation

```math
x\sim y\iff\sup\{|f(x)-f(y)|:f\in R(K),\ |f|\le1\text{ on }K\}\lt2
```

on $`K`$. Wilken showed that the closure of a part is connected [W, Corollary 3.4]. Theorem 1 gives more.

**Theorem 2.** Let $`P`$ be a Gleason part of $`R(K)`$ and $`x_0,y_0\in P`$. There is a path $`\gamma`$ of finite length in $`K`$ from $`x_0`$ to $`y_0`$ with $`\ell(\gamma\setminus P)=0`$. In particular $`\gamma`$ lies in $`K\cap\overline P`$.

**Relation to earlier work.** The proof turns the Cauchy transform of $`\delta_{x_0}-\mu`$ into a vector field on $`K`$ with divergence $`\delta_{x_0}-\mu`$. A theorem of Smirnov decomposes such fields into curves [S], and Theorem 1 can be deduced from it. We give a short direct proof with the flow of Dacorogna and Moser [DM]. Havin and Smirnov used the decomposition for approximation by gradients and by jets [HS]. Their theorem on jets implies that $`R(K)=C(K)`$ if every path of finite length in $`K`$ is constant. This also follows from Theorem 1, because $`R(K)=C(K)`$ if every point of $`K`$ is a peak point (Bishop's peak point criterion, see [G]).

## 1. A vector field on $`K`$

Let $`x_0`$ and $`\mu`$ be as in Theorem 1. The integral $`\int|\zeta-z|^{-1}d\mu(\zeta)`$ is finite for almost every $`z`$ with respect to the area. For all such $`z\ne x_0`$ let

```math
h(z)=\frac1\pi\Bigl(\int_K\frac{d\mu(\zeta)}{\zeta-z}-\frac1{x_0-z}\Bigr), \tag{1}
```

and let $`h(z)=0`$ for all other $`z`$. If $`z\notin K`$, then $`\zeta\mapsto1/(\zeta-z)`$ is in $`R(K)`$, and so $`h(z)=0`$. Hence $`h=0`$ outside $`K`$.

For every $`\zeta`$ the integral $`\int_K|\zeta-z|^{-1}dA(z)`$ is at most the same integral over the disc with centre $`\zeta`$ and area $`|K|`$, which is $`2\pi\sqrt{|K|/\pi}`$. By Fubini's theorem

```math
\int_{\mathbb C}|h|\,dA\le4\sqrt{|K|/\pi}. \tag{2}
```

The function $`1/(\pi z)`$ is a fundamental solution of $`\partial/\partial\bar z`$, and $`h`$ is its convolution with $`\delta_{x_0}-\mu`$. So $`\partial h/\partial\bar z=\delta_{x_0}-\mu`$ in the sense of distributions. Write $`h=h_1+ih_2`$ with real $`h_1,h_2`$, and let

```math
X=\tfrac12(h_1,-h_2).
```

The real part of the equation $`\frac12(\partial_x+i\partial_y)(h_1+ih_2)=\delta_{x_0}-\mu`$ is

```math
\mathrm{div}\,X=\delta_{x_0}-\mu. \tag{3}
```

We have $`|X|=\frac12|h|`$. So $`X`$ is integrable, it vanishes outside $`K`$, and $`\int|X|\,dA\le2\sqrt{|K|/\pi}`$.

## 2. Transport along the field

We prove the following statement, which contains Theorem 1.

**Proposition 3.** Let $`x_0\in K`$, let $`\mu`$ be a probability measure on $`K`$, and let $`X`$ be an integrable vector field in the plane that vanishes outside $`K`$ and satisfies (3). There is a random path $`\gamma`$ with values in $`K`$ and $`\gamma(0)=x_0`$ whose end has the law $`\mu`$, such that for every Borel set $`A\subset\mathbb C`$

```math
\mathbf E\,\ell(\gamma\cap A)\le\int_A|X|\,dA. \tag{4}
```

*Proof.* Let $`B`$ be an open disc that contains all points at a distance of at most $`1`$ from $`K`$. Let $`\varphi_\varepsilon`$, for $`0\lt\varepsilon\lt1`$, be smooth non-negative functions with integral $`1`$ and support in $`\{|z|\le\varepsilon\}`$. Let

```math
X_\varepsilon=X*\varphi_\varepsilon,\qquad f_0=\delta_{x_0}*\varphi_\varepsilon,\qquad f_1=\mu*\varphi_\varepsilon .
```

These are smooth and have compact support in $`B`$. By (3), $`\mathrm{div}\,X_\varepsilon=f_0-f_1`$. For $`0\le t\le1`$ let

```math
\rho_t=(1-t)f_0+t\,f_1+\varepsilon,\qquad v_t=X_\varepsilon/\rho_t .
```

As $`\rho_t\ge\varepsilon`$, the field $`v_t(z)`$ is smooth in $`(t,z)`$, and it has compact support in $`B`$. Let $`\Phi_t`$ be its flow, that is, $`\frac d{dt}\Phi_t=v_t(\Phi_t)`$ and $`\Phi_0(z)=z`$. It consists of diffeomorphisms of $`B`$. Since

```math
\partial_t\rho_t+\mathrm{div}(\rho_tv_t)=f_1-f_0+\mathrm{div}\,X_\varepsilon=0,
```

the map $`\Phi_t`$ sends the measure $`\rho_0\,dA`$ on $`B`$ to $`\rho_t\,dA`$. The total mass of these measures is $`m=1+\varepsilon|B|`$.

Let $`Y`$ be a random point in $`B`$ with the density $`\rho_0/m`$, and let $`\gamma_\varepsilon`$ be the path $`t\mapsto\Phi_t(Y)`$, parametrised again by $`[0,1]`$ with constant speed. The length in a Borel set does not depend on the parametrisation. So for every Borel set $`A`$

```math
\mathbf E\,\ell(\gamma_\varepsilon\cap A)=\int_0^1\mathbf E\bigl[1_A|v_t|(\Phi_t(Y))\bigr]dt=\frac1m\int_0^1\int_A|v_t|\,\rho_t\,dA\,dt\le\int_A|X_\varepsilon|\,dA. \tag{5}
```

*The limit.* Let $`\varepsilon\to0`$ along a sequence. By (5) the mean of $`\ell(\gamma_\varepsilon)`$ is at most $`\int|X|\,dA`$. Paths in $`\overline B`$ with a constant speed of at most $`L`$ form a relatively compact set in $`C([0,1],\mathbb C)`$. So the laws of $`(\gamma_\varepsilon,\ell(\gamma_\varepsilon))`$ are tight. After passing to a subsequence we may assume, by Skorokhod's theorem, that these variables are defined on the probability space $`[0,1]`$ with Lebesgue measure and that almost surely $`\gamma_\varepsilon\to\gamma`$ uniformly and $`\ell(\gamma_\varepsilon)`$ converges to a finite limit. Then $`\gamma`$ is almost surely Lipschitz.

The start of $`\gamma_\varepsilon`$ has the density $`(f_0+\varepsilon)/m`$ on $`B`$, and its end has the density $`(f_1+\varepsilon)/m`$. These laws converge weakly to $`\delta_{x_0}`$ and to $`\mu`$. So $`\gamma(0)=x_0`$ almost surely, and $`\gamma(1)`$ has the law $`\mu`$.

*The bound (4).* Let $`O`$ be an open set. We claim that almost surely

```math
\ell(\gamma\cap O)\le\liminf_{\varepsilon\to0}\ell(\gamma_\varepsilon\cap O). \tag{6}
```

Let $`\sigma`$ be a continuous function with $`0\le\sigma\le1_O`$. Almost surely the functions $`\gamma_\varepsilon'`$ are bounded by a common constant and converge weakly to $`\gamma'`$ in $`L^2([0,1])`$, and $`\sigma(\gamma_\varepsilon)\to\sigma(\gamma)`$ uniformly. So $`\sigma(\gamma_\varepsilon)\gamma_\varepsilon'`$ converges weakly to $`\sigma(\gamma)\gamma'`$, and

```math
\int_0^1\sigma(\gamma)|\gamma'|\,ds\le\liminf_{\varepsilon\to0}\int_0^1\sigma(\gamma_\varepsilon)|\gamma_\varepsilon'|\,ds\le\liminf_{\varepsilon\to0}\ell(\gamma_\varepsilon\cap O).
```

If $`\sigma`$ runs through a sequence that increases to $`1_O`$, we get (6). Now (5), (6) and Fatou's lemma give $`\mathbf E\,\ell(\gamma\cap O)\le\liminf\int_O|X_\varepsilon|\,dA=\int_O|X|\,dA`$, because $`X_\varepsilon\to X`$ in $`L^1`$. For a Borel set $`A`$ and $`\eta\gt0`$ there is an open set $`O\supset A`$ with $`\int_O|X|\,dA\le\int_A|X|\,dA+\eta`$, since $`|X|\,dA`$ is a finite Borel measure. This proves (4).

*The path stays in $`K`$.* By (4) with $`A=\mathbb C\setminus K`$, almost surely $`\ell(\gamma\setminus K)=0`$. We fix such an outcome with $`\gamma(0)=x_0`$. Suppose that $`\gamma(b)\notin K`$. Let $`a`$ be the last parameter before $`b`$ with $`\gamma(a)\in K`$. It exists because $`x_0\in K`$ and $`K`$ is closed. The path is outside $`K`$ for all parameters in $`(a,b]`$, so its length outside $`K`$ is at least $`|\gamma(b)-\gamma(a)|\gt0`$. This is a contradiction. If we change $`\gamma`$ on a set of probability $`0`$, all statements hold for all outcomes. $`\square`$

The field $`X`$ of Section 1 satisfies the assumptions of the proposition, and (4) with $`A=\mathbb C`$ gives the bound in Theorem 1.

*The set of ends.* Let $`S`$ be any set of points of $`K`$ that contains $`\gamma(1)`$ almost surely. The path $`\gamma`$ is defined on the probability space $`[0,1]`$ with Lebesgue measure. So by Lusin's theorem there are compact sets of outcomes with probabilities tending to $`1`$ on which $`\gamma(1)`$ is a continuous function with values in $`S`$. So $`S`$ contains a Borel set of full $`\mu`$-measure. This gives the statement on $`\mu`$-almost every point after Theorem 1. $`\blacksquare`$

## 3. Gleason parts

**Lemma 4.** Let $`x_0`$, $`\mu`$ and $`h`$ be as in Section 1. If $`h(z)\ne0`$, then $`z`$ is in the Gleason part of $`x_0`$.

*Proof.* We have $`z\in K\setminus\{x_0\}`$ and $`\int|\zeta-z|^{-1}d\mu(\zeta)\lt\infty`$. In particular $`\mu(\{z\})=0`$. Let $`\lambda=\frac12(\mu+\delta_{x_0})`$. It represents $`x_0`$. The complex measure

```math
d\nu(\zeta)=\frac1{\pi h(z)}\,\frac{d\mu(\zeta)-d\delta_{x_0}(\zeta)}{\zeta-z}
```

is finite and absolutely continuous with respect to $`\lambda`$. If $`f`$ is a rational function with poles outside $`K`$, then so is $`(f(\zeta)-f(z))/(\zeta-z)`$. Its integral with respect to $`\mu-\delta_{x_0}`$ is $`0`$, and so $`\int f\,d\nu=f(z)\int d\nu=f(z)`$. By uniform approximation this holds for all $`f\in R(K)`$.

Suppose that $`z`$ and $`x_0`$ are in different parts. After multiplication by constants of modulus $`1`$ there are $`f_n\in R(K)`$ with $`|f_n|\le1`$, $`f_n(x_0)\to-1`$ and $`f_n(z)\to1`$. From $`\int f_n\,d\lambda\to-1`$ and $`|f_n|\le1`$ it follows that $`f_n\to-1`$ in $`L^2(\lambda)`$. After passing to a subsequence $`f_n\to-1`$ almost everywhere for $`\lambda`$ and hence for $`|\nu|`$. By dominated convergence $`f_n(z)=\int f_n\,d\nu\to-\int d\nu=-1`$. This is a contradiction. $`\square`$

*Proof of Theorem 2.* Let $`x_0\ne y_0`$. For $`x\in P`$ let $`S(x)`$ be the set of all ends of paths $`\alpha`$ in $`K`$ with $`\alpha(0)=x`$ and $`\ell(\alpha\setminus P)=0`$. It contains $`x`$.

Let $`\mu`$ be any probability measure that represents a point $`x\in P`$. We claim that $`S(x)`$ contains a Borel set of full $`\mu`$-measure. This is clear for $`\mu=\delta_x`$. Otherwise we remove the mass at $`x`$ and multiply by a constant, as at the beginning. So we may assume that $`\mu(\{x\})=0`$. Then $`x`$ is not a peak point. Take the path $`\gamma`$ of Theorem 1 for $`x`$ and $`\mu`$. By Lemma 4 the function $`h`$ vanishes outside $`P`$. The set $`A=\{h=0\}`$ is a Borel set, and (4) gives $`\mathbf E\,\ell(\gamma\cap A)=0`$. So almost surely $`\ell(\gamma\setminus P)=0`$ and $`\gamma(1)\in S(x)`$. The claim follows from the remark on the set of ends.

By a theorem of Bishop ([G, Chapter VI]) two points of the same part have representing measures $`\mu_{x_0}`$ and $`\mu_{y_0}`$ that are absolutely continuous with respect to each other. So $`S(x_0)`$ and $`S(y_0)`$ both contain Borel sets of full measure for $`\mu_{x_0}`$, and they have a common point. The two paths to this point together give $`\gamma`$.

Finally, $`\gamma`$ lies in $`\overline P`$. If some $`\gamma(s)`$ were outside $`\overline P`$, then $`\gamma`$ would have a positive length outside $`\overline P`$, because it starts at $`x_0\in P`$. This contradicts $`\ell(\gamma\setminus P)=0`$. $`\blacksquare`$

(The set $`P`$ is a Borel set, so $`\ell(\gamma\setminus P)`$ is defined. Indeed, $`P`$ is the union over $`n`$ of the closed sets of all $`y\in K`$ with $`|f(x_0)-f(y)|\le2-1/n`$ for all $`f\in R(K)`$ with $`|f|\le1`$.)

## References

* [DM] B. Dacorogna and J. Moser, [On a partial differential equation involving the Jacobian determinant](https://doi.org/10.1016/S0294-1449%2816%2930307-9), Ann. Inst. H. Poincaré C Anal. Non Linéaire 7 (1990), 1–26.
* [G] T. W. Gamelin, *Uniform Algebras*, Prentice-Hall, 1969.
* [HS] S. K. Smirnov and V. P. Havin, [Approximation and extension problems for some classes of vector fields](https://www.mathnet.ru/eng/aa1002), Algebra i Analiz 10 (1998), no. 3, 133–162 (in Russian).
* [S] S. K. Smirnov, Decomposition of solenoidal vector charges into elementary solenoids, and the structure of normal one-dimensional flows, Algebra i Analiz 5 (1993), no. 4, 206–238 (in Russian).
* [W] D. R. Wilken, The support of representing measures for $`R(X)`$, [Pacific J. Math. 26 (1968), 621–626](https://doi.org/10.2140/pjm.1968.26.621).
