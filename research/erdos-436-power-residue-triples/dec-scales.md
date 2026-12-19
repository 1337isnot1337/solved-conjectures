# Ordinary averages on almost all scales

This is a consequence of the [finite-distance criterion](dec-entropy.md) and Tao and Teräväinen, [*The structure of correlations of multiplicative functions at almost all scales, with applications to the Chowla and Elliott conjectures*](https://arxiv.org/pdf/1809.02518v2), Theorem 1.7 (TT here). In their Corollary 1.8 weak pretence of the product to a fixed twisted character is an obstruction. We show that the smaller class of products at **finite distance** to such a twist suffices.

**Theorem.** Let $`u_1,\ldots,u_r`$ be fixed multiplicative functions of modulus at most one, and write $`G=\prod_i u_i`$. Suppose for every Dirichlet character $`\chi`$ and each fixed $`t\in\mathbb R`$,
```math
\sum_p\frac{1-\mathop{\mathrm{Re}}(G(p)\overline{\chi(p)}p^{-\mathrm it})}{p}=\infty. \tag{1}
```
For every choice of integer shifts $`h_i`$, put $`b_a(n)=\prod_i u_i(n+ah_i)`$, with zero extension of inputs on the nonpositive integers, and
```math
A_a(x)=\frac1x\sum_{1\le n\le x} b_a(n)\qquad(x>0).
```
Then
```math
\lim_{\omega\to\infty}\ \sup_{X\ge\omega}
\mathbb E^{\log}_{X/\omega\le m\le X}|A_1(m)|=0. \tag{2}
```
Thus for each positive threshold the exceptional scales have logarithmic Banach density zero. One can also remove a single set of logarithmic density zero to obtain convergence to zero for all fixed shift tuples simultaneously.

## Proof

**Twisted logarithmic cancellation.** For every fixed $`t`$ and $`a\in\mathbb Z`$,
```math
\mathbb E^{\log}_{Y/D\le n\le Y} b_a(n)n^{-\mathrm it}\to0
\qquad(Y\ge D,\ D\to\infty). \tag{3}
```
Indeed replace $`u_1(n)`$ by $`u_1(n)n^{-\mathrm it}`$ in the logarithmic criterion and use (1). Changing the twist from $`n+ah_1`$ to $`n`$ at the nonzero terms costs a vanishing error, since for large $`n`$ the difference is $`O_{a,h_1,t}(1/n)`$.

**Limits of rescaled averages.** Consider any sequence $`Y_j\to\infty`$ for which
```math
f_d(a)=\lim_j A_a(Y_j/d)
```
exists for all positive integers $`d`$ and integers $`a`$. By TT Theorem 1.7, for each $`a`$ either the double-logarithmic mean of $`|f_d(a)|`$ is zero in the limit, or there is a fixed $`t\in\mathbb R`$ and a constant $`c_a`$ such that
```math
\lim_{D\to\infty}\mathbb E^{\log\log}_{d\le D}|f_d(a)-c_a d^{-\mathrm it}|=0. \tag{4}
```
The double-logarithmic mean uses weights $`1/(d\log(1+d))`$ divided by their sum. To apply TT take a generalized limit along the sequence, rounding $`Y_j`$ to integers if necessary. For each fixed $`d`$, replacing the normalization $`\lfloor Y_j/d\rfloor`$ by $`Y_j/d`$ has vanishing cost. TT also defines values for real $`d`$, of which we need only the integer ones.

We show that $`c_a=0`$ in (4). For each integer $`D\ge2`$ and $`Y\ge D^2`$,
```math
\begin{aligned}
\sum_{d\le D}d^{\mathrm it-1}A_a(Y/d)
&=\int_1^D v^{\mathrm it-1} A_a(Y/v)\,dv+O_t(1)
\\ &=\frac{Y^{\mathrm it}}{1+\mathrm it}
  \sum_{Y/D\lt n\le Y} b_a(n)n^{-1-\mathrm it}+O_t(1).
\end{aligned} \tag{5}
```
On $`[d,d+1]`$ the variation from the left endpoint in the integrand is $`O_t(1/d^2+1/Y)`$, using the trivial bound for a difference of partial sums. This proves the first estimate. For the second, integrate $`v^{\mathrm it}/Y`$ for each $`n\le Y`$ up to $`\min(D,Y/n)`$. The lower endpoints and the terms with $`n\le Y/D`$ contribute $`O(1)`$.

For each $`D`$ choose $`j=j(D)`$ sufficiently large that $`Y_j\ge D^2`$ and the first $`D`$ coordinates at $`a`$ are within $`1/D`$ of their limits. Divide (5) by the harmonic sum to $`D`$ and use (3). This gives $`\mathbb E^{\log}_{d\le D}d^{\mathrm it}f_d(a)\to0`$. Partial summation with the decreasing extra weight $`1/\log(1+d)`$ gives the same limit for the double-logarithmic means. But by (4) this last limit is $`c_a`$. Therefore for **every** such limiting array
```math
\lim_{D\to\infty}\mathbb E^{\log\log}_{d\le D}|f_d(1)|=0. \tag{6}
```

**Returning to scales.** If (2) fails, take intervals $`[X_j/\omega_j,X_j]`$ with $`\omega_j\to\infty`$ and the logarithmic mean of $`|A_1(m)|`$ bounded below by some $`\eta>0`$. Sample the integer $`m`$ with logarithmic weights and form the random array $`(A_a(m/d))_{a,d}`$. By compactness of the countable product of closed unit disks, pass to a weak limit $`\nu`$ of the laws. It is supported on subsequential limiting arrays of the type above. Indeed for every fixed $`B`$ the probability of $`m<B`$ tends to zero, so the limit gives full mass to the closure of the arrays with $`m\ge B`$. Intersect these closed sets over integer $`B`$ and use metrizability.

For each fixed positive integer $`d`$,
```math
\int |f_d(1)|\,d\nu=\int |f_1(1)|\,d\nu\ge\eta .
```
To see the equality, the logarithmic sum of $`|A_1(m/d)|`$ can be grouped by $`s=\lfloor m/d\rfloor`$. For $`s\ge1`$ each full group has weight $`1/s+O_d(1/s^2)`$ and each average differs from $`A_1(s)`$ by $`O(1/s)`$. Endpoint groups and the bounded initial range cost $`O_d(1)`$ in the sum. The resulting logarithmic interval differs from the original by a dilation by $`1/d`$, which also costs $`O_d(1)`$ before normalization. Take weak limits for the continuous coordinate tests. Now average this equality in $`d`$ with double-logarithmic weights. By (6) and bounded convergence the left side tends to zero, a contradiction. This proves (2).

For the last assertion enumerate the countably many exceptional sets for all shift tuples and thresholds $`1/j`$, $`j\ge1`$. For each $`m`$ the union of the first $`m`$ sets has logarithmic density zero. Choose increasing cutoffs $`B_m\to\infty`$ beyond which this finite union has initial logarithmic average below $`1/m`$. In $`[B_m,B_{m+1})`$ discard that union. The entire discarded set has logarithmic density zero since up to each point in the block it is contained in the first $`m`$ sets' union. Each fixed exceptional set is covered eventually.

## Odd orders for real functions

For any real multiplicative $`u`$ with $`|u|\le1`$ and infinite distance to every real Dirichlet character, (2) applies to every odd number $`r`$ of copies of $`u`$.

Indeed, if $`u^r`$ were at finite distance from $`v(n)=\chi(n)n^{\mathrm it}`$, then $`v^2`$ would be at finite distance from one. Away from the modulus,
```math
1-\mathop{\mathrm{Re}}(v(p)^2)
=2(1-(\mathop{\mathrm{Re}}v(p))^2)
\le 4(1-u(p)^r\mathop{\mathrm{Re}}v(p)).
```
The prime number theorem in fixed progressions gives divergence of the reciprocal-prime cost of $`v^2`$ unless $`t=0`$ and $`\chi^2`$ is principal. For example apply partial summation to the prime counts in each reduced class. The main oscillatory integral $`\int_2^x y^{2\mathrm it}\,dy/(y\log y)`$ stays bounded for fixed $`t\ne0`$, and the counting errors contribute $`o(\log\log x)`$. Thus $`\chi`$ must be real. For $`z\in[-1,1]`$ and odd $`r`$, $`1-z\le2(1-z^r)`$, so taking $`z=u(p)\chi(p)`$ would give finite distance for $`u`$ itself.

Compare Klurman, Mangerel and Teräväinen, [*On Elliott's conjecture and applications*, arXiv v2, Corollary 1.4](https://arxiv.org/pdf/2304.05344v2), which obtains an exceptional-set conclusion in terms of **upper** double-logarithmic density of the good scales. Our argument uses the product hypothesis (1). It leaves open the general question with just one non-pretentious input, including when the product is identically one.
