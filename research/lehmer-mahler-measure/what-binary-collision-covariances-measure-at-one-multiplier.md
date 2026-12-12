# What binary collision covariances measure at one multiplier

Fix an odd prime $`p`$, a multiplier $`x\in\mathbb F_p^\times`$ and a width $`n\ge1`$. Write $`S(B)=\sum_{i=0}^{n-1}B_i x^i`$ for a word of independent fair bits, $`p_y=\Pr(S(B)=y)`$ and $`Y=|\{y:p_y>0\}|`$. Draw two independent words $`B,B'`$. Their collision probability is $`C=\sum_y p_y^2`$ and their collision entropy is $`E=-\ln C\le\ln Y`$. Write $`Q`$ for their law conditioned on $`S(B)=S(B')`$, and $`D_i=B_i-B_i'`$. The coefficients $`g_j=\sum_{i=0}^{n-1-j}\mathbb E_Q D_i D_{i+j}`$ measure cancellation at each lag $`0\le j\lt n`$.

For any $`k\ge1`$ distinct positive lags $`J`$, even those selected after computing all the covariances,

```math
\sum_{j\in J}|g_j|\le 2kE\le 2k\ln Y. \tag{1}
```

In particular, if a fixed number of lags accounts for absolute covariance at least $`cn`$, the binary support grows exponentially in this very window. Neither the order of $`x`$ nor the size of $`p`$ enters the bound.

## Deleting one site

Let $`C_{-i}`$ be the collision probability after deleting position $`i`$ and set $`r_i=C_{-i}/C-1`$. Under $`Q`$ the common endpoint has law $`\pi_y=p_y^2/C`$. Given this endpoint the two words are independent and uniform on its fiber. Write $`m_i(y)=\Pr(B_i=1\mid S(B)=y)`$ for $`p_y>0`$. Conditioning first on the two bits being equal gives $`Q(D_i=0)=C_{-i}/(2C)`$. Conditioning instead on the endpoint gives $`\mathbb E_Q D_i^2=2\sum_y\pi_y m_i(y)(1-m_i(y))`$. Thus

```math
r_i=\sum_y\pi_y(2m_i(y)-1)^2,\qquad
0\le r_i\le1,\qquad
g_0=\frac12\sum_i(1-r_i). \tag{2}
```

Let $`h(u)=-u\ln u-(1-u)\ln(1-u)`$ with $`0\ln0=0`$. The function $`L(r)=\ln2-h((1-\sqrt r)/2)`$ is convex on $`[0,1]`$, since its series there is $`\sum_{\ell\ge1}r^\ell/[2\ell(2\ell-1)]`$. In each fiber the joint word entropy is $`\ln(2^n p_y)`$ and is at most the sum of its coordinate entropies. By Jensen and nonnegativity of the relative entropy $`\sum_y\pi_y\ln(\pi_y/p_y)=E+\sum_y\pi_y\ln p_y`$,

```math
E\ \ge\ \sum_i L(r_i)\ \ge\ \frac12\sum_i r_i
=\frac n2-g_0. \tag{3}
```

The first inequality is exact for any list with all its subset sums distinct, for example the powers of two when $`2^n\le p`$.

## Matching pairs of positions

Choose integer representatives and write $`\theta_i(h)=\pi h x^i/p`$ for $`h\in\mathbb F_p`$. The weights $`\nu(h)=\prod_i\cos^2\theta_i(h)/(pC)`$ sum to one by character orthogonality. All cosines are nonzero since $`p`$ is odd. For $`t_i(h)=\tan\theta_i(h)`$,

```math
\mathbb E_\nu t_i^2=r_i,\qquad
\mathbb E_Q D_i D_j=-\mathbb E_\nu t_i t_j \quad(i\ne j). \tag{4}
```

The first formula follows by deleting a cosine square. For the second, inserting $`D_i`$ in its one-site Fourier average replaces $`\cos^2\theta_i`$ by $`\mathrm i\sin\theta_i\cos\theta_i`$. Consequently $`|\mathbb E_QD_iD_j|\le(r_i+r_j)/2`$. For any nonnegative symmetric weights with $`\sum_{j\ne i}w_{ij}\le1`$ for each $`i`$, (3) gives $`\sum_{i<j}w_{ij}|\mathbb E_QD_iD_j|\le E`$. Pairs at one positive lag have degree at most two, giving (1).

There is also a limit to what a few lags can detect. Suppose some complex $`z`$ of modulus one satisfies $`\sum_iD_i z^i=0`$ for every collision. Averaging its squared modulus gives $`g_0+2\Re\sum_{j>0}g_j z^j=0`$. Combining (1) and (3) yields

```math
\sum_{\substack{1\le j\lt n\\j\notin J}} |g_j|
\ \ge\ \frac n4-\left(2k+\frac12\right)E. \tag{5}
```

Hence if $`E=o(n)`$ and $`kE=o(n)`$, at least $`(1/4-o(1))n`$ absolute covariance lies outside every choice of $`k`$ positive lags under the shared-root hypothesis.

## Conditional exponential moments

For any indexed jumps in any finite abelian group, the very same collision law satisfies, for real $`s_i`$,

```math
\mathbb E_Q\exp\left(\sum_i s_iD_i\right)
\ \le\ \prod_i\cosh(s_i)
\ \le\ \exp\left(\frac12\sum_i s_i^2\right). \tag{6}
```

For a group character, let $`2\theta_i`$ be the argument of its value on jump $`i`$. The modulus of the one-site tilted factor $`\mathbb E\exp((s_i+2\mathrm i\theta_i)D_i)`$ equals $`\cosh^2(s_i/2)\cos^2\theta_i+\sinh^2(s_i/2)\sin^2\theta_i`$. Use character orthogonality for the collision, take absolute values, and expand the product of these nonnegative factors. For every site mask $`I`$, Parseval gives the exact character average

```math
\int \prod_{i\in I}\sin^2\theta_i\prod_{i\notin I}\cos^2\theta_i
=\sum_y\left|\mathbb E\!\left[(-1)^{\sum_{i\in I}B_i}\mathbf1_{\{S(B)=y\}}\right]\right|^2
\le C. \tag{7}
```

Here the integral is uniform over the dual group. Summing over masks and dividing by $`C`$ gives the first bound in (6). The second follows from $`\ln\cosh u\le u^2/2`$. In particular, for arbitrary complex coefficients $`c_i`$ one has $`\mathbb E_Q|\sum_i c_iD_i|^2\le\sum_i|c_i|^2`$, by taking second derivatives at zero separately for the real and imaginary parts. For $`c_i=z^i`$ this controls the mean square of the collision polynomial at any prescribed complex point.
