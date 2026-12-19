# When a power of a slow binary multiplier must grow

Write $`S_n(x)=\{\sum_{i=0}^{n-1}\epsilon_i x^i:\epsilon_i\in\{0,1\}\}`$ in $`\mathbb F_p`$. Fix $`C,D,\delta,\sigma,\tau>0`$ with $`\delta<C\log2`$ and $`\sigma<D\log2`$. Set $`N=\lceil C\log p\rceil`$ and $`m=\lceil D\log p\rceil`$. The number of triples $`(p,x,j)`$ on $`X<p\le2X`$ satisfying

```math
\begin{gathered}
 \varphi(\mathop{\mathrm{ord}}_p x)\ge N,\qquad |S_N(x)|\le p^\delta,\qquad
 |S_m(x^j)|\le p^\sigma,
 \\ 4\big(\lceil\delta\log_2(2X)\rceil+1\big)\le j\le X^\tau
\end{gathered}
```

is $`O_{C,D,\delta,\sigma}(X^{\delta+\sigma+2\tau}\log\log X)`$. All logarithms without subscripts are natural. If $`\delta+\sigma+2\tau<1`$, then outside a set of primes of relative density zero, **every** such slow high-order $`x`$ has $`|S_m(x^j)|>p^\sigma`$ at **every** stride in the displayed range. The target uses $`m`$ powers of $`x^j`$ and therefore spans $`1+j(m-1)`$ sites in powers of $`x`$. The ordinary support at $`x`$ can still be small. The final example shows why a range beginning at $`o(\log p)`$ cannot give the same conclusion in general.

## A weighted estimate for two powers

For a fair binary word let $`\mu_n(x)`$ be the law of its value. Put $`E_n(x)=\sum_z\mu_n(x)(z)^2-2^{-n}`$ and $`U_n(x)=\mathbf1_{\{|S_n(x)|<2^n\}}`$. The first quantity is the probability that two independent samples have different strings and equal values. For $`i=0,1`$ write $`Z_{n,0}=E_n`$ and $`Z_{n,1}=U_n`$. For integers $`n,m\ge2`$ and positive integers $`a,b`$ such that $`b\ge4(n-1)a`$, we have

```math
\sum_{X\lt p\le2X}\ \sum_{\substack{x,y\in\mathbb F_p^\times
          \\ \varphi(\mathop{\mathrm{ord}}_p x)\ge n,\ y^a=x^b}}
 Z_{n,i}(x) Z_{m,l}(y)
 \ \le\ 3^{i(n-1)+l(m-1)}
 \frac{a(n-1)\log m+\frac12 b(m-1)\log n}{\log X},
 \qquad i,l\in\{0,1\}.                                                \tag{1}
```

Take two nonzero signed differences $`F,G`$ of words of the respective widths. Trim powers of the indeterminate and normalize the leading signs, so both polynomials are monic with constant coefficient $`\pm1`$. Remove all cyclotomic factors, with multiplicities, from $`F`$ to form $`F_0`$. A root of the reduction of a cyclotomic factor $`\Phi_k`$ has order dividing $`k`$, hence its order has totient at most $`\varphi(k)<n`$. Thus every eligible root of $`F`$ modulo $`p`$ is a root of $`F_0`$. Constant factors in either test contribute no pairs.

For any root $`\alpha`$ of $`F_0`$ of degree $`d`$, Dimitrov's theorem applied to its reversed minimal polynomial gives a conjugate of modulus at least $`2^{1/(4d)}`$. Every conjugate of every root $`\beta`$ of $`G`$ has modulus strictly less than two, since the leading power dominates the sum of all lower ones at modulus at least two. If $`\beta^a=\alpha^b`$, extend an embedding realizing the first bound to $`\mathbb Q(\alpha,\beta)`$. The image of $`\beta`$ then has modulus at least two, a contradiction. [Dimitrov, *The Schinzel–Zassenhaus conjecture*](https://annals.math.princeton.edu/articles/22975)

Multiplication by $`U^a-T^b`$ on the free integer module $`\mathbb Z[T,U]/(F_0(T),G(U))`$ consequently has nonzero integer determinant $`R`$. Over the complex numbers its absolute value is the product of $`|\beta^a-\alpha^b|`$ over roots counted with their multiplicities. For each $`\alpha`$, this product over $`\beta`$ also equals $`\prod_{z^a=\alpha^b}|G(z)|`$. The bound $`|G(z)|\le m\max(1,|z|)^{m-1}`$ gives

```math
 \log |R|\le a(n-1)\log m+b(m-1)\log M(F_0)
            \le a(n-1)\log m+\tfrac12 b(m-1)\log n .
```

Here $`M`$ is Mahler measure. Removing cyclotomic factors preserves it, and Jensen's inequality and Parseval give $`M(F)\le\|F\|_2\le\sqrt n`$.

At a prime $`p`$, evaluation at each distinct marked pair gives a left null vector. These evaluations are independent, even if the polynomials acquire repeated factors: interpolate on the grid of distinct roots of $`F_0,G`$ in $`\mathbb F_p`$ using products of univariate Lagrange polynomials. The Smith normal form therefore gives one factor of $`p`$ in $`R`$ for each marked pair. In a weighted test average this charge over independent pairs of words, assigning an identical pair zero contribution. In an unweighted test sum over the normalized differences: at degree $`h\ge1`$ there are $`2\cdot3^{h-1}`$, giving $`3^{n-1}`$ choices through degree $`n-1`$ including the constant one. This proves (1). [Related determinant for rational multiples of two marks](weighted-binary-collisions-at-two-rationally-related-multipliers.md)

## Simultaneous bounds and the first return at a mark

Use the shorter source width $`u=\lceil\delta\log_2(2X)\rceil+2`$, which is at most $`N`$ for large $`X`$. At a slow source, Cauchy–Schwarz gives $`E_u(x)\ge1/|S_u(x)|-2^{-u}\gg X^{-\delta}`$. At a slow target, $`E_m(y)\gg X^{-\sigma}`$ by the strict upper bound on $`\sigma`$. There are $`O_D(1)`$ target widths in a dyad. Summing (1) with both tests weighted, over $`a\le A,b\le B`$ satisfying $`b\ge4(u-1)a`$, costs $`O_{C,D}(AB^2\log\log X)`$, since $`a\le b`$. Consequently the number of slow tuples $`(p,x,y,a,b)`$ in this range with $`y^a=x^b`$ is

```math
                  O_{C,D,\delta,\sigma}
                    (X^{\delta+\sigma} A B^2\log\log X).                \tag{2}
```

This counts *all* modular $`a`$-th roots, without an invertibility condition on $`a`$. Taking $`A=1`$ gives the opening assertion. For complete freedom at the target, using $`U_m`$ instead gives an exceptional count $`O(X^{\delta+D\log3}AB^2\log\log X)`$. This conclusion is effective when that count is $`o(X/\log X)`$.

There is also a cutoff depending on the actual first return. Write $`s(x)`$ for the least degree of a nonzero normalized signed polynomial vanishing at $`x`$. At a slow source $`s(x)\le u-1`$. For any integer cap $`1\le s\le u-1`$, restrict to $`s(x)\le s`$ and allow *every* scalar stride $`4s(x)\le j\le B`$. The number of triples with both supports small is at most

```math
 O_{C,D,\delta,\sigma}\!\left(
 X^\sigma\log\log X\min\{3^s B^2,\ X^\delta B^2+3^s u^2\}\right).           \tag{3}
```

Use (2) for $`j\ge4(u-1)`$. For the remaining $`j`$, group marks by the actual degree $`v=s(x)`$. Equation (1) with source width $`v+1`$ and source test $`U_{v+1}`$ applies as soon as $`j\ge4v`$. Each such mark passes that test. Sum $`j<4(u-1)`$ and then sum $`3^v`$ over $`1\le v\le s`$. This gives the second expression in the minimum. Applying the same unweighted source test all the way through $`B`$ gives the first expression, which needs only the shortest return at the source. For example, with $`B=X^\tau`$ the adaptive conclusion holds outside density-zero primes when $`\delta+\sigma+2\tau<1`$ and $`\sigma+\limsup_{X\to\infty}s\log3/\log X<1`$.

## Why a logarithmic lower cutoff is needed

Let $`\lambda`$ be Lehmer's degree-ten Salem number, with $`H=\log\lambda<0.17`$. For any $`L\ge1`$ the number of distinct native sums is at most $`K L^{10}e^{LH}`$, for a fixed $`K`$. Indeed each conjugate coordinate is bounded by $`L\max(1,|\lambda_i|)^{L-1}`$. Counting the points of the fixed Minkowski lattice of $`\mathbb Z[\lambda]`$ by adjoining a bounded fundamental cell gives the bound, since $`\lambda`$ is its only expanding conjugate. [Lehmer’s polynomial and Salem number](https://www.maths.ed.ac.uk/~chris/papers/Salem_survey290115.pdf#page=5)

Take $`N=m=\lceil\log p\rceil`$. Fix $`a_0>0`$ sufficiently small, and consider every prime stride $`j\in[a_0\log X,2a_0\log X]`$. A fixed positive proportion of the primes in each sufficiently large dyad have a reduction $`y`$ of $`\lambda`$ of order $`>p^{1/2+\eta}`$ for some fixed $`\eta>0`$. Here are the details. Start with the positive density of primes splitting completely in the fixed normal closure. Primes with some reduction of order at most $`Y=\sqrt X/\log X`$ divide $`\prod_{h\le Y}|N(\lambda^h-1)|`$, of log size $`O(Y^2)`$. This excludes $`o(X/\log X)`$ primes. For fixed sufficiently small $`\eta>0`$, Ford's shifted-prime divisor estimate bounds the proportion of dyadic primes having a divisor of $`p-1`$ in $`(Y,(2X)^{1/2+\eta}]`$ by a quantity whose limsup tends to zero as $`\eta\downarrow0`$. Indeed Theorem 6 bounds the count by $`O(H_F(2X,Y,(2X)^{1/2+\eta})/\log X)`$, where $`H_F`$ counts integers with a divisor in that interval. In Theorem 1(v) its parameter $`\log((2X)^{1/2+\eta}/Y)/\log Y`$ tends to $`2\eta`$. Choose $`\eta`$ so the exclusion costs less than half the initial density. [Ford, Theorems 1 and 6](https://ford126.web.illinois.edu/wwwpapers/hxyz.pdf)

For almost every dyadic prime, none of the indicated prime strides divides $`p-1`$. Brun–Titchmarsh gives an excluded proportion $`O(\sum_j1/(j-1))=O(1/\log\log X)`$, using the prime number theorem in this fixed-ratio stride interval. On the surviving positive proportion of primes take $`x^j=y`$, with $`x`$ the unique solution for each stride. It has the same order as $`y`$. Since $`S_m(y)`$ is an image of the native sums, $`|S_m(y)|\le p^{H+o(1)}`$. Splitting the $`N`$ input sites by their exponents modulo $`j`$, and writing $`L=\lceil N/j\rceil`$, gives

```math
 \log |S_N(x)|\le j\log|S_L(\lambda)|
 \le NH+O_\lambda\!\left(a_0\log(2+1/a_0)\log X\right).
```

Choose $`a_0`$ so both supports are below $`p^{1/5}`$ for large $`X`$. Distinct strides give distinct $`x`$, since otherwise its order would divide their nonzero difference. Thus a positive proportion of each dyad has $`\gg_{a_0}\log X/\log\log X`$ distinct large-order sources with slow companions at strides proportional to $`\log X`$. This example establishes sharpness of the *scale* at $`C=D=1`$ and $`\delta=\sigma=1/5`$. Whether a positive ordinary growth exponent holds uniformly for all eligible multipliers remains open. [Brun–Titchmarsh inequality, Montgomery and Vaughan](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=2)
