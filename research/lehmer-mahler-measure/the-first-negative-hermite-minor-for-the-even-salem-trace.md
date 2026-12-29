# The first negative Hermite minor for the even Salem trace

Let $`\lambda`$ be a Salem number of degree $`2d`$ with $`h=\log\lambda`$, and let $`Q`$ be the associated even trace polynomial. It has $`m=2d-2`$ real roots in $`(-2,2)`$ and the pair $`\pm ia`$, where $`a=2\sinh(h/2)`$. For a root $`u`$ of $`Q`$ let $`\kappa`$ be the smallest degree of a polynomial $`f\in\mathbb Z[Y]`$ for which $`\mathrm{Tr}_{\mathbb Q(u)/\mathbb Q}(f(u)^2)<0`$. The full trace form has one negative direction. The following estimate locates the first degree in which it appears. [Construction of the even Salem trace polynomial](forcing-even-degree-in-lehmers-problem.md#an-even-trace-polynomial-with-one-purely-imaginary-conjugate-pair-for-every-salem-number).

For each fixed $`B>1`$, uniformly for $`\lambda\le B`$ as $`d\to\infty`$, put
```math
              x_d=\frac{\log\!\big(m(1-e^{-2h})\big)}{h}.
```
Then $`\kappa`$ is odd and there is a quantity $`\delta_B(d)\to0`$ such that
```math
                 x_d-\delta_B(d)\ \le\ \kappa
                          \ \le\ x_d+2+\delta_B(d).
```
In particular any hypothetical sequence $`\lambda\to1`$ satisfies $`\kappa h=\log(4dh)+o(1)`$. The Salem gap is equivalent to the existence of an absolute $`C`$ such that every Salem number $`\lambda\le2`$ admits an integral negative witness of degree at most $`C\log(2d)`$.

The criterion uses only the Newton sums up to twice the degree of the witness. The matrix for the trace form on degree at most $`k`$ has integral entries $`\mathrm{Tr}(u^{i+j})`$, $`0\le i,j\le k`$. In the range $`k<m`$ its real-root contribution is positive definite by interpolation, while the two exceptional roots contribute a positive form on even polynomials and one negative square on odd polynomials. Thus it has at most one nonpositive eigenvalue and its determinant is negative exactly when some witness of that degree has negative trace. A strict real witness can be approximated by a rational one and scaled to have integer coefficients. By the Vandermonde expansion this leading Hermite minor is the sum of the squared Vandermonde determinants of all the $`(k+1)`$-subsets of roots.

## Sampling the circle conjugates

The circle lift of $`Q`$ is the irreducible polynomial $`S(-Z^2)`$ up to leading sign, where $`S`$ is the minimal polynomial of $`\lambda`$. Write $`n=2m`$ for the number of its unit-circle roots. Each real root of $`Q`$ is $`z+z^{-1}`$ for two of these roots. The four other roots are $`\pm i e^{h/2}`$ and $`\pm i e^{-h/2}`$. Let $`\sigma`$ be the probability measure assigning weight $`1/n`$ to each circle root. Put $`\rho=1-1/n`$ and $`\widehat\sigma(j)=\int z^j\,d\sigma(z)`$. The integral discriminant of the lift gives
```math
 E_\rho=\sum_{j\ge1}\frac{\rho^j}{j}|\widehat\sigma(j)|^2
                \le \frac{\log n+O_B(1)}{n}.                         \tag{1}
```
Indeed, the left side equals the average of $`-\log|1-\rho z\overline w|`$ over the $`n^2`$ ordered circle pairs. The diagonal contributes $`(\log n)/n`$. For distinct points use
```math
       |1-\rho z\overline w|^2
                =(1-\rho)^2+\rho|z-w|^2\ge\rho|z-w|^2.
```
In the full ordered discriminant product there are $`8n+12`$ factors involving at least one root off the circle, each at most $`2\sqrt B`$. The absolute discriminant is at least one, so the product over ordered distinct circle roots is at least $`(2\sqrt B)^{-(8n+12)}`$. This bounds the off-diagonal contribution in (1), including the $`O(1/n)`$ loss from $`\log\rho`$.

Let $`dm`$ denote Haar probability measure on the circle in the next two formulas and write $`\|P\|_2^2=\int |P|^2\,dm`$. For a trigonometric polynomial $`P`$ with frequencies from $`-k`$ to $`k`$ every Fourier coefficient of $`|P|^2`$ has modulus at most $`\|P\|_2^2`$. For $`1\le k\le n/4`$, (1) gives
```math
 \left|\int |P|^2\,d\sigma-\|P\|_2^2\right|
       \le 2\|P\|_2^2
          \sqrt{E_\rho\sum_{j=1}^{2k} j\,\rho^{-j}}
       \le \varepsilon_k\|P\|_2^2,\qquad
 \varepsilon_k=C_B k\sqrt{\frac{\log n}{n}}.                         \tag{2}
```
For $`P(z)=f(z+z^{-1})`$, the left integral against $`\sigma`$ is exactly the real-root contribution of $`f^2`$ divided by $`m`$ for real $`f`$. The comparison norm is the arcsine norm on $`[-2,2]`$.

## The single negative square

Even and odd polynomials are orthogonal for the trace form by the symmetry of $`Q`$. Even polynomials give real values at $`ia`$ and all real roots, so every negative witness has an odd part with negative trace. Existence of some witness follows by real polynomial interpolation, prescribing a purely imaginary nonzero value at $`ia`$, its conjugate at $`-ia`$ and zero at all real roots. For $`k`$ odd the orthonormal basis of odd polynomials up to degree $`k`$ for the arcsine norm is $`C_j/\sqrt2`$, with odd $`j\le k`$ and $`C_j(z+z^{-1})=z^j+z^{-j}`$. The squared norm of the functional $`f\mapsto f(ia)/i`$ is therefore
```math
 K_k=2\sum_{\substack{1\le j\le k\\j\ \mathrm{odd}}}\sinh^2(jh/2),
 \qquad
 2K_k=\frac{e^{kh}-e^{-(k+2)h}}{1-e^{-2h}}-(k+1).                  \tag{3}
```
Here $`ia=i e^{h/2}+(i e^{h/2})^{-1}`$. The contribution of the exceptional pair to an odd polynomial's trace is $`-2|f(ia)|^2`$. By (2) every such trace is positive when $`2K_k<m(1-\varepsilon_k)`$. Choosing the representing vector of the evaluation functional gives a negative trace whenever $`2K_k>m(1+\varepsilon_k)`$. These strict tests allow a zero minor at a transition degree.

For the upper estimate on the initial range, use just $`C_k/\sqrt2`$. Its real-root contribution is at most $`2m`$, and the imaginary pair contributes $`-4\sinh^2(kh/2)`$. An odd $`k`$ with $`kh\ge\log(2m+3)`$ suffices. Voutier's explicit Dobrowolski bound applied to the degree $`2d`$ Salem number gives
```math
 h>\frac14\left(\frac{\log\log(2d)}{\log(2d)}\right)^3.
```
In particular $`\kappa=O_B((\log d)^4)`$, $`\kappa<m`$ for sufficiently large $`d`$, and $`\varepsilon_\kappa=o_B(h)`$ uniformly. Also $`\kappa\ge3`$ for sufficiently large $`d`$ by (2) and (3) at $`k=1`$. [Voutier, *An effective lower bound for the height of algebraic numbers*](https://arxiv.org/abs/1211.3110).

At $`k=\kappa`$ the existence of a negative witness gives $`2K_k>m(1-\varepsilon_k)`$. At $`k=\kappa-2`$ the absence of a negative witness gives $`2K_k\le m(1+\varepsilon_k)`$. In (3) the absolute difference between $`2K_k/m`$ and $`e^{kh}/[m(1-e^{-2h})]`$ is at most
```math
                 \frac{k+1}{m}+\frac1{m(1-e^{-2h})}=o_B(h)
```
at both degrees by Voutier's bound. Taking logarithms and dividing by $`h`$ proves the two estimates for $`\kappa`$. When $`h\to0`$ the interval of log-scale rounding uncertainty has length $`2h+o(h)`$ and $`m(1-e^{-2h})\sim4dh`$.

If the Salem gap holds, the single-polynomial test gives $`\kappa=O(\log(2d))`$ for $`\lambda\le2`$. Conversely, if the gap fails then the degrees tend to infinity by finiteness in bounded degree and bounded house. Voutier's bound gives $`\log(4dh)\sim\log d`$, so the estimate on this sequence gives $`\kappa/\log d\sim1/h\to\infty`$. Proving the uniform logarithmic degree bound for an integral negative witness remains open.

For Lehmer's degree-ten Salem polynomial the lift to the even trace is $`Q=Y^{10}-11Y^8+43Y^6-69Y^4+36Y^2+1`$. Its first seven leading Hermite minors are positive and the eighth is $`-2633200128`$, giving $`\kappa=7`$. For example $`444Y^7-3588Y^5+8917Y^3-6469Y`$ has trace of its square equal to $`-1304472`$.
