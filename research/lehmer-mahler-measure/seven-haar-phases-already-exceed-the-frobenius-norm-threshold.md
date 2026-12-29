# Seven independent phases already exceed the Frobenius norm threshold

Let $`Z_1,\ldots,Z_7`$ be independent Haar-uniform points on the unit circle. Then

```math
 \mathbb E\log|Z_1+\cdots+Z_7|
 \ \ge\ \frac{115495089906752246264925409}{166180089743484395548668750}
 \ >\ 0.6949\ >\ \log 2.
```

Consequently, the threshold two in the six-term sign-product argument fails even after averaging over independent phases. Each coordinate can have any fixed sign and can be raised to any nonzero integer power, since these maps preserve the joint Haar law. Every finite convex combination of the corresponding logarithmic averages exceeds $`\log 2`$. The same lower bound holds when the seven coefficients have absolute value at least one, and when extra independent terms are added. Conditional on the other phases, Jensen's formula replaces the logarithm by $`\log\max(|S|,|a|)`$, where $`S`$ is their sum and $`a`$ is the coefficient of the phase being integrated. This expression is nondecreasing in $`|a|`$. [Estimates for Mahler’s measure of a linear form, especially (1.11)](https://doi.org/10.1017/S0013091503000701).

## An exact moment bound

Set $`X=|Z_1+\cdots+Z_6|^2`$. Integrating first in $`Z_7`$ gives the left side of the theorem as $`\mathbb E f(X)`$, where $`f(x)=\tfrac12\log\max(1,x)`$ on $`[0,36]`$. If $`m_{k,s}=\mathbb E|Z_1+\cdots+Z_s|^{2k}`$, independence and integration of the last phase give

```math
 m_{k,1}=1,\qquad m_{k,s+1}=\sum_{j=0}^k\binom kj^2 m_{j,s}.
```

Indeed, the exponents of the last phase in a term and its conjugate must agree for the term to survive. This computes the expectation of every polynomial in $`X`$ with rational coefficients. [Borwein, Straub, Wan and Zudilin, on random-walk moments and Mahler measure](https://arxiv.org/abs/1103.2995).

The [standalone rational-arithmetic verifier](verify_seven_sign_haar_minorant.py) specifies a degree-25 polynomial $`Q`$ by integer Chebyshev coefficients divided by $`10^5`$ in the variable $`x/18-1`$. The moment recurrence gives the displayed rational number as $`\mathbb E Q(X)`$. To check $`Q\le f`$, start with $`[0,1]`$ and $`[1,36]`$, where $`f`$ is concave separately. On a subinterval $`[a,b]`$, expand $`Q(a+(b-a)t)`$ in the degree-25 Bernstein basis. If its coefficient at $`i`$ is at most $`(1-i/25)f(a)+(i/25)f(b)`$ for each $`i`$, the nonnegative basis bounds $`Q`$ by the entire chord, and hence by $`f`$. Bisect any remaining interval by the de Casteljau recurrence.

All endpoint comparisons use rational lower bounds. For $`x=2^j r\ge1`$, $`1\le r\lt2`$, write $`f(x)=j\mathop{\rm arctanh}(1/3)+\mathop{\rm arctanh}((r-1)/(r+1))`$ and retain the first eight positive-series terms. The verifier certifies 41 final intervals at depths at most eight. At $`u=1/3`$ the omitted tail is at most $`u^{17}/(17(1-u^2))`$, giving $`\log2\lt 0.694`$. To reproduce the proof run `python3 verify_seven_sign_haar_minorant.py`.

## Actual univariate exponents

There are seven integer exponents for which **every signed polynomial**, as well as every dilation of those exponents by a positive integer, has logarithmic Mahler measure greater than $`0.6949`$. Take the exponents $`0,1,N,N^2,N^3,N^4,N^5`$. A common phase removes the first Haar variable, so each of the finitely many signed polynomials in six variables $`P_\varepsilon=\varepsilon_0+\sum_{i=1}^6\varepsilon_i X_i`$ has the Haar measure estimated above. For the vector $`(1,N,\ldots,N^5)`$ every nonzero integer relation has a coefficient of absolute value at least $`N`$, by successive reduction modulo $`N`$. Boyd–Lawton convergence gives $`m(P_\varepsilon(T,T^N,\ldots,T^{N^5}))\to m(P_\varepsilon)`$. One sufficiently large $`N`$ works for every sign choice. Dilation preserves the univariate logarithmic measure by invariance of Haar measure under $`T\mapsto T^k`$. Thus these exponent sets also preclude an upper bound of $`\log2`$ obtained by weighting the signed logarithms across Frobenius iterates and integrating on the circle. Whether short powers of a small Mahler unit can have a seven-term binary dependence remains open. [Boyd–Lawton convergence, Theorem 1.1](https://arxiv.org/abs/2203.12259).
