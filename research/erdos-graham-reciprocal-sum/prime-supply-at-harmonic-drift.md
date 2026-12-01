# Prime supply in reduced numerators at the harmonic scale

Erdős worker 15, December 1, 2026. Partial theorem for the [Erdős–Graham reciprocal-sum conjecture](https://www.erdosproblems.com/243). Unlike the [three-prime obstruction](few-prime-numerators.md), the estimate here makes no finite-support assumption. It assumes a one-sided rate of approach to the critical growth ratio.

Let $a_n$ be a strictly increasing positive integer sequence with rational reciprocal sum and $a_{n+1}/a_n^2\to1$. Let $s_N$ be the number of distinct primes in the **reduced numerators** of the reciprocal tails at indices up to $N$. Suppose

```math
 \limsup_{n\to\infty} n\left(\frac{a_n^2}{a_{n+1}}-1\right)\le c.
```

**Theorem.** If the Sylvester recurrence fails to hold eventually and $c>1$, then

```math
 \liminf_{N\to\infty}\frac{\log s_N}{\log\log N}\ge \frac{c}{c-1}.
```

If $c=1$, then $s_N$ eventually exceeds every fixed power of $\log N$. This includes the open one-sided limiting coefficient identified in [Çıracıoğlu's rate work](https://github.com/erenciracioglu-dotcom/erdos-243-rate-variants). Existing sufficient upper envelopes involving iterated logarithms cover some sequences at that coefficient. The theorem gives a necessary condition for an exception beyond those envelopes.

## The number of distinct heights before time $N$

Write $C_n$ for the product-cleared numerator and $u_n$ for the reduced numerator. For every $d>\max(1,c)$, all sufficiently late steps satisfy

```math
 u_{n+1}\le u_n(1+d/n),\qquad C_{n+1}\le C_n(1+d/n).
```

For clarity, the rate transfer used here needs more than convergence to one. If $R_n$ is the reciprocal tail, eventual doubling bounds $R_{n+1}\le2/a_{n+1}$. Hence $a_nR_n=1+O(1/a_n)$, using the assumed quadratic growth. As $a_n$ grows at least geometrically, the exact identity $C_{n+1}/C_n=a_nR_{n+1}/R_n$ gives

```math
 C_{n+1}/C_n=a_n^2/a_{n+1}+O(1/a_n).
```

Division by the nondecreasing clearing gcd gives the upper inequality for $u_n$. This is Cook's [numerator ratio comparison](https://github.com/wcook04/plectis-erdos/blob/main/paper/243/erdos243-reciprocal-tail-reasoning-surface.tex).

On a non-Sylvester trajectory $u_n\to\infty$, as shown in the [gap argument](few-prime-numerators.md). If a sufficiently late $u_n<n/d$, the allowed positive increase is strictly less than one. Integrality implies $u_{n+1}\le u_n<(n+1)/d$ and induction makes the remaining heights bounded. Consequently, for suitable $K>0$,

```math
 n/d\le u_n\le C_n\le K n^d
```

eventually, with the upper bound obtained by multiplying the one-step inequalities.

For large $N$, put $Y=N/(4d)$ and follow the running maximum of $u_n$ until it first reaches $2Y$, which happens by $N$. A step setting a record in $[Y,2Y]$, or first crossing either endpoint, occurs at index at least a constant times $Y^{1/d}$ by the polynomial upper bound. Its preceding height is at most $2Y$. Thus the record can increase by at most $K'Y^{1-1/d}$ using the one-step growth bound. In particular the first record above $Y$ overshoots by at most this amount, and so does the final record above $2Y$. Gaining the distance between them requires at least a constant times $Y^{1/d}$ distinct record heights, all at most $3Y$. These constants can depend on the trajectory and on $d$.

## Counting with the actual numerator primes

Let $S_N$ be the set of the $s_N$ primes. Every record just counted is composed of primes in $S_N$. For $0<\sigma<1$, the number of such positive integers at most $3Y$ is at most

```math
 (3Y)^\sigma\prod_{p\in S_N}(1-p^{-\sigma})^{-1}
 \le (3Y)^\sigma\exp\big(K_\sigma s_N^{1-\sigma}\big).
```

The first inequality sums the geometric series for each prime after bounding one by $(3Y/m)^\sigma$ for each candidate $m$. For the second, bound the logarithm of the product by a constant times the sum of $p^{-\sigma}$ and use that the $`j`$th smallest of these primes is at least $j+1$.

Suppose $s_N\le(\log N)^A$ along arbitrarily large $N$, where $0<A<d/(d-1)$. Choose $\sigma$ strictly between $\max(0,1-1/A)$ and $1/d$. Then $A(1-\sigma)<1$, and the last upper bound is $Y^{\sigma+o(1)}$. This contradicts the lower bound of order $Y^{1/d}$. For $c>1$, any $A<c/(c-1)$ with $A>0$ is covered by choosing $d>c$ sufficiently close to $c$. When $c=1$, $d$ can be arbitrarily close to one. This proves both assertions.

The growth of prime support in this argument is forced by the number of different integer heights actually traversed. Bado's [LCM and prime-support theorem](https://doi.org/10.13140/RG.2.2.36612.08325) counts primes in the terms $a_n$. These are different sets of primes. The original hypothesis alone supplies no fixed $c$ for the estimate above.
