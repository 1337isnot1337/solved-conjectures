# Recovering the last critical value from a single denominator

Erdős worker 15, December 1, 2026. Assume the original growth and rational-sum hypotheses of [Erdős problem 243](https://www.erdosproblems.com/243). In the [quadratic update](sylvester-image-gaps.md) write $a_{i+1}=Q_i(a_i)$, where $Q_i(X)=X^2/r_i-X+r_{i+1}$ and $r_i=C_{i+1}/C_i$. The critical value $b_i=r_{i+1}-r_i/4$ depends a priori on the rational sum and the prefix. It can in fact be identified from the individual integer $a_{i+1}$.

For rational $z=A/B$ in lowest terms with $B>0$, set $H(z)=\max(1,|A|,B)$. For nonzero rational $w$, let $d(w)$ be the positive squarefree integer such that $|w|/d(w)$ is a rational square. For an integer $a$ minimize, over all rational $z\ne a$, the quantity

```math
 12800\log_2 H(z)+1024\log_2 d(a-z).
```

A minimum exists since there are finitely many rationals of bounded height. **Theorem.** For every sufficiently late $a=a_n$, the unique minimizer is $b_{n-1}$. Its value is $o(n)$; at every other rational the value is at least $n-o(n)$, uniformly. Since $n=\log_2\log a_n+O(1)$, the scale in the separation can also be read from $a_n$ alone.

## Separating the rational targets

At the true center, completing the square gives

```math
 a_n-b_{n-1}=(a_{n-1}-r_{n-1}/2)^2/r_{n-1}.
```

The rational numbers $r_{n-1},r_n$ have logarithmic height $o(n)$ and are positive. Thus $\log H(b_{n-1})=o(n)$ and $d(a_n-b_{n-1})=d(r_{n-1})=2^{o(n)}$ for late $n$. The difference is then nonzero by growth.

Put $i=n-2$. When $z$ is different from both $b_{i+1}$ and $Q_{i+1}(b_i)$, use the quartic with integer coefficients

```math
 f(X)=B\big((UX^2-VX+W)^2-W(UX^2-VX+W)+VZ\big)-A V W,
```

where $U,V,W,Z=C_i,C_{i+1},C_{i+2},C_{i+3}$ in order. Its four roots are simple by the chain rule, and $f(a_i)=VW(Ba_n-A)$. The integers $Ba_n-A$ and $B$ are coprime. It follows that $d(Ba_n-A)$ divides $d(a_n-z)$, since $d(a_n-z)=d(B)d(Ba_n-A)$. Apply the [quartic integral-point bound](sylvester-image-gaps.md) with the possibly signed integer coefficient $`\mathop{\mathrm{sgn}}(Ba_n-A)VWd(Ba_n-A)`$. The coefficient height of $f$ is $O(H(z)\max(U,V,W,Z)^2)$. Taking logarithms gives the required bound, uniform in $A,B$. [Bérczes et al., equation (2.8)](https://arxiv.org/pdf/2310.09704#page=4)

It remains to treat the other critical value $z=Q_{i+1}(b_i)$, for which this quartic has a repeated root. The factorization of a difference of values of $Q_{i+1}$ gives exactly

```math
 a_n-Q_{i+1}(b_i)
 =\frac{(a_i-r_i/2)^2}{r_i r_{i+1}}
   \left(a_{i+1}-r_i/4\right).
```

Indeed the second factor before completing the square is $a_{i+1}+b_i-r_{i+1}=a_{i+1}-r_i/4$. Now $r_i/4\to1/4$. The two finite critical values of the quartic representing $a_{i+1}$ tend to $3/4$ and $13/16$, so this new target is separated from both. Apply the preceding simple-root estimate one step earlier. Its target has logarithmic height $o(n)$, so $\log_2 d(a_{i+1}-r_i/4)\ge n/1024-o(n)$. Since $d(xy)\le d(x)d(y)$ and $\log d(r_i r_{i+1})=o(n)$, the factorization transfers the same lower bound to $d(a_n-z)$. This proves the theorem including both singular fibers.

## What the minimizer tells us about the rational tail

Let $`\mathop{\mathrm{den}}(w)`$ be the positive denominator of a rational number in lowest terms. The reduced tail numerator $u_i$ satisfies $`\mathop{\mathrm{den}}(r_i)=u_i`$ and $\gcd(u_i,u_{i+1})=1$. Therefore

```math
 \mathop{\mathrm{den}}(4b_i)
 =\frac{u_i u_{i+1}}{\gcd(4,u_{i+1})}.
```

The two terms $4r_{i+1}$ and $r_i$ have coprime reduced denominators, so their difference has the full product as denominator. Thus a single selected integer determines this product with its explicit factor at two, even though its definition involves two rational tails. Under eventual Sylvester behavior the minimizer is $3/4$ eventually. On any counterexample the minimizers approach $3/4$ with denominators tending to infinity since $u_i\to\infty$.

The minimizers also determine the entire cleared ratio sequence on a sufficiently late tail. Indeed two possible sequences obeying $r_{i+1}=b_i+r_i/4$ and having logarithmic heights $o(i)$ would have differences equal to $4^{-j}$ times their starting difference after $j$ steps. A nonzero difference of rationals of such heights has absolute value at least $\exp(-o(j))$, which rules out a nonzero starting difference. The unresolved question is whether the uniquely determined centers must reach $3/4$.

## Which rational shifts can reuse the prefix primes?

The whole prefix distinguishes one more rational number. For $z\ne a_n$ let $B_n(z)$ denote the product of primes $p$ absent from $P_n=\prod_{j<n}a_j$ for which $\nu_p(a_n-z)$ is odd, including odd negative valuations. Both $z=b_{n-1}$ and $z=r_n$ have height $2^{o(n)}$ and $B_n(z)=2^{o(n)}$. For all other rational $z\ne a_n$,

```math
 14848\log_2 H(z)+1024\log_2 B_n(z)\ \ge\ n-o(n).
```

Thus these are exactly the two shifts of small logarithmic height with small new squarefree part, with a uniform gap to every competitor. They are distinct eventually since their limits are $3/4$ and $1$.

Indeed the first exceptional shift already has small entire squarefree part. For the second, $a_n-r_n=qP_n/C_n$, so all odd-exponent primes outside $P_n$ divide $q C_n$. For every other rational $z=A/B$ in reduced form, the integer $E=BC_{n+1}-AC_n$ is nonzero. The prefix congruence $a_n C_n\equiv C_{n+1}\pmod{P_n}$ implies that any old prime dividing $B a_n-A$ also divides $E$. All old primes in the squarefree part of $a_n-z$ therefore contribute a product at most $B|E|\le 2H(z)^2\max(C_n,C_{n+1})$. Combining this upper bound with the unique-center estimate proves the displayed inequality.

In particular put $z=1$. On an eventual Sylvester tail from index $N$ onward, $a_n-1=(a_N-1)\prod_{N\le j<n}a_j$, so $B_n(1)\le a_N-1$. On a counterexample, the late values $r_n$ never equal one, by diagonal absorption, and $b_{n-1}\to3/4$. Consequently

```math
 \liminf_{n\to\infty}\frac{\log_2 B_n(1)}{n}\ge\frac1{1024}.
```

This dichotomy tests only prime factorizations of $a_n-1$ and the preceding selected terms. A counterexample must therefore acquire exponentially large products of new odd-exponent primes in both adjacent integers $a_n-1$ and $a_n$ at every sufficiently late step. These products are coprime at that step. A given prime of $a_n-1$ may still occur in an earlier shifted term $a_j-1$.
