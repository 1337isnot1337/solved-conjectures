# G1 · `Prove2MeDvoretzkyErdosSeries.explicit_majorant`

Let $`\mathbb N=\{0,1,2,\ldots\}`$. For a real sequence $b$ write
```math
E_b(k)=\sum_{j=0}^{k} b(j)^2.
```

Take any $c\colon\mathbb N\to\mathbb R$ satisfying all of the following.

- For every $k$, $c(k)>0$.
- For all $i\le j$, $c(i)\ge c(j)$.
- $c(k)\to 0$ as $k\to\infty$.
- For every real $\varepsilon>0$ there exists $K\in\mathbb N$ such that for every $k\ge K$ with $c(k)\ne 0$,
  $E_c(k)\le\varepsilon\log(1/c(k))$.

Define the real sequence
```math
m(k)=\sqrt{c(k)^2+\frac{1}{(k+1)\log(k+2)}}
```
using the nonnegative square root and natural logarithm.

For a sequence $\omega$ of Boolean values put $s_k(\omega)=+1$ for true and $-1$ for false at index $k$. For real $b$, let $F(b,\omega)$ mean that for every complex target $w$, every complex $z$ with $|z|=1$, and every real $r>0$, the following set has Hausdorff dimension exactly $1$ in $\mathbb C$.
```math
\left\{u\in\mathbb C\ \middle|\ |u|=1,\quad |u-z|\lt r,\quad
\lim_{N\to\infty}\sum_{0\le k\lt N}s_k(\omega)\,b(k)\,u^{k+1}=w
\right\}.
```
Here the coefficients are embedded in $\mathbb C$, the exponents are the positive integers beginning at $1$, and the limit uses all initial sums in order, starting with the empty sum for $N=0$.

The claim is the conjunction of the following five conclusions.

1. For every $k\in\mathbb N$, $c(k)<m(k)$.
2. For all $i<j$, $m(i)>m(j)$.
3. $m(k)\to 0$ as $k\to\infty$.
4. $E_m(k)\to +\infty$ as $k\to\infty$.
5. For almost every $\omega$ under the countable product of the uniform measures on $`\{\mathrm{false},\mathrm{true}\}`$, both
   $F(m,\omega)$ and
   $\bigl(E_c(k)\to+\infty\text{ as }k\to\infty\ \Longrightarrow\ F(c,\omega)\bigr)$
   hold.

Thus the same independent fair signs are used in both clauses of conclusion 5. For each fixed admissible $c$, the almost-everywhere quantifier precedes all the target, center and radius quantifiers.
