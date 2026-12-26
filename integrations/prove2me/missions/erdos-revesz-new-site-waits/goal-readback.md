# Longest waits for a new site

Let $`\mathbb N=\{0,1,2,\ldots\}`$ and fix an integer $`d\ge3`$. On the space of sequences $`\omega=((A_k,\varepsilon_k))_{k\in\mathbb N}`$, take the product law with each pair uniform on $`\{0,\ldots,d-1\}\times\{-1,1\}`$. Thus the pairs are independent, with probability $`1/(2d)`$ for each possible pair at each time. With $`e_i`$ the coordinate unit vectors of $`\mathbb Z^d`$, let

```math
X_0=0,\qquad X_n=\sum_{k=0}^{n-1}\varepsilon_k e_{A_k}\quad(n\ge1).
```

For $`a\in\{0,1\}`$ and each integer $`j\ge a`$, fix the set of sites visited from time $`a`$ through time $`j`$,

```math
R_{a,j}(\omega)=\{X_t(\omega):t\in\mathbb N,\ a\le t\le j\}.
```

A waiting-time sequence from $`a`$ is a function $`W:\mathbb N\to\mathbb N`$ such that for every $`j\ge a`$ the following minimum exists and equals $`W(j)`$.

```math
\min\{k\in\mathbb N:k\ge1,\ X_{j+k}(\omega)\notin R_{a,j}(\omega)\}.
```

Thus the wait counts the step reaching the first site outside that set. If the walk never leaves the set for even one such $`j`$, no waiting-time sequence from $`a`$ exists. For $`a=1`$, $`W(0)`$ is arbitrary and the origin enters the comparison set only if visited again at a time between $`1`$ and $`j`$.

For $`n\in\mathbb N`$ define

```math
M_a(W,n)=
\begin{cases}
\max\{W(j):a\le j\le n\},&n\ge a,
\\ 0,&n\lt a,
\end{cases}
\qquad
S_d(n)=\frac{(\log n)^{d/(d-2)}}{(\log(\log n))^{2/(d-2)}}.
```

Only the start of a wait must lie in $`[a,n]`$. Its endpoint may exceed $`n`$.

All ratios and powers are real, with division by zero defined to give zero. Take $`\log 0=0`$ and $`\log x=\ln|x|`$ for $`x\ne0`$. Both exponents are positive, so zero raised to either power is zero. Thus $`S_d(0)=S_d(1)=0`$. At $`n=2`$ the denominator has a negative base, for which $`x^y=|x|^y\cos(\pi y)`$. For $`n\ge3`$ both bases are positive.

**Assertion.** For every integer $`d\ge3`$ there is a real constant $`C_d>0`$ such that for almost every $`\omega`$, simultaneously for both $`a=0`$ and $`a=1`$, there exists a waiting-time sequence $`W`$ from $`a`$ for that walk satisfying

```math
\lim_{n\to\infty}\frac{M_a(W,n)}{S_d(n)}=C_d
\qquad\text{and}\qquad
\limsup_{n\to\infty}\frac{W(n)}{S_d(n)}=C_d.
```

Both limits run over natural numbers. The sequence may depend on the walk and on $`a`$. The same constant works for both expressions and both starting times.
