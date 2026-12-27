# New sites in short windows of a planar random walk

## Walk and counts

Let $`\mathbb N=\{0,1,2,\ldots\}`$. On the space of infinite sequences of axis and Boolean pairs, take the product law $\mathbb P$ with each of the four pairs equally likely at each time. The walk starts at $S_0=(0,0)$ in $\mathbb Z^2$. From time $j$ to time $j+1$ it adds one to the chosen coordinate $0$ or $1$ if the Boolean at $j$ is true and subtracts one if it is false. The other coordinate stays fixed. Write $\mathbb E$ for integration against this law.

For $n,m\in\mathbb N$, define

```math
\begin{aligned}
F(n,m)&=\bigl|\{S_j:n\lt j\le n+m\}\setminus\{S_j:0\le j\le n\}\bigr|,
\\ R(n,m)&=\bigl|\{S_j:n\le j\le n+m\}\bigr|,
\\ T(n)&=\bigl|\{j:0\le j\le n,\ S_j=S_n\}\bigr|,
\\ C(n,m)&=\log(1+F(n,m)).
\end{aligned}
```

Both $F$ and $R$ count distinct sites. The fresh count $F$ excludes the entire past through time $n$. The window range $R$ includes $S_n$. The visit count $T$ counts times, including $n$ and also time zero if $S_n$ is the origin.

## Hypotheses and notation

Take any two sequences $`n_k,m_k\in\mathbb N`$, indexed by $k\in\mathbb N$, such that

```math
n_k\to\infty,\qquad m_k\to\infty,\qquad
\frac{\log m_k}{\log n_k}\to0.
```

All limits below are as $k\to\infty$. Use real arithmetic on counts and lengths, natural logarithms, and the conventions $\log 0=0$ and $r/0=0$ for real $r$. Put

```math
\begin{aligned}
H_k&=\log n_k,& L_k&=\log m_k,& A_k&=\frac{L_k^2}{H_k},
\\ F_k&=F(n_k,m_k),& R_k&=R(n_k,m_k),& U_k&=\frac{F_k}{R_k},
\\ V_k&=\pi T(n_k),& E_k&=\frac{V_k}{H_k},& D_k&=\log\!\left(\frac{R_k}{\max\{F_k,1\}}\right).
\end{aligned}
```

For real $u$ let $`q_k(u)=\lfloor\exp(u\sqrt{H_k})\rfloor`$, a nonnegative integer. Write $`s_+=\max\{0,s\}`$. The notation $X_k\xrightarrow{\mathbb P}0$ means that for every real $\varepsilon>0$, $\mathbb P(|X_k|>\varepsilon)\to0$.

## Conclusions for every such pair of sequences

**1. Endpoint visits.** For every real $x\ge0$,

```math
\mathbb P(E_k>x)\longrightarrow e^{-x}.
```

**2. Logarithm of the fresh count.** On the same walk,

```math
\frac{C(n_k,m_k)}{L_k}-
\left(1-\frac{H_k E_k}{L_k^2}\right)_+
\xrightarrow{\mathbb P}0.
```

**3. Uniform approximation over critical window lengths.** For all real $0<a\le b$ and every real $\varepsilon>0$,

```math
\mathbb P\!\left(
\exists u\in[a,b]\quad
\left|\frac{C(n_k,q_k(u))}{\sqrt{H_k}}
-\left(u-\frac{E_k}{u}\right)_+\right|>\varepsilon
\right)\longrightarrow0.
```

**4. Distribution at a fixed critical window length.** For every real $u>0$ and every real $x>0$,

```math
\mathbb P\!\left(
\frac{C(n_k,q_k(u))}{\log q_k(u)}\le x
\right)\longrightarrow
\exp\!\bigl(-u^2(1-x)_+\bigr).
```

**5. Uniform relative estimate for the fresh fraction.** For every real $t_0>0$ and every real $\varepsilon>0$ there is $K\in\mathbb N$ such that for every $k\ge K$ and every real $t\ge t_0$,

```math
\left|
\frac{\mathbb P(U_k\ge e^{-t})}
{1-\exp\!\left(-\frac{\min\{t,L_k\}\,L_k}{H_k}\right)}
-1\right|<\varepsilon.
```

**6. Probability of finding a new site.**

```math
\frac{\mathbb P(F_k>0)}{1-\exp(-A_k)}\longrightarrow1.
```

**7. Positive moments.** For every real $p>0$, the following limits hold for real powers.

```math
\frac{\mathbb E[U_k^p]}{L_k/(pH_k)}\longrightarrow1,
\qquad
\frac{\mathbb E[F_k^p]}
{(\pi m_k/L_k)^p\,L_k/(pH_k)}\longrightarrow1.
```

## Additional conclusions in three regimes

**8. If $A_k\to0$,** then $\mathbb P(F_k=0)\to1$ and for every real $x$,

```math
\frac{\mathbb P\!\left(F_k>0\ \text{and}\ \frac{\log F_k}{L_k}\le x\right)}
{\mathbb P(F_k>0)}
\longrightarrow \max\{0,\min\{x,1\}\}.
```

**9. For every real $a>0$, if $A_k\to a$,** the events $F_k=0$ and $E_k>a$ agree with probability tending to one. Equivalently, writing $\triangle$ for symmetric difference,

```math
\mathbb P\bigl(\{F_k=0\}\triangle\{E_k>a\}\bigr)\longrightarrow0.
```

**10. If $A_k\to+\infty$,** then

```math
\mathbb P(F_k>0)\longrightarrow1,
\qquad
\frac{L_k}{H_k}D_k-E_k\xrightarrow{\mathbb P}0.
```

In this same regime, for every continuous $f:\mathbb R^2\to\mathbb R$ for which some real $B$ satisfies $|f(y)|\le B$ for every $y\in\mathbb R^2$,

```math
\mathbb E\!\left[
f\!\left(E_k,\sqrt{\frac{L_k}{H_k}}\left(D_k-\frac{V_k}{L_k}\right)\right)
\right]
\longrightarrow
\mathbb E\bigl[f(X,\sqrt{2X}\,Z)\bigr],
```

where $X$ has the exponential distribution of rate one and $Z$ is an independent standard normal. The expectation on the right is

```math
\int_{(0,\infty)}e^{-x}
\left(\int_{\mathbb R} f(x,\sqrt{2x}\,z)
\frac{e^{-z^2/2}}{\sqrt{2\pi}}\,dz\right)dx.
```
