# Asymptotics of the supremum of weighted areas

For a complex polynomial $P$, define

```math
L(P)=\{z\in\mathbb C\mid |P(z)|\le 1\},
\qquad
W(P)=\int_{L(P)} |P(z)|\,dA(z),
```

where $dA$ denotes planar Lebesgue measure. For each nonnegative integer $n$, let $\mathcal A_n$ consist of all monic polynomials in $\mathbb C[X]$ of degree exactly $n$ for which $L(P)$ is nonempty and connected. Set

```math
S_n=\{W(P)\mid P\in\mathcal A_n\}.
```

There exists a real sequence $`(M_n)_{n\ge 0}`$ with the following properties.

For every integer $n\ge 2$, the weight $z\mapsto |P(z)|$ is integrable on $L(P)$ for every $P\in\mathcal A_n$. The set $S_n$ is nonempty and has $M_n$ as its least upper bound in $\mathbb R$. Thus every $s\in S_n$ satisfies $s\le M_n$, and for every $\varepsilon>0$ there is an $s\in S_n$ with $s>M_n-\varepsilon$.

As $n$ tends to infinity through the integers,

```math
\lim_{n\to\infty}
\left[n\left(1-\frac{M_n}{\pi}\right)-\log n\right]
=3(1-\log 2),
```

where $\log$ is the natural logarithm. The values $M_0$ and $M_1$ are unrestricted. The statement does not require the supremum to be attained.
