# Sharp bounds for limit superiors of power sums

Let $`\mathbb N=\{0,1,2,\ldots\}`$ and let $\mathcal U$ consist of all infinite sequences $z=(z_j)_{j\in\mathbb N}$ of complex numbers with $|z_j|=1$ for every $j$. Repetitions are allowed. For $k,m\in\mathbb N$, put

```math
P_k(z,m)=\left|\sum_{j=0}^{m-1}z_j^k\right|,
\qquad
A_k(z)=\limsup_{m\to\infty}P_k(z,m)
      =\inf_{M\in\mathbb N}\ \sup_{m\ge M}P_k(z,m).
```

The first term is $z_0$. The empty sum gives $P_k(z,0)=0$, and $P_0(z,m)=m$. Only positive exponents occur in the two assertions below. For each exponent the limit superior is taken over integer prefix lengths with $z$ fixed. It may equal $+\infty$. All sums of these limit superiors and all extrema are taken in $[0,+\infty]$.

For every integer $q\ge 2$,

```math
\min_{z\in\mathcal U}
\sum_{k=1}^{q-1}\left(1-\frac{k}{q}\right) A_k(z)
=
\frac14\sum_{r=1}^{q-1}\frac{1}{\sin(\pi r/q)}.
```

Every sequence satisfies the lower bound, and for each $q$ some sequence attains it. The sequence may depend on $q$. All the weights are positive, so any infinite summand makes the weighted sum infinite.

For $n\in\mathbb N$, set

```math
a_n=\inf_{z\in\mathcal U}\sum_{k=1}^{n} A_k(z).
```

Then

```math
\lim_{n\to\infty}\frac{a_n}{n\log n}=\frac{1}{2\pi}.
```

For each $n$ the sum uses one sequence for all $k$. The infimum is taken separately for each $n$, before normalization and passage to the limit. No attainment of this infimum is required.

Here $\log$ is the natural logarithm, with $\log 0=0$ by convention. The denominator is zero at $n=0,1$ and positive for $n\ge 2$. In $[0,+\infty]$, division by zero gives zero for a zero numerator and $+\infty$ for a positive numerator. In particular, $a_0=0$ by the empty sum convention. Neither initial quotient affects the limit.
