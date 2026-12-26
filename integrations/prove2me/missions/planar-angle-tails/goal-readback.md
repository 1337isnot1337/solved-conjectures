For each integer $n\ge 3$, let $\mathcal{P}_n$ be the family of all sets of $n$ points in the Euclidean plane with no three collinear. For $P\in\mathcal{P}_n$ and a predicate $p$ on the real numbers, let $A_p(P)$ count the choices of a vertex $b\in P$ and an unordered pair of distinct points $`\{a,c\}\subseteq P\setminus\{b\}`$ for which the unoriented angle $\angle abc$, measured in radians, satisfies $p$.

There exist functions $F,G:\mathbb{R}\to\mathbb{R}$ with the following properties. For every real $\alpha$ with $0<\alpha<\pi$, put

```math
p_\alpha(\theta)\iff \theta>\alpha,
\qquad
q_\alpha(\theta)\iff \theta<\alpha.
```

Both minima below are attained for every integer $n\ge 3$, and the limits exist and satisfy

```math
F(\alpha)=\lim_{n\to\infty}
\frac{\min_{P\in\mathcal{P}_n} A_{p_\alpha}(P)}{3\binom{n}{3}},
\qquad
G(\alpha)=\lim_{n\to\infty}
\frac{\min_{P\in\mathcal{P}_n} A_{q_\alpha}(P)}{3\binom{n}{3}}.
```

There exist positive real constants $c$ and $C$ such that for every real $\varepsilon$ with $0<\varepsilon<\pi/3$,

```math
c\,4^{-\pi/\varepsilon}\le F(\pi-\varepsilon)\le C\,4^{-\pi/\varepsilon}
\quad\text{and}\quad
c\varepsilon\le G(\varepsilon)\le C\varepsilon.
```
