# Point sets, radii and polygon orders

Regard $`\mathbb C`$ as the real Euclidean plane, with distance $`|x-y|`$. Let $`P\subseteq\mathbb C`$ be a finite set. Natural numbers include zero.

## Admissibility

The set $`P`$ is **admissible** if no real affine line contains all of $`P`$ and there are no $`c\in\mathbb C`$ and $`r\ge 0`$ such that $`|x-c|=r`$ for every $`x\in P`$. These conditions concern the whole set. They allow collinear or concyclic subsets. No set of at most three points is admissible.

## Radii

For any $`P`$, define its set of radii by

```math
R(P)=\left\{r\in\mathbb R:
\begin{array}{l}
r>0,\ \text{and there exist noncollinear }x,y,z\in P
\\ \text{and }c\in\mathbb C\text{ with }|x-c|=|y-c|=|z-c|=r
\end{array}\right\}.
```

The three points are necessarily distinct. The center may lie anywhere in the plane. Equal radii contribute a single element, even for circles with different centers. If there is no noncollinear triple, $`R(P)=\varnothing`$.

## Count and optimal orders

For each $`m\in\mathbb N`$, define

```math
\begin{aligned}
\delta(m)&=
\begin{cases}
1 & \text{if }3\mid m\text{ or }m\equiv 5\pmod 6,
\\ 0 & \text{otherwise},
\end{cases}
\\ M(m)&=\max\left\{0,\left\lfloor\frac{m+1}{2}\right\rfloor-\delta(m)\right\}.
\end{aligned}
```

In particular, $`M(0)=0`$. For $`m,N\in\mathbb N`$, the order $`N`$ is **optimal for** $`m`$ precisely when it belongs to the corresponding row below.

```math
\begin{array}{c|c}
m\bmod 6 & \text{optimal orders} \\ \hline
0 & \{m\}
\\ 1 & \{m,m+1,m+2\}
\\ 2 & \{m,m+1\}
\\ 3 & \{m\}
\\ 4 & \{m,m+2\}
\\ 5 & \{m+1\}
\end{array}
```

This relation alone imposes no lower bound of three on $`N`$.

## Centered selections

For $`N\in\mathbb N`$, the set $`P`$ is a **centered selection of order** $`N`$ if $`N\ge 3`$ and

```math
\exists c\in P\quad \exists a\in\mathbb C\setminus\{0\}\quad
\forall z\in P\setminus\{c\},\qquad (z-c)^N=a.
```

Thus $`P`$ consists of the center of a regular $`N`$-gon of positive circumradius together with any subset of its vertices. All vertices may be chosen, or none. A singleton qualifies for every $`N\ge 3`$, while the empty set never qualifies.
