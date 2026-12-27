# Characterization of equality in the radius count

There exists an integer $`n_0\ge 0`$ such that for every integer $`n\ge n_0`$ and every set $`P\subseteq\mathbb C`$ of exactly $`n`$ points in the real Euclidean plane, the two conditions below are equivalent. Put $`m=\max\{n-1,0\}`$.

**Radius condition.** No line contains all of $`P`$, and no circle contains all of $`P`$. The set $`R(P)`$ of distinct positive circumradii of noncollinear triples in $`P`$ is finite and satisfies

```math
|R(P)|=\max\left\{0,\left\lfloor\frac{m+1}{2}\right\rfloor-\delta(m)\right\},
\qquad
\delta(m)=
\begin{cases}
1 & \text{if }3\mid m\text{ or }m\equiv5\pmod6,
\\ 0 & \text{otherwise}.
\end{cases}
```

Here $`r\in R(P)`$ means that $`r>0`$ and there exist noncollinear $`x,y,z\in P`$ and some $`u\in\mathbb C`$ with $`|x-u|=|y-u|=|z-u|=r`$. The center $`u`$ need not belong to $`P`$. Repeated radii count once. In the absence of a noncollinear triple, the count is zero.

**Polygon condition.** There exists an integer $`N\ge 3`$ in the row for $`m`$ below such that $`P`$ consists of the center of a regular $`N`$-gon of positive circumradius and exactly $`m`$ of its vertices.

```math
\begin{array}{c|c}
m\bmod 6 & \text{allowed values of }N\\ \hline
0 & m
\\ 1 & m,\ m+1,\ m+2
\\ 2 & m,\ m+1
\\ 3 & m
\\ 4 & m,\ m+2
\\ 5 & m+1
\end{array}
```

Precisely, for that $`N`$ there must exist $`c\in P`$ and a single $`a\in\mathbb C\setminus\{0\}`$ such that

```math
(z-c)^N=a\qquad\text{for every }z\in P\setminus\{c\}.
```

Any choice of the $`m`$ vertices is allowed. The center is required even when the vertex selection is empty.

The equivalence applies to all $`n`$-point sets in the stated range. In particular, the polygon condition itself implies both exclusions in the radius condition. There is no assertion for $`n<n_0`$.
