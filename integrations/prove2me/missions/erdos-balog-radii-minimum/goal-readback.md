# Minimum number of distinct circumradii

Let $`P`$ be a finite set in the real Euclidean plane $`\mathbb C`$. Call $`P`$ admissible if no line contains all its points and no circle contains all its points. Collinear or concyclic proper subsets are allowed.

Let $`R(P)`$ consist of all real numbers $`r>0`$ for which there exist three distinct noncollinear points $`x,y,z\in P`$ and a center $`c\in\mathbb C`$ with

```math
|x-c|=|y-c|=|z-c|=r.
```

The center need not belong to $`P`$. Each radius is counted once, regardless of how many triples or circles yield it. If there are no such triples, $`R(P)`$ is empty.

For each integer $`m\ge 0`$, put

```math
\delta(m)=
\begin{cases}
1 & \text{if }3\mid m\text{ or }m\equiv 5\pmod 6,
\\ 0 & \text{otherwise},
\end{cases}
\qquad
M(m)=\max\left\{0,\left\lfloor\frac{m+1}{2}\right\rfloor-\delta(m)\right\}.
```

There exists a nonnegative integer $`n_0`$ such that for every integer $`n\ge n_0`$, with $`m=\max\{n-1,0\}`$, both of the following hold.

**Lower bound.** For every admissible $`P`$ with exactly $`n`$ points, $`R(P)`$ is finite and $`|R(P)|\ge M(m)`$.

**Attainment.** There exists an admissible $`P`$ with exactly $`n`$ points for which $`R(P)`$ is finite and $`|R(P)|=M(m)`$. The set may depend on $`n`$.

No assertion is made for $`n<n_0`$.
