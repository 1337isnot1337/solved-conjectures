Let $`\mathbb N=\{0,1,2,\ldots\}`$, $`V_n=\{i\in\mathbb N:i<n\}`$, and $`L(n)=\log_2(\log_2 n)`$ for $`n\in\mathbb N`$. In the real expressions below, integers and natural numbers are viewed as real numbers. Use $`\log_2 x=\ln|x|/\ln 2`$ for $`x\ne 0`$, $`\log_2 0=0`$, and $`x/0=0`$.

For every real $`c>0`$ and every function $`\rho:\mathbb N\to\mathbb Z`$ satisfying
```math
\lim_{n\to\infty}\frac{\rho(n)L(n)}{n}=c,
```
there exists a function $`f:\mathbb N\to\mathbb N`$ with the following two properties.

First, there exists $`N\in\mathbb N`$ with $`N\ge 3`$ such that for every $`n\in\mathbb N`$ with $`n\ge N`$, both assertions below hold. For this $`n`$, call a graph $`G`$ admissible if it is a connected simple undirected graph on $`V_n`$ and
```math
1\le n,\qquad 0\le \rho(n)\le\binom{n-1}{2},\qquad
|E(G)|=n-1+\rho(n).
```
The bounds on $`\rho(n)`$ and the edge count equality are in $`\mathbb Z`$. For $`S\subseteq V_n`$, $`G[S]`$ is the graph on $`S`$ containing exactly the edges of $`G`$ with both ends in $`S`$. A tree is a nonempty connected acyclic graph.

1. For every admissible $`G`$ there exists $`S\subseteq V_n`$ such that $`G[S]`$ is a tree and $`|S|\ge f(n)`$.
2. There exists an admissible $`G`$ such that for every $`S\subseteq V_n`$, if $`G[S]`$ is a tree then $`|S|\le f(n)`$.

Second, the same function $`f`$ satisfies
```math
\lim_{n\to\infty}\frac{f(n)}{L(n)}=2+\frac{2}{c}.
```

Both limits are along the natural numbers. For each displayed limit with terms $`a_n`$ and value $`b`$, for every real $`\varepsilon>0`$ there exists $`M\in\mathbb N`$ such that every $`n\in\mathbb N`$ with $`n\ge M`$ satisfies $`|a_n-b|<\varepsilon`$.
