Let $`\mathbb N=\{0,1,2,\ldots\}`$. For $`n\in\mathbb N`$, define the real number
```math
L(n)=\log_2(\log_2 n),
```
where $`n`$ is viewed as a real number. At both occurrences the real logarithm has the convention $`\log_2 0=0`$ and $`\log_2 x=\ln|x|/\ln 2`$ for $`x\ne 0`$.

For $`n\in\mathbb N`$ put $`V_n=\{i\in\mathbb N:i<n\}`$. Given $`r\in\mathbb Z`$, let $`\mathcal G(n,r)`$ consist of precisely the simple undirected graphs $`G`$ on $`V_n`$ for which
```math
1\le n,\qquad 0\le r\le\binom{n-1}{2},\qquad
G\text{ is connected},\qquad |E(G)|=n-1+r.
```
The upper bound on $`r`$ uses natural subtraction $`\max(n-1,0)`$ in the binomial coefficient, and the comparison with $`r`$ is in $`\mathbb Z`$. The edge count equality is in $`\mathbb Z`$, including the subtraction on its right.

For $`S\subseteq V_n`$, let $`G[S]`$ have vertex set $`S`$ and all edges of $`G`$ with both ends in $`S`$. It is a tree if it is nonempty, connected and acyclic. Its order is $`|S|`$.

For $`n,k\in\mathbb N`$ and $`r\in\mathbb Z`$, $`k`$ is a minimax order for $`(n,r)`$ if and only if both of the following conditions hold.

1. For every $`G\in\mathcal G(n,r)`$ there exists $`S\subseteq V_n`$ such that $`G[S]`$ is a tree and $`k\le |S|`$.
2. There exists $`G\in\mathcal G(n,r)`$ such that for every $`S\subseteq V_n`$, if $`G[S]`$ is a tree then $`|S|\le k`$.
