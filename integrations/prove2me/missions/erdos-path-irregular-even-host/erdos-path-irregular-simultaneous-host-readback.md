# A single induced embedding for several path lengths

For each nonnegative integer $`r`$, put $`V_r=\{i\in\mathbb Z:0\le i<r\}`$. All graphs are simple and undirected. Write $`x\sim_F y`$ when $`x`$ and $`y`$ are adjacent in a graph $`F`$.

For every integer $`t\ge 2`$, every integer $`n\ge 0`$, and every graph $`G`$ on $`V_n`$, there exist a positive integer $`m`$, a connected graph $`H`$ on $`V_m`$, and an injection $`f:V_n\to V_m`$ satisfying both conditions below.

**1.** For every $`x,y\in V_n`$,
```math
x\sim_G y\quad\Longleftrightarrow\quad f(x)\sim_H f(y).
```
Thus $`G`$ occurs as an induced subgraph of $`H`$.

**2.** In this same graph $`H`$, for every length
```math
k\in\{2t\}\ \cup\ \{j\in\mathbb Z:1\le j\le 3t-2,\ j\text{ odd}\},
```
every path of length $`k`$ has endpoints of different degrees in $`H`$.

Here a path of length $`k`$ is a sequence $`v_0,\ldots,v_k`$ of pairwise distinct vertices of $`H`$ with $`v_{i-1}\sim_H v_i`$ for each $`1\le i\le k`$. Chords are allowed. The inequality $`\deg_H(v_0)\ne\deg_H(v_k)`$ counts all neighbors of each endpoint in $`H`$ and applies to paths anywhere in $`H`$. Length $`1`$ is included, so adjacent vertices must have different degrees. The upper bound $`3t-2`$ itself is included among the odd lengths exactly when it is odd.

For a specified length with no such path, in particular any $`k\ge m`$, the degree condition for that length is vacuous. The host must always be nonempty with a path joining every pair of vertices. The graph $`G`$ may be disconnected or empty. When $`n=0`$, the empty map gives the required injection.
