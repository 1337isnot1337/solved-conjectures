# An induced embedding for a prescribed even path length

For each nonnegative integer $`r`$, write $`V_r=\{i\in\mathbb Z:0\le i<r\}`$. All graphs are simple and undirected.

Let $`k\ge 2`$ be any even integer, let $`n\ge 0`$ be any integer, and let $`G`$ be any graph on $`V_n`$. Then there exist a positive integer $`m`$, a connected graph $`H`$ on $`V_m`$, and an injection $`f:V_n\to V_m`$ with the following properties.

**1.** The image of $`G`$ is an induced subgraph of $`H`$. For every $`x,y\in V_n`$,
```math
x\sim_G y \quad\Longleftrightarrow\quad f(x)\sim_H f(y),
```
where $`\sim`$ denotes adjacency.

**2.** For every sequence $`v_0,\ldots,v_k`$ of pairwise distinct vertices of $`H`$ with $`v_{i-1}\sim_H v_i`$ for $`1\le i\le k`$,
```math
\deg_H(v_0)\ne\deg_H(v_k).
```
These paths have exactly $`k`$ edges and may have chords. Each degree counts all neighbors in $`H`$. The condition applies throughout $`H`$, including paths that meet or lie outside the image of $`G`$.

The host $`H`$ may depend on $`k`$ and $`G`$. It must be nonempty and every pair of its vertices must be joined by a path, even when $`G`$ is disconnected or $`n=0`$. For $`n=0`$ the injection is empty. If $`H`$ has no path of length $`k`$, in particular if $`k\ge m`$, the degree condition holds vacuously.
