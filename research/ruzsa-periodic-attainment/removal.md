# A sufficient penalty for solutions

This gives estimate (C) of [Theorem A](criterion.md) for $t\ge3$. We include a quantitative version of the cycle argument for arithmetic removal to make the dependence on the input explicit. See [Král', Serra and Vena](https://arxiv.org/abs/0804.4847) for the graph method. No improvement to graph removal bounds is intended here.

Take rational $`0\lt\varepsilon\le1`$ and set

```math
 \eta=\varepsilon/2,\qquad \beta=\frac{\varepsilon}{2At},\qquad
 d=\frac{\beta}{3t},\qquad
 \alpha=\min\left(\frac{\beta}{3},\frac{(d/2)^t}{2t}\right).
```

Starting at $s=1$, iterate $`s\mapsto s\,2^{2s}`$ a total of $`\lceil t/\alpha^5\rceil`$ times. For the resulting $s$ put

```math
 \tau=\frac{\beta}{6ts},\qquad
 \sigma=\frac12\left(\frac{\tau(d/2)^t}{2}\right)^t,\qquad
 P(\varepsilon)=\left\lceil\frac1{\eta^t\sigma}\right\rceil.
```

## Partite cycle removal

Take $t$ vertex classes of size $m$ with bipartite graphs between consecutive classes in cyclic order. We count cycles as tuples with one vertex in each specified class. If there are at most $\sigma m^t$ such tuples, one can destroy them all by deleting at most $\beta m^2$ edges.

Here is the proof. For nonempty cells $X,Y$ in neighboring classes call the pair regular if all subsets of relative size at least $\alpha$ in each cell induce a density within $\alpha$ of the pair density. There are partitions of each class into at most $s$ nonempty cells for which the sum of $`|X|\,|Y|/m^2`$ over irregular neighboring pairs is at most $\alpha$.

Indeed start with one cell per class. Use the energy given by the sum over all neighboring pairs of cells of their weight $`|X|\,|Y|/m^2`$ times their squared density. It is at most $t$ and cannot decrease under refinement, by averaging squares. When the irregular weight exceeds $\alpha$, choose a witnessing rectangle in each irregular pair. Split each cell simultaneously according to membership in all its witness subsets. With at most $u$ cells per class this produces at most $`u\,2^{2u}`$ per class. Each irregular pair contributes an energy increase greater than its weight times $\alpha^4$, by the variance on the witness rectangle of relative size at least $\alpha^2$ and density deviation greater than $\alpha$. Thus the energy rises by more than $\alpha^5$ at every such step, proving the claim.

Delete all edges of irregular pairs, of pairs with density below $d$, and of pairs meeting a cell of size below $\tau m$. These cost at most

```math
 (\alpha+td+2ts\tau)m^2\le\beta m^2.
```

If a cycle survives, its $t$ cells are large and all required pairs are regular and dense in the original graph. To count cycles there, choose the vertices in class order. For each future vertex keep its candidates adjacent to the neighbors already chosen. Require that the choice at each step retain at least a fraction $d/2$ of the current candidates in each future neighboring cell. Every candidate set so far has size at least $(d/2)^t$ times its original cell size. For each future neighbor at most a fraction $\alpha$ of the entire current cell can fail this requirement, by regularity and $`\alpha\le d/2`$. There are at most $t$ such requirements. This leaves at least $`(d/2)^t/2`$ times the current cell size as choices at every step. Hence there were at least $`2\sigma m^t`$ cycles, a contradiction.

## Labels and the equation

Suppose $`T(f)\le1/P(\varepsilon)`$. Let $`S=\{x:f(x)\ge\eta\}`$. Then $`T(1_S)\le\eta^{-t}T(f)\le\sigma`$. Choose integers $b_i$ with $`\sum_i b_i=b`$. Label every class by $G_m$. In layer $i$ join $x$ in class $i$ to $`x+a_i y-b_i`$ in the next class for all $y\in S$. Use a single edge for coincident choices but retain the possible labels $y$.

Every cycle gives a solution in $S$ by choosing one label on each edge. A solution and a starting vertex determine a cycle. The cycle count is therefore at most $`m\cdot m^{t-1}T(1_S)`$. Perform the deletion above. Drop a label $y$ from $S$ if at least $m/t$ of its $m$ edges in some layer were deleted. Each edge has at most $|a_i|\le A$ labels, so at most $`At\beta m`$ labels are dropped overall.

The remaining set $B$ is free. Otherwise, among the $m$ cycles obtained by varying the starting vertex of a surviving solution, fewer than $m/t$ starting points can be spoiled in any one layer. Some cycle survives all layers, which contradicts the deletion. Finally

```math
 \mu(1_{G_m\setminus B}f)\le\eta+At\beta=\varepsilon.
```

This proves (C). Repeated entries present no issue since the layers are distinct.
