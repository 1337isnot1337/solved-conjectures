# Maximum monochromatic clique cover number for three colors

For a nonnegative integer $`n`$, let $`V=\{0,\ldots,n-1\}`$. A **three-coloring** $`\chi`$ assigns one of the colors $`0,1,2`$ to each unordered pair of vertices of $`V`$, with repeated vertices allowed. Only pairs of distinct vertices count as edges, and the values on repeated pairs play no role.

A **monochromatic clique cover** of $`\chi`$ is a finite set $`\mathcal C`$ of subsets of $`V`$. Each member has at least two vertices, and all edges within that member have the same color. Different members may have different colors. For every pair of distinct vertices, at least one member of $`\mathcal C`$ contains both vertices. An edge may be covered more than once. The **cover number** $`\kappa(\chi)`$ is the least possible value of $`|\mathcal C|`$.

**Theorem.** There exists a nonnegative integer $`N`$ such that for every integer $`n \ge N`$, both of the following hold.

- Every three-coloring $`\chi`$ on $`n`$ vertices satisfies $`\kappa(\chi)\le \left\lfloor 2n^2/5\right\rfloor+5`$.
- There exists a three-coloring $`\chi`$ on $`n`$ vertices for which $`\kappa(\chi)=\left\lfloor 2n^2/5\right\rfloor+5`$.
