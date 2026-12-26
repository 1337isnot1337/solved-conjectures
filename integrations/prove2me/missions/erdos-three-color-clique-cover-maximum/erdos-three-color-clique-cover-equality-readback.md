# Equality in the three-color clique cover bound

For a nonnegative integer $`n`$, let $`V=\{0,\ldots,n-1\}`$. A **three-coloring** $`\chi`$ assigns one of the colors $`0,1,2`$ to each unordered pair of vertices of $`V`$, with repeated vertices allowed. Only pairs of distinct vertices count as edges, and the values on repeated pairs play no role.

A **monochromatic clique cover** of $`\chi`$ is a finite set $`\mathcal C`$ of subsets of $`V`$. Each member has at least two vertices, and all edges within that member have the same color. Different members may have different colors. For every pair of distinct vertices, at least one member of $`\mathcal C`$ contains both vertices. An edge may be covered more than once. The **cover number** $`\kappa(\chi)`$ is the least possible value of $`|\mathcal C|`$.

A coloring has **pentagon form** if there exist a partition of $`V`$ into five nonempty parts $`V_0,V_1,V_2,V_3,V_4`$ in that cyclic order and a bijective naming of the three colors as green, red and blue with all the following properties.

- The sizes of any two parts differ by at most one.
- Every edge within a part is green.
- Between two distinct parts, every edge that is not green is red if the parts are consecutive in the cyclic order and blue otherwise.
- For every pair of distinct parts, the green edges between them form a matching. In other words, each vertex has at most one green neighbor in each other part.
- No three vertices from three distinct parts form a green triangle.

**Theorem.** There exists a nonnegative integer $`N`$ such that for every integer $`n \ge N`$ and every three-coloring $`\chi`$ on $`n`$ vertices, $`\kappa(\chi)=\left\lfloor 2n^2/5\right\rfloor+5`$ if and only if $`\chi`$ has pentagon form.
