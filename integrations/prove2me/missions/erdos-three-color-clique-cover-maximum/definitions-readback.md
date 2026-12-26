# Monochromatic clique covers and pentagon form

For any integer $`n \ge 0`$, let $`V = \{0,\ldots,n-1\}`$. A three-coloring $`\chi`$ assigns a color from $`\{0,1,2\}`$ to every unordered pair of vertices in $`V`$, allowing repetition. Values on pairs of the form $`\{x,x\}`$ are ignored. Write $`\chi(x,y)`$ for the color of the edge joining distinct vertices $`x`$ and $`y`$.

A **monochromatic clique cover** of $`\chi`$ is a finite set $`\mathcal C`$ of subsets of $`V`$ with the following properties.

- Each $`K \in \mathcal C`$ has at least two vertices, and there is a color $`c_K`$ such that $`\chi(x,y)=c_K`$ for every two distinct vertices $`x,y \in K`$. The color may vary from clique to clique.
- For every two distinct vertices $`x,y \in V`$, some $`K \in \mathcal C`$ contains both. An edge may belong to several cliques.

The **cover number** $`\kappa(\chi)`$ is the minimum of $`|\mathcal C|`$ over all monochromatic clique covers of $`\chi`$.

For a map $`p\colon V \to \{0,1,2,3,4\}`$, the **size of part** $`i`$ is $`|V_i|`$, where $`V_i=\{x \in V : p(x)=i\}`$.

The coloring $`\chi`$ has **pentagon form** if there exist a surjective map $`p`$ as above and a permutation $`\sigma`$ of $`\{0,1,2\}`$ satisfying all the conditions below. Call the colors $`\sigma(0),\sigma(1),\sigma(2)`$ green, red and blue, respectively. Arrange the five nonempty parts in the cyclic order $`V_0,V_1,V_2,V_3,V_4,V_0`$.

- For every $`i,j \in \{0,1,2,3,4\}`$, we have $`|V_i|\le |V_j|+1`$.
- Every edge within a part is green.
- Every edge between consecutive parts is green or red. Every edge between distinct nonconsecutive parts is green or blue.
- For each pair of distinct parts, the green edges joining them form a matching. Each vertex has at most one green neighbor in each other part.
- No green triangle has its three vertices in three distinct parts.
