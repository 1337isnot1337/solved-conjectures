# Possible exceptional quadrics in mass space

Consider the normalized signed complex planar equations in https://github.com/1337isnot1337/solved-conjectures/issues/3048 for any $`N\ge3`$. A mass equation below is homogeneous, and rank means the rank of its symmetric coefficient matrix. Finiteness generically on that equation means finiteness on a nonempty Zariski open subset. This permits further exceptional subsets.

**Theorem.** Let $`F`$ be a real quadratic form of rank at least three whose zero set contains a strictly positive mass vector. If the geometric generic fibre over $`F=0`$ is infinite, then up to a nonzero scalar

```math
 F=\sum_{\{i,j\}\in E_+}m_im_j-\sum_{\{i,j\}\in E_-}m_im_j.
```

Both edge sets are nonempty. Their union is a triangle-free simple graph, and every connected component containing an edge has just one sign.

Consequently the planar equations are generically finite on **every such quadric of rank three or five**. In rank four they are generically finite except possibly on relations

```math
 \left(\sum_{i\in A}m_i\right)\left(\sum_{i\in B}m_i\right)
 =
 \left(\sum_{i\in C}m_i\right)\left(\sum_{i\in D}m_i\right)
```

for pairwise disjoint nonempty sets $`A,B,C,D`$. No claim of infinitude is made for these relations.

## Restrictions to three and four coordinates

A quadratic form of rank at least three is irreducible even over the complex numbers, since the product of two linear forms has rank at most two. Assume its geometric generic fibre is infinite. Restrict $`F`$ to any three coordinates by setting all others to zero. If this restriction is nonzero, it is precisely the least coefficient in the test at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/triple-faces.md .

The quartics and sextics in that test have no irreducible factors of degree one or two. For a quartic, invert the coordinates on the torus and absorb the three signs into the variables. Up to a unit this gives the quadratic with matrix $`2I-J`$ in three variables, where every entry of $`J`$ is 1. This matrix is nonsingular, so the quadratic is irreducible. Inversion preserves irreducibility on the torus, and no coordinate divides the quartic. For a sextic regard it as a quadratic in $`X_k`$. Its leading and constant coefficients are relatively prime. The rational function

```math
 \frac{(X_iX_j)^3}{(X_i+X_j)(X_i+\omega X_j)^3}
```

has order three at $`X_i=0`$ and therefore is not a square. Irreducibility follows over the fraction field and then over the polynomial ring.

Thus each nonzero three-coordinate restriction of $`F`$ is a scalar times the product of two nonempty subset sums. In particular coefficients of any two monomials using at most three labels between them have the same sign. If a square occurred, comparison to that square would give the same sign on every term, contradicting the positive zero. So there are no squares. In the product of two subset sums the two index sets must now be disjoint, or a square would occur. It follows that the coefficient graph has no triangle, and that edges meeting at a vertex have equal coefficients. The coefficient is therefore constant on each component. Positivity of a zero requires components of both signs.

Compare an edge of coefficient $`a`$ in one component with an edge of coefficient $`b`$ in another. The restriction to their four labels is just $`a m_i m_j+b m_k m_l`$. It is the least coefficient in the four-label test at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/four-label-relations.md . Its Newton polytope is a segment of primitive direction $`(1,1,-1,-1)`$. The test forces $`-b/a`$ to have a positive odd power equal to $`1`$ or $`-1`$. Hence $`|b|=|a|`$. This proves the graph description.

## Low ranks

After removing isolated labels, rank is the sum of the ranks of the component adjacency matrices. Each has rank at least two because of any edge. None has rank three. Indeed a real symmetric matrix of rank three has a nonzero principal minor of order three, as the sum of these minors is the product of its three nonzero eigenvalues. In a simple graph a nonzero such minor requires a triangle. With at least two components this excludes total ranks three and five.

Total rank four requires exactly two components of rank two, of opposite signs. Each is complete bipartite. To see this, choose an edge $`ij`$ of the component. The two corresponding rows of the adjacency matrix are independent and span its row space. Reading the entries in columns $`i,j`$ shows that each other row is one of the two rows, their sum, or zero. The sum would give a triangle and zero would give an isolated vertex. The two row classes are therefore the parts of a complete bipartite graph. Expanding their edges gives precisely the stated product relation.
