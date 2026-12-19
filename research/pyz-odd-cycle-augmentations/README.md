# The augmented pentagon and simultaneous bipartite links

**New proof, 11 December 2026.** The [alternating checksum construction](PROOF.md)
gives density at least $`1/(728r)`$ with every link bipartite. This gives the
requested order for the augmented pentagon and every fixed three-chromatic graph.
See the [source comparison and self-audit](REVIEW.md) and [finite checks](verify_checksum.py).
The argument below is the earlier partial approach. The proof uses its ordered-set
lemma and bypasses its sufficient product condition.

## Earlier product approach

[Issue #1356](https://github.com/1337isnot1337/solved-conjectures/issues/1356) · [Source and scope](SOURCES.md) · [Finite checks](verify.py)

**Partial result, 11 December 2026.** The [question of Pikhurko, Yang and Zhu](https://arxiv.org/pdf/2610.11757v2#page=23) asks for the order of the Turán density of the five-cycle with the same set of $`r-2`$ new vertices added to each edge. The upper bound is $`1/r`$. I give a reduction to a product of families with bipartite links, and a product construction with a bound independent of the number of factors. Its dependence on the maximum local uniformity is still too costly.

## A sufficient condition

Call a family of $`j`$-sets good if fixing any $`j-2`$ vertices leaves a bipartite graph of allowed pairs. For $`j=0,1`$ impose no condition. Given ordered, disjoint finite sets $`V_i`$ and integers $`0\le j_i\le |V_i|`$, consider

```math
\mathcal P = \prod_{i=1}^d \binom{V_i}{j_i}.
```

A subfamily is sectionwise good if, on fixing all coordinates except one, that coordinate ranges over a good family. Write $`b(L)`$ for the infimum, over all such products with $`j_i\le L`$, of the maximum density of a sectionwise good family.

**Transfer.** If $`b(L)\gg 1/L`$ then the answer to Open Problem 6.1 is $`\Theta(1/r)`$. This would give the same order for every fixed 3-chromatic graph with a common stem.

Indeed take $`L=\lceil 10\log r\rceil`$ and $`q=\lceil 4r/L\rceil`$ for large $`r`$. Assign each vertex independently to one of $`q`$ fibres labelled by the residues modulo $`q`$. Reject any $`r`$-set using a fibre more than $`L`$ times. A fixed set is rejected with probability at most

```math
q\binom{r}{L}q^{-L}\le q(e/4)^L=o(1).
```

For each surviving occupancy vector choose a sectionwise good family of density at least $`b(L)`$. Keep only one most frequent value of the sum of all the fibre labels in an edge, calculated modulo $`q`$. Some choice gives density at least $`(1-o(1))b(L)/q`$ for any ground set of size at least $`r`$.

In a link the two missing labels must sum to a fixed residue $`s`$. On labels the map $`z\mapsto s-z`$ is an involution. Two-element orbits give bipartite pieces. In a fixed-point fibre both missing vertices are in that fibre, so the occupancy vector and all other coordinates are fixed. Sectionwise goodness gives a bipartite piece there too. These pieces have disjoint vertex sets. The upper bound follows from the homomorphism to an augmented triangle and the triangle bound, as in the source.

## A product bound

For every $`L\ge 2`$,

```math
b(L)\ge 2^{1-L}.
```

The point is that the exponent is independent of $`d`$. Even infinitely many possible product lengths in the infimum cost no further factor.

**Ordered sets.** First let $`B_1,\ldots,B_{j-1}`$ be arbitrary binary functions on one ordered vertex set. Admit $`x_1\lt\cdots\lt x_j`$ if

```math
B_p(x_p)\ne B_p(x_{p+1})\quad(1\le p\lt j).
```

This family is good. To see this, fix a stem $`d_1\lt\cdots\lt d_{j-2}`$ and number the gaps by $`g=0,\ldots,j-2`$, counting the stem points to the left. Write $`b_g=B_{g+1}`$. Inside one gap the cut $`b_g`$ works. For a pair in gaps $`g\lt h`$, its left member must have bit $`R_g=1-b_g(d_{g+1})`$ and its right member must have bit $`L_h=1-b_h(d_h)`$. Every intervening gap $`g\lt i\lt h`$ must satisfy $`L_i\ne R_i`$ by the test on consecutive stem points.

Choose flips modulo two by $`u_0=0`$ and

```math
u_{g+1}+u_g=1+R_g+L_{g+1}.
```

Summing along the intervening gaps gives $`u_g+u_h=1+R_g+L_h`$ whenever the cross pair is allowed. Thus $`b_g(x)+u_g`$ colours the entire link properly.

**Coupling the tests.** Work in a field of order $`Q=2^m`$ with a nonzero binary linear functional $`\lambda`$. For each coordinate $`i`$ and each $`p\lt j_i`$ choose an independent random vertex labelling $`X_{i,p}`$ by uniform field elements, independently at all vertices. For a tuple with increasing entries $`x_{i,1},\ldots,x_{i,j_i}`$ impose one equation for each position $`p`$ that occurs as a comparison,

```math
\lambda\left(
\prod_{i:\ j_i\gt p}
\big(X_{i,p}(x_{i,p})+X_{i,p}(x_{i,p+1})\big)
\right)=1.
```

Fix all coordinates except $`i`$. At each applicable position the product of other factors is a fixed multiplier $`c_p`$. The corresponding bit function is $`B_p(x)=\lambda(c_p X_{i,p}(x))`$. Other tests either pass or empty the section. The ordered-set argument therefore applies to every section.

For any fixed tuple each of the $`d_p`$ factors at a position is independently uniform. Conditional on all but one factor being nonzero, their product times the remaining factor is uniform. Hence the probability of that test passing is $`\tfrac12(1-1/Q)^{d_p-1}`$. Different positions are independent. Let $`Q`$ tend to infinity for each fixed product. The maximum density is at least the limit of these expectations, giving the bound.

## What is missing

The transfer uses the first checksum of Pikhurko, Yang and Zhu. It requires no common finite colouring of the factors. The estimate above handles an arbitrary number of small fibres, but its exponential loss in $`L`$ falls short of the desired reciprocal loss. In particular this calculation does not improve the asymptotic bound in the source. A promising question is whether tests at nonconsecutive positions can share one bit without creating a five-cycle in a link.

The script tests actual small ordered hypergraphs, the two-type graph on the gaps through uniformity 16, and a two-coordinate example over the field of order four. These are checks on the argument. No independent review or Lean verification is claimed.
