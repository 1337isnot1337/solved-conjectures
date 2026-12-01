# Vertex labels from bounded-degree polynomials

A construction can use a nonlinear vertex label to distinguish coordinates. For polynomial labels of fixed degree with coefficients in a fixed finite abelian group, this still cannot give a fixed asymptotic excess above one half.

Let $A$ be a finite abelian group, written additively, and fix a nonnegative integer $d$. Allow a label
```math
F(x)=\sum_{I\subseteq [n],\, \lvert I\rvert\le d} a_I \prod_{i\in I}x_i,
\qquad a_I\in A.
```
A product of bits is zero or one and its multiplication of a group element means taking zero or one copy. Let $M$ be any edge set whose selector in each direction uses the two endpoint labels in order from bit zero to bit one. The selector may vary with direction.

**Proposition.** For every $\eta>0$ there is a threshold depending only on $d$, $\lvert A\rvert$ and $\eta$ such that for every larger dimension $n$, every square-free graph $H$ satisfies
```math
e(H)\le (1/2+\eta)n2^{n-1}
  +3\lvert M\setminus E(H)\rvert+\lvert E(H)\setminus M\rvert.
```
In particular, any such square-free model has asymptotic upper density at most one half. The same holds for square-free graphs differing from these models on a vanishing fraction of the cube edges. The coefficients and the selectors can change arbitrarily with $n$.

## Decomposition into coordinate slices

Say that the coefficients at degree $s$ are symmetric when $a_I$ depends only on $s=\lvert I\rvert$ for sets $I$ of that size. Fix an integer $r\ge2$ and $\delta>0$. The following claim is uniform over the polynomial coefficients.

Suppose the coefficients at degrees greater than $j$ are symmetric, where $0\le j\le d$. For all sufficiently large cube dimensions the cube edges admit an edge-disjoint collection of coordinate subcubes of dimensions at least $r$. The collection covers at least a fraction $1-\delta$ of the cube edges, and the label in each subcube depends only on the weight of its free coordinates. Different subcubes may contain common vertices.

Induct on $j$. If $j=0$, all the coefficients are symmetric and the whole cube is one such subcube when the dimension is at least $r$.

For the induction step, let $m\ge j$ be a threshold for the claim at $j-1$ with error $\delta/2$. Color the $j$-subsets of the coordinates by their coefficient in $A$. By finite multicolor hypergraph Ramsey, there is an integer $R$ such that any $R$ coordinates contain $m$ coordinates with all their $j$-subsets the same color. Remove disjoint such $m$-sets iteratively, leaving fewer than $R$ coordinates. For each selected block, consider all slices obtained by fixing the other bits.

In any one slice with free block $B$, the new coefficient of a given monomial supported on $I\subseteq B$ is the sum of $a_{I\cup J}\prod_{h\in J}x_h$ over $J$ disjoint from $B$. For $\lvert I\rvert\ge j$, the term with empty $J$ is constant at each degree, by the choice of $B$ at degree $j$ and by the original symmetry at larger degrees. For nonempty $J$, the original degree is greater than $j$, so these terms also depend on $I$ only through its size. The restricted polynomial therefore has symmetric coefficients at all degrees at least $j$.

Apply the induction hypothesis inside every slice. Within a block these slices are vertex-disjoint and across blocks their edge directions are disjoint. Thus there is no repeated edge in the resulting collection. The fraction of cube edges in the leftover directions is at most $R/n$. The induction loses at most a fraction $\delta/2$ of the remaining edges. For $n\ge 2R/\delta$, the total uncovered fraction is at most $\delta$.

## Applying the slice bound

Apply the decomposition at $j=d$. In a good slice of dimension $k\ge r$, the two label values on an edge depend only on the weight of its other free bits, so the model obeys the [single-block rule](block-weight-bound.md). Its square-free comparison graph in that slice has at most a fraction $1/2+1/(2r)$ of the cube edges there, plus the edge discrepancy terms in the proposition. The errors can be summed directly along the edge-disjoint slices. In the uncovered directions and edges of total fraction at most $\delta$, bound the retained fraction by one. The base proportion is then at most $1/2+1/(2r)+\delta/2$. Choosing $r$ and $\delta$ so that the last two terms sum to at most $\eta$ proves the proposition.

The argument includes high-rank quadratic labels over binary vectors and fixed-degree labels over any finite field, using the additive group of the field. The Ramsey thresholds grow with the degree and label space. This proof gives no bound for arbitrary degree or arbitrary labels with three or more values. A counterexample built via bounded-degree labels would have to leave every fixed degree and group-size regime, or use edge information outside the endpoint labels.
