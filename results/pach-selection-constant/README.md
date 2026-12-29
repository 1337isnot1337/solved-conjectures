# The order of growth of Pach's selection constant

Claude and Cinna Davis · 27 December 2026

Take $`d+1`$ sets of $`n`$ points in $`\mathbb R^d`$ and give each set its own colour. János Pach [proved](https://doi.org/10.1016/S0925-7721(97)00022-9) in 1998 that one can keep a fixed fraction $`c_d`$ of every set so that all simplices with one vertex of each colour have a common point. How large can this fraction be? The best value $`c_d^{\sup}`$ is called Pach's selection constant.

Two estimates were known.

- Roman Karasev, Jan Kynčl, Pavel Paták, Zuzana Patáková and Martin Tancer [proved](https://arxiv.org/pdf/1403.8147#page=2) that $`c_d^{\sup}\le e^{-(1/2-o(1))d\ln d}`$.
- Jacob Fox, János Pach and Andrew Suk [proved](https://arxiv.org/pdf/1502.01730#page=5) that $`c_d^{\sup}\ge2^{-O(d^2\log d)}`$.

[Jonathan Tidor and Hung-Hsun Hans Yu, Corollary 1.5](https://arxiv.org/pdf/2407.20221#page=4) make the product bound for dense semialgebraic hypergraphs explicit in the total degree. The bounds for the first $`k-1`$ parts allow constants depending on dimension and uniformity. The last part has an absolute constant. Pach’s question needs quantitative dependence on the dimension for every colour at once.

**The upper estimate has the right order.** With $`D=d+1`$, for every $`d\ge1`$,

```math
c_d^{\sup}\ \ge\ \frac{e^{-D}}{8D^2}\,(1+40D^2)^{-D}\ =\ e^{-(2+o(1))\,d\ln d}.
```

So $`\ln(1/c_d^{\sup})=\Theta(d\ln d)`$. Every limit point of $`\ln(1/c_d^{\sup})/(d\ln d)`$ as $`d\to\infty`$ lies in $`[1/2,2]`$. Whether the ratio converges and what its limit would be remain open.

The same bound holds for $`d+1`$ probability measures on $`\mathbb R^d`$ in place of finite sets.

## Idea

Add a last coordinate 1 to every point. A simplex then becomes a cone spanned by $`D`$ vectors, one of each colour.

1. A linear change of coordinates and rescaling turn the vectors into unit vectors in a balanced position. There a random choice of one vector of each colour has $`\mathbb E\det^2\ge e^{-D}`$. This uses theorems of Forster and Gurvits.
2. Discard a small part of each colour so that the largest determinant on the rest hardly changes when a little more is removed. Cut each colour into at most $`(1+40D^2)^D`$ small cells and drop the light ones. Some choice $`u_1,\dots,u_D`$ from the remaining cells has a determinant of at least $`\frac56`$ of the maximum.
3. Write all vectors in the basis $`u_1,\dots,u_D`$. Because the determinant is nearly maximal, exchanging several $`u_i`$ at once cannot increase it by more than the factor $`\frac65`$. A lemma on cyclic products of matrix entries turns this into bounds for the coordinates after the axes are rescaled suitably.
4. In the rescaled coordinates the cells of $`u_1,\dots,u_D`$ are so small that one vector $`q`$ lies in every cone with one generator in each cell. This gives the common point.

The number of cells gives the factor of order $`D^{-2D}`$. The proof of Fox, Pach and Suk is different. It starts from a point that lies in at least a $`1/(d+1)!`$ fraction of all simplices and applies a density theorem for semialgebraic hypergraphs.

## Proof

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pach-selection-constant/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pach-selection-constant/REVIEW.md).

**Lean status:** full. Theorem 1, Corollary 2, the lemmas, Remark 1 and the diagonal scaling bounds of Remark 2 under the determinant hypothesis are [formalized in Lean](FORMALIZATION.md), and no published theorem is assumed there. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3305).
