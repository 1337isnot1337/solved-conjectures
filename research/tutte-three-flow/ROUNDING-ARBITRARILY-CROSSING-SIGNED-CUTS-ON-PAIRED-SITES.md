# Rounding arbitrarily crossing signed cuts on paired sites

Let $`G`$ be a four-edge-connected quintic graph. Fix any abstract perfect matching of its $`2r`$ vertices and designate a first and second site in each pair. For a physical cut with shore $`S`$ write $`a_S\in\{0,1,-1\}^r`$ for its signed split-pair row. Record one when only the first site is in $`S`$, minus one when only the second is, and zero otherwise. If $`t_i\in\{1,-1\}`$ is the sign on the first site, put the opposite sign on its mate. The physical imbalance is $`a_S t`$. Rows with $`3\|a_S\|_1\le |\delta S|`$ already pass for every choice of $`t`$. It suffices to test bonds. One may in particular use the pairing already protecting all minimum cyclic cuts. [Minimum-width pairing](A-SIMULTANEOUS-PAIRING-FOR-THE-MINIMUM-CYCLIC-CUTS.md). [Flow criterion and bond separation](CYCLIC-ORDERS-AND-ACTUAL-THREE-FLOW-BOUNDARIES.md#rounding-the-cumulative-divergence).

Suppose the rows remaining to be protected admit an integer reference matrix $`N`$ with the same columns, one row $`n_S`$ per cut, and every square determinant zero or a unit. Let $`h_S\in\{0,1\}`$ be the parity of the sum of the entries of $`n_S`$. If
```math
        3\bigl(h_S+\|a_S-n_S\|_1\bigr)\le |\delta S|+1
```
on every reference row, then **the original graph has a nowhere-zero three-flow**. The physical shore family can have arbitrarily many crossings. In particular taking the actual signed rows as the totally unimodular reference gives the conclusion at all widths.

Indeed the polytope
```math
   0\le y\le1,\qquad
   \lfloor N\mathbf1/2\rfloor\le Ny\le\lceil N\mathbf1/2\rceil
```
contains the all-half vector. Stacking the reference matrix with its negative and the signed coordinate bounds preserves total unimodularity. Every vertex is therefore integral by the full-rank tight equations and Cramer's rule. With $`t=2y-\mathbf1`$ an integral vertex gives $`|n_S t|\le h_S`$. The triangle inequality now gives the claimed bound with the physical rows. The final unit of slack is allowed because $`3a_S t`$ and $`|\delta S|`$ have the same parity. These signs satisfy the integral divergence orientation criterion on the physical graph.

## How many pair columns must resist rounding

Suppose the chosen pairing already protects every physical cut through width $`\lambda`$ for all choices of opposite signs, as in the minimum cyclic pairing theorem. Form the signed matrix only on the remaining bonds that can violate the orientation inequality. If deleting at most $`\lfloor(\lambda-1)/3\rfloor`$ pair columns makes this matrix totally unimodular, the graph has a three-flow. To see this, restore the deleted columns as zeros in the reference. Each row differs from its reference in at most the number of deleted columns. Three times this number plus three is at most $`\lambda+2`$, whereas every tested width is at least $`\lambda+1`$. This suffices for the rounding bound. In particular a counterexample would retain one of the algebraic obstructions below after **every** such column deletion. The permitted number grows with the initially protected width.

## A construction on a branching tree

Label the edges of an arbitrary oriented tree bijectively by the pairs. Any signed row given by a traversal of a simple tree path, recording plus one along an edge's assigned direction and minus one against it, is protected alongside all other such rows. Give the two classes of the tree's vertex bipartition potentials zero and one and let each pair sign be the potential difference along its tree edge. Every traversal telescopes to a difference of endpoint potentials of magnitude at most one. Paths joining arbitrary pairs of leaves can cross one another without a bound on their number. A row which is the sum of $`j`$ signed path traversals has imbalance at most $`j`$ under the same signing. This permits a separate physical allowance of $`3j\le|\delta S|+1`$ at each cut.

## An obstruction from actual failed cuts

Fix the site matching and start with no rows. As long as the collected signed matrix is totally unimodular, apply the rounding construction and test the resulting physical bisection by the orientation criterion. If it fails, adjoin a violated physical bond. Each new bond is distinct even up to complementation since the construction protects every earlier row. Thus the process returns a physical flow or a matrix which fails total unimodularity. In the latter case at most $`r`$ of the actually returned bonds suffice, by taking the rows of a square determinant of absolute value at least two. These bonds can be chosen entirely above the initially protected width when using a minimum-width pairing.

There is a further finite description after algebraic reduction. Write $`A`$ for the matrix of the returned rows and form the binary column matroid of $`[I_r\mid A^{\mathsf T}\bmod2]`$. If this matroid is nonregular, it has one of the two seven-element minors $`F_7,F_7^*`$. If regular, its binary standard representation has a totally unimodular signing, which provides a reference $`N`$ with exactly the support of $`A`$. [Tutte's regular-matroid characterization and signing theorem](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/Gerards%3ATutte_TU-matrices.pdf).

In the regular case, compare the signs of $`A,N`$ on the bipartite incidence graph between rows and columns. If the ratios had product plus one on every cycle, they would be products of vertex signs, by propagating those signs along a spanning forest. Row and column sign switches would then take $`N`$ to $`A`$, making $`A`$ totally unimodular. Hence a shortest cycle with negative product exists, and it has no chord since a chord would split it into two cycles with product negative on one of them. Its induced square submatrix has only two nonzero determinant terms. Those terms cancel for $`N`$, by total unimodularity, and add for $`A`$ by the sign-ratio product. The physical signed determinant on this cycle is therefore plus or minus two. Pivoting a unit entry and deleting its row and column shortens the two-matching cycle until a single entry of magnitude two remains. The original cycle of sites and cuts can be long.

These minors and sign cycles obstruct the chosen rounding certificate. They can occur when other signings or choices of matching do realize a flow. A general proof would need a matching and rounding that accommodate the wider physical cuts in every graph.
