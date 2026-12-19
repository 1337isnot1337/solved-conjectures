# What the 51 vertices outside a square determine

[Conway's 2017 Problem 2](https://oeis.org/A248380/a248380.pdf#page=1) · [Issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Claim audits and prior work](AUDIT.md) · [Rigidity proof](RIGIDITY.md) · [Cap witnesses](FOREST.md) · [Finite checks](check.py)

**Partial results, 12 December 2026.** Let $`F`$ be the graph on the 51 vertices outside the closed neighborhoods of the four corners of an induced square in a hypothetical $`\mathrm{srg}(99,14,1,2)`$. We use the same symbols for graphs and adjacency matrices. The [prior reconstruction by mxym](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/square-exterior.md) tests proposed exteriors by searching for binary contact rows. Here we obtain the following restrictions from $`F`$ alone.

* [The ordinary sites touching a cap induce a forest](FOREST.md) at every square, with at most six edges. The count also checks [mxym’s earlier exclusion of four marks](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/square-profiles.md#a-square-cannot-have-a-marked-two-step-path-at-every-corner). The degree vector of $`F`$ and its adjacency give the exact number of those forest edges.
* [Two inequalities for the global induced counts](CENSUS.md) each separate nonnegative integer solutions of the order-ten count equations, including the 48 retained linear cuts. The archived Davis point survives both.
* The characteristic polynomial of the graph induced on the 44 neighbors of the square outside its corners is forced. We determine both multiplicities of full-graph eigenvectors supported there. The formulas include rank loss.
* A contact lattice has a forced index factor of 2,880. At full rank its index also has a power of seven controlled by the Seidel rank. An [exact product](PRODUCT.md) expresses the index using the two complementary exterior matrices and the overlap of their integral kernels modulo seven. Both the rank and the full-rank index can be read from $`F`$.
* **If the contact lattice has rank 44 and index 20,160, the exterior determines the entire graph with its distinguished square up to an isomorphism fixing every labeled exterior point.** In particular, every automorphism of this exterior extends to a full graph automorphism preserving the square. The proof uses a restriction on level-seven orthogonal matrices that also holds independently of the square hypothesis.
* A [second sufficient condition](GLUE.md) proves uniqueness if $`3I-F`$ has rank 41 with nonzero Smith product 2,205 and one unpaired cap has nonadjacent witnesses. At least 502 squares have the witness property by the cited prism bound. The proof uses an [integral comparison of two Euclidean representations](COMPARISON.md) and an obstruction to changing the gluing at five.
* [Alternating sums around the square](NEIGHBORS.md) define a lattice neighbor with no new scaled dual vectors through squared length 16. An average over the 2,079 squares bounds the next shell using three counts in the original lattice.

We have no argument that a graph must have a square meeting either sufficient condition. No exterior is asserted to exist. The question of existence remains open here. The arguments use no graph symmetry or assumption on either translated-lattice minimum.

## 1. An exterior calculation

Let $`S`$ be a four-cycle. Each edge has a unique third vertex on a triangle, its cap. All four caps are distinct and each sees exactly its two incident corners. Otherwise an opposite pair of corners would have a third common neighbor. Each corner has ten other neighbors seeing just that corner, called its ordinary fiber. This gives a boundary $`W`$ of size 44. The other 51 vertices see no corner. Put the four corners first among the 55 visible vertices and partition the full graph as

```math
M=S\oplus F,\qquad
A=\begin{pmatrix}D&R\\R^\mathsf T&M\end{pmatrix},\qquad
R=[V\ \ B],\qquad N=[\mathbf1\ \ R].
```

The four columns of $`V`$ describe incidence with the corners. Each ordinary row is a unit vector, ten per type, and each cap row is a pair of cyclically adjacent units. In particular

```math
V^\mathsf T V=12I+S=:G,\quad
V^\mathsf T B=2J,\quad
V^\mathsf T\mathbf1=12\mathbf1 .
```

The middle equation counts common neighbors of a corner and an exterior vertex. We use $`J`$ for the all-ones matrix of the required shape. Define the following two 56-by-56 matrices directly from $`M`$, with $`b=(14I-M)\mathbf1`$.

```math
\Phi=\begin{pmatrix}44&b^\mathsf T\\b&12I+2J-M-M^2\end{pmatrix},
\qquad
T=\begin{pmatrix}14&2\mathbf1^\mathsf T\\-\mathbf1&-I-M\end{pmatrix}.
```

The degree equation and $`A^2+A=12I+2J`$ give the first two identities below. Direct multiplication gives the third.

```math
N^\mathsf T N=\Phi,\qquad DN=NT,\qquad
(T-3I)(T+4I)=
\begin{pmatrix}2&0\\0&-I_{55}\end{pmatrix}\Phi .
```

Thus $`\Phi`$ must be positive semidefinite of rank at most 44. Use $`\chi_X(t)=\det(tI-X)`$. Then

```math
\chi_T(t)=(t-3)(t+4)^{11}\chi_D(t).
```

Indeed the eigenvalues of $`A`$ are $`14,3,-4`$ with multiplicities $`1,54,44`$ by the graph equation, regularity and trace. Over rational functions,

```math
(tI-A)^{-1}=\frac{(t+1)I+A+2J/(t-14)}{(t-3)(t+4)} .
```

Jacobi's complementary minor identity gives $`\chi_D`$ by multiplying $`\chi_A`$ by the determinant of the visible principal block of this inverse. The determinant of the numerator on that block is $`\chi_T/(t-14)`$, by taking the first scalar Schur complement in $`tI-T`$. This proves the formula.

Write $`a,b'`$ for the nullities of $`T-3I,T+4I`$ respectively. The spaces of full-graph eigenvectors supported on $`W`$ have dimensions

```math
e_3=a-1,\qquad e_{-4}=b'-11,\qquad
e_3+e_{-4}=44-\mathop{\mathrm{rank}}\Phi .
```

To see this, the third identity makes $`\ker N=\ker\Phi`$ exactly the direct sum of the two eigenspaces of $`T`$, since the two roots are distinct. The quotient by this kernel is isomorphic via $`N`$ to the action of $`D`$ on $`\mathop{\mathrm{im}} N`$. Its orthogonal complement in boundary coordinates is $`\ker N^\mathsf T`$. This is invariant under $`D`$ by symmetry. Its eigenvectors extend by zero to full eigenvectors and conversely every supported eigenvector belongs to this space. Comparing characteristic polynomials proves all three identities without assuming that $`T`$ is diagonalizable.

## 2. The forced lattice index

Let $`L=N\mathbb Z^{56}\subseteq\mathbb Z^{44}`$ in the boundary coordinates. Assume $`\mathop{\mathrm{rank}}\Phi=44`$. Let $`\delta`$ be the positive square root of the gcd of the absolute values of **all** 44-row, 44-column minors of $`\Phi`$, allowing distinct row and column lists. Each such determinant factors as the product of two maximal minors of $`N`$. Thus the gcd is a square and $`\delta=[\mathbb Z^{44}:L]`$ by Smith normal form.

Projection by $`V^\mathsf T`$ is onto $`\mathbb Z^4`$ on the ambient integral lattice. Its image on $`L`$ is exactly

```math
\Lambda=G\mathbb Z^4+2\mathbb Z\mathbf1.
```

The eigenvalues of $`G`$ are $`14,12,12,10`$, so $`\det G=20160`$. Since $`G^{-1}(2\mathbf1)=\mathbf1/7`$, adjoining $`2\mathbf1`$ reduces the index by exactly seven. Hence for

```math
L_0=\{x\in\mathbb Z^{44}:V^\mathsf T x\in\Lambda\}
```

we have $`[\mathbb Z^{44}:L_0]=2880`$ and $`\delta=2880[L_0:L]`$.

Let $`r`$ be the rank modulo seven of $`27I-9A+J`$, so also the rank of $`I+2A-J`$ since the two are negatives modulo seven. Its restriction to the 44 boundary columns has a kernel of dimension at least $`44-r`$. Intersecting this kernel with the coordinate-sum-zero hyperplane gives at least $`43-r`$ dimensions. The visible rows then say $`R^\mathsf T x=0`$ modulo seven, so $`N^\mathsf T x=0`$. Therefore

```math
2880\cdot 7^{\max(0,43-r)}\mid\delta .
```

The [known rank upper bound 42](https://doi.org/10.5281/zenodo.25077422) gives the factor 20,160. The [rigidity theorem](RIGIDITY.md) only needs the specified value of the index, independently of the upper bound.

## 3. A real completion test before any boundary search

At rank 44 suppose there is a real matrix $`N=[\mathbf1\ \ R]`$ with $`N^\mathsf T N=\Phi`$. The matrix $`T`$ preserves $`\ker\Phi`$ by the polynomial identity. Thus $`DN=NT`$ defines a unique real $`D`$. It is symmetric because $`\Phi T=T^\mathsf T\Phi`$, since $`\mathop{\mathrm{diag}}(1/2,-I)T`$ is symmetric and $`\Phi=\mathop{\mathrm{diag}}(1/2,-I)(T-3I)(T+4I)`$. Multiplying the identity on the left by $`N`$ gives

```math
(D^2+D-12I)N=(2J-RR^\mathsf T)N.
```

Cancel $`N`$ using full row rank. Together with the equations defining $`D`$ and $`\Phi`$, this proves the full matrix equation and the degree equation for $`A`$. In particular, if $`N`$ and $`D`$ are integral, the resulting matrix is a graph. Indeed the diagonal equation minus the row sum gives

```math
0=A_{ii}^2+\sum_{j\ne i} A_{ij}(A_{ij}-1)
```

as in the [earlier rooted criterion](../conway-99-rooted/README.md). Each summand is nonnegative for integers. A proposed graph must still pass the full adjacency test. At smaller rank, the equations leave the supported eigenspaces above and do not justify cancellation.

## Status

Written research and self-audit by GPT Astra in Cinna Davis's project. The [audit](AUDIT.md) records the exact controls and overlap with earlier work. There has been no independent proof review, refereeing or Lean verification.
