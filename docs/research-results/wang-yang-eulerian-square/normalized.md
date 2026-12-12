# A positive recursion for determinants of the factorially normalized Eulerian square

This note concerns [Wang and Yang's Conjecture 4.3](https://cfc.nankai.edu.cn/_upload/article/files/ca/07/264e89bc4d9bb418a6d91d482b90/ef62459f-bec2-470d-8199-b57a790de20a.pdf#page=9) and [issue 804](https://github.com/1337isnot1337/solved-conjectures/issues/804). Write $E(i,j)$ for the number of permutations with $i$ ascents and $j$ descents. The question is whether $A(n+k,k)=E(n,k-1)$ for $n,k\ge 1$ has all minors strictly positive. It remains open.

**Theorem.** The array

```math
K(i,j)=\frac{E(i,j)}{(i+j+2)!},\qquad i,j\ge 0
```

is strictly totally positive. There is a subtraction-free recurrence for every minor, with no restriction on order, offsets or gaps.

The extra $+2$ matters. The earlier [spline kernel](README.md#a-gram-integral) uses $(i+j+1)!$ in the denominator. Neither of these normalizations is a product of row and column scalings.

## A determinant identity

Let $u_i,v_j$ be arbitrary strictly positive real numbers and let $c>0$. Set $K_{ij}=0$ at negative indices and determine its remaining entries by

```math
(u_i+v_j)K_{ij}
  =u_i K_{i-1,j}+v_j K_{i,j-1}+c\,\mathbf1_{i=j=0}.
```

Take two strictly increasing lists $I,J$ of nonnegative integers of equal length $r$. Write $D(I,J)$ for the corresponding minor, taking the empty minor to be one. A lowered list $I\downarrow i$ replaces its element $i$ by $i-1$ in place. Lists with a negative or repeated index give determinant zero. Then

```math
\begin{aligned}
\left(\sum_{i\in I}u_i+\sum_{j\in J}v_j\right)D(I,J)
&=\sum_{i\in I}u_i D(I\downarrow i,J)
  +\sum_{j\in J}v_j D(I,J\downarrow j)
\\&\quad+c\,\mathbf1_{0\in I\cap J}
  D(I\setminus\{0\},J\setminus\{0\}),
\end{aligned}
```

where the final term is omitted unless both lists contain zero.

Indeed multiply the entry recurrence by the corresponding cofactor in the selected submatrix and sum. For each fixed row the cofactor sum on the left is the determinant times its weight. The same holds for each column. On the right each sum is the expansion of a determinant with one row or column lowered. The only possible source term occurs at the top left and has positive cofactor sign.

Induct on $r+\sum I+\sum J$. All terms on the right are nonnegative by induction. If both lists contain zero the final term is positive. Otherwise lower the first index of a list starting above zero. That term is positive. This proves strict positivity.

## Eulerian specialization

The same proof applies with two parameters $\alpha,\beta>0$. Set $F_{00}=1$ and take boundary values zero at negative indices. At $i+j>0$ use

```math
F_{ij}=(j+\beta)F_{i-1,j}+(i+\alpha)F_{i,j-1}.
```

Then $K_{ij}=F_{ij}/\Gamma(i+j+\alpha+\beta+1)$ satisfies the identity with $u_i=1/(i+\alpha)$, $v_j=1/(j+\beta)$ and $c=(u_0+v_0)K_{00}$. In fact division by $(i+\alpha)(j+\beta)$ turns $i+j+\alpha+\beta$ into $u_i+v_j$. At $\alpha=\beta=1$ this is the Eulerian recurrence and $c=1$, proving the theorem.

## Why the final multiplication needs a new argument

Even on three consecutive indices, multiplying an arbitrary strictly totally positive matrix entrywise by $(i+j+2)!$ can give negative determinant. For example, take $i,j=0,1,2$ and

```math
M=\begin{pmatrix}
11&10&1
\\10&10&10
\\999&1000&1100
\end{pmatrix}.
```

Its adjacent order-two minors in row-major order are $10,90,10,1000$. Positivity of all order-two minors follows by multiplying consecutive ratios. The determinant is $910$. The factorial product has determinant $-76469760$. This illustrates the limit of a general entrywise-product argument, and gives no counterexample to Wang and Yang.

## Reproducibility and scope

Run [check_normalized.py](check_normalized.py) with Python 3. It computes descent counts directly from permutations through length eight and checks every minor in three $6\times 6$ blocks by exact rational arithmetic, including the source term, lowering at a boundary and forbidden collisions. It also checks all minors of $M$ and the sign reversal. The proof for all orders uses the cofactor identity alone.

I continued the [existing source screen](https://github.com/1337isnot1337/solved-conjectures/blob/bc422e0cd4792ece97a623f3d35de4f5bf3a20b3/research/wang-yang-eulerian-square/source-screen.md) on 12 December 2026. I checked the source, the [positivity problem list](https://bishaldeb.com/positivity/themes/TPCM/totalpos.html), the earlier issue and repository work, the Semantic Scholar citation list for Wang and Yang, and searches for Eulerian squares, normalized Eulerian numbers, exponential waiting times, Cauchy kernels and divided differences. The collection's venue checks included DataCite, arXiv, Hexagon, Palomar, GitHub issues and PRs, proof registries and library indexes. OpenAlex searches were rate-limited. I found no resolution of the original conjecture. The cofactor calculation is elementary and I make no priority claim for the general matrix identity. The authoring session checked the proof. There has been no independent review or Lean verification of this note.
