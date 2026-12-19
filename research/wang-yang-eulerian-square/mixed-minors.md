# A near-linear threshold for mixed minors of the Eulerian square

This is partial progress on [Wang and Yang's Conjecture 4.3](https://cfc.nankai.edu.cn/_upload/article/files/ca/07/264e89bc4d9bb418a6d91d482b90/ef62459f-bec2-470d-8199-b57a790de20a.pdf#page=9). See the [research thread](https://github.com/1337isnot1337/solved-conjectures/issues/804), [earlier results](README.md) and [source screen](source-screen.md).

Write $`E(a,b)`$ for the number of permutations with $`a`$ ascents and $`b`$ descents, including $`E(0,0)=1`$. Reversal interchanges the two indices. By equidistribution of descents and excedances this symmetric array gives Wang and Yang's entries as $`A(n+k,k)=E(n,k-1)`$. Their square starts at $`n=1`$. The results below include the extra row $`n=0`$.

## Results

For a positive integer $`m`$ put $`L=1+\log m`$, using natural logarithms.

1. **Arbitrary minors in an infinite rectangle.** Every minor using columns in $`0,\ldots,m-1`$ and rows at least $`m(2\log m+2\log L+6)`$ is strictly positive. The indices can have arbitrary gaps.
2. **Initial minors.** Write $`D_m(a)=\det [E(a+j,i-1)]_{0\le j\lt m,\,1\le i\le m}`$. Then $`D_m(a)>0`$ whenever $`a\ge m(\log m+\log L+6)`$.
3. **A finite reduction.** For the entire infinite rectangle of columns $`0,\ldots,M-1`$ and rows $`0,1,\ldots`$ it suffices to check $`D_m(a)>0`$ below the second threshold for each $`m\le M`$. These are $`O(M^2\log(2M))`$ integer tests. With the [exact check](check_mixed.py) we obtain strict positivity of **all** minors on the first twenty columns, without a restriction on row indices.

The first two results also hold with rows and columns interchanged. Strict total positivity means positivity of every finite square minor with both lists of indices increasing. The order may grow as fast as the width of the rectangle. We also prove positivity of every principal minor in the original indexing. General mixed minors at unbounded order remain open in this note.

The starting point is the [Eulerian inclusion–exclusion approximation](README.md#a-finite-decision-for-any-prescribed-row-set) and the [quadratic bound of CSP-0076](https://github.com/ymkaddur/computer-science-problems/blob/cc8c6f4cd88d54d02a515f5484d053aa15e8122d/research_programs/eulerian_quadratic_tail_forest_barrier_20261210.md). The latter estimates a normalized inverse Vandermonde matrix. The gain here comes from treating each correction as evaluation near a **shifted integer node**. The normalization by node gaps cancels the large denominators of the interpolation basis. In the second result every shifted node is itself in the interpolation set.

## Principal minors in the original indexing

There is an all-order conclusion at the opposite end of the initial tests. For **every** finite increasing list $`I`$ of positive integers set

```math
M=[E(i,j-1)]_{i,j\in I},\quad
D=\mathop{\mathrm{diag}}_{i\in I}(i+1),\quad
H=[E(i,j)]_{i,j\in I}.
```

The matrix $`M`$ is precisely a principal submatrix of Wang and Yang's original square. We claim

```math
\det M\ge \frac{\det H}{2^{|I|}\det D}>0. \tag{3}
```

Indeed the [Gram argument](README.md#a-gram-integral) makes $`H`$ strictly positive definite. By the Eulerian recurrence and symmetry,

```math
(DM+M^\top D)_{ij}=(i+1)E(i,j-1)+(j+1)E(i-1,j)=E(i,j).
```

Thus $`DM`$ is $`H/2`$ plus a real skew-symmetric matrix. Congruence by $`(H/2)^{-1/2}`$ gives the identity plus a real skew-symmetric matrix. Its determinant is at least one, since the nonzero eigenvalues of the skew-symmetric summand occur in pairs $`\pm i\lambda`$ for real $`\lambda`$. Undoing the congruence proves (3).

The earlier principal result applied to $`H`$, which in the source square uses columns shifted by one relative to the rows. Taking $`I=\{1,\ldots,m\}`$ in (3) proves $`D_m(1)>0`$ for every $`m`$. The Gram representation already gives $`D_m(0)>0`$. Therefore the remaining initial tests for the symmetric extension begin at $`a=2`$. The argument uses identical index lists for the two factors of the symmetric part and does not handle general mixed minors.

## The interpolation operator

Fix a nonempty set $`X\subseteq\{1,\ldots,m\}`$ of size $`r`$. For $`i\in X`$ and $`0\le j\lt r`$, Eulerian inclusion–exclusion gives

```math
E(a+j,i-1)=\sum_{h=0}^{i-1}(-1)^h
\binom{a+i+j+1}{h}(i-h)^{a+i+j}.
```

One way to see this is to count maps from $`N=a+i+j`$ letters into $`1,\ldots,t`$ by sorting the letters by image, breaking ties in increasing order. For a sorting permutation with $`d`$ descents, the sorted values are weakly increasing with required strict rises at these descents. There are $`\binom{t+N-d-1}{N}`$ such lists. Multiplying the generating series of $`t^N`$ by $`(1-z)^{N+1}`$ and extracting the coefficient of $`z^i`$ gives the formula.

Transpose the minor and divide row $`i`$ by $`i^{a+i}`$. In the monomial basis indexed by $`j`$ this matrix represents the following functionals on polynomials of degree below $`r`$.

```math
\mathcal L_i P=P(i)+\sum_{h=1}^{i-1}(-1)^h
\left(\frac{i-h}{i}\right)^{a+i}
[u^h](1+u)^{a+i+1}P((i-h)(1+u)).
\tag{1}
```

Indeed substituting $`P(z)=z^j`$ gives exactly the normalized entry. Let

```math
w_q=\prod_{\ell\in X\setminus\{q\}}|q-\ell|,
\qquad
p_q(z)=\prod_{\ell\in X\setminus\{q\}}\frac{z-\ell}{q-\ell}.
```

The evaluation matrix $`[i^j]`$ has positive determinant by the Vandermonde formula. Passing to the Lagrange basis $`p_q`$ multiplies on the right by its inverse. Conjugating next by the positive weights gives the matrix

```math
I+R=\left[\frac{w_q}{w_i}\mathcal L_i p_q\right]_{i,q\in X}.
```

All these operations preserve the sign of the determinant. It is enough to prove that the absolute row sums of $`R`$ are below one. Then $`I+tR`$ is invertible for every $`0\le t\le1`$ by the maximum norm, so its determinant stays positive from $`t=0`$ to $`t=1`$.

Set $`B=a+m+1+2mL`$. Apply the coefficient bound on the complex circle $`|u|=1/B`$ in (1), using the same circle for the whole row. At $`z=(i-h)(1+u)`$ we have $`|z-(i-h)|\le m/B`$. A useful common estimate is

```math
\left(\frac{i-h}{i}\right)^{a+i}
|1+u|^{a+i+1}\exp(2mL/B)
\le \exp(-ha/i-h+1)\le\exp(-ha/i).
\tag{2}
```

Here $`1\le h\lt i`$. The coefficient bound contributes an additional $`B^h`$. More explicitly, one can integrate the sum of absolute values in the Cauchy formula and bound it by the maximum of that sum on the circle.

## Arbitrary node sets

For $`\ell\ne i`$ in $`X`$ put $`d=|i-\ell|`$. Then

```math
\frac{|z-\ell|}{d}
\le \max\left(1,\frac{|i-h-\ell|}{d}\right)\exp(m/(Bd)).
```

The exponential factors together cost at most $`\exp(2mL/B)`$ since the harmonic sum up to $`m-1`$ is at most $`L`$. On the left of $`i`$ the maximum exceeds one only for $`d\lt h/2`$. Even if all such distances occur, their product is $`\binom{h-1}{\lfloor(h-1)/2\rfloor}\le2^h`$. On the right the product is at most

```math
\prod_{d=1}^{m-i}(1+h/d)=\binom{m-i+h}{h}\le m^h.
```

These bounds also hold when we omit one factor. In the expression $`w_q |p_q(z)|/w_i`$ with $`q\ne i`$, the factor at $`q`$ is omitted and there is a factor $`|z-i|/|i-q|`$ instead. Summing over $`q`$ gives

```math
\sum_{q\in X}\frac{w_q}{w_i}|p_q(z)|
\le (2m)^h\exp(2mL/B)\big(1+2L(h+m/B)\big).
```

Since $`m/B\le1`$ and $`h\ge1`$, the last parenthesis is at most $`(1+4L)^h`$. Hence by (2) each absolute row sum of $`R`$ is bounded by $`\sum_{h\ge1}\theta^h`$ with

```math
\theta=2mB(1+4L)\exp(-a/m).
```

This decreases with $`a`$ since $`B>m`$. At $`a=m(2\log m+2\log L+6)`$ we have $`B\le11mL`$, using $`\log L\le L`$ and $`L\ge1`$. Therefore $`\theta\le110/e^6\lt1/2`$. This proves positivity for consecutive rows and every column subset in the indicated range.

## Full node sets

Now $`X=\{1,\ldots,m\}`$ and $`k=i-h\in X`$. Estimate the same products around $`k`$. The summand with $`q=k`$ satisfies $`|p_k(z)|\le\exp(2mL/B)`$. Every other summand, after weighting by $`w_q/w_k`$, is at most this bound times $`m/(B|k-q|)`$. Consequently

```math
\sum_{q\in X}\frac{w_q}{w_i}|p_q(z)|
\le\frac{w_k}{w_i}(1+2mL/B)\exp(2mL/B).
```

Here the ratio is explicit. For $`i\ge2`$,

```math
\frac{w_k}{w_i}=\frac{\binom{m-i+h}{h}}{\binom{i-1}{h}}
\le\left(\frac{e(m-i+h)}{i-1}\right)^h
\le (2em/i)^h,
```

using $`(N/h)^h\le\binom Nh\le(eN/h)^h`$. For $`i=1`$ there is no correction. If $`a\ge m`$ then $`(m/i)\exp(-a/i)\le\exp(-a/m)`$ since $`x\exp(-ax/m)`$ decreases for $`x\ge1`$. Applying (2) and $`1+2mL/B\le2`$ gives a geometric majorant as before with

```math
\theta=4eB\exp(-a/m).
```

At $`a=m(\log m+\log L+6)`$ we again have $`B\le11mL`$, so $`\theta\le44/e^5\lt1/2`$. Monotonicity in $`a`$ proves the second conclusion.

## From initial minors to arbitrary minors

Here are the determinant criteria used in the reduction. A solid minor uses consecutive rows and consecutive columns. An initial minor is solid and uses either the first row or the first column.

First, if all minors on consecutive rows and the first $`k`$ columns are positive for every feasible $`k`$, the row indices in this assertion may be arbitrary. To see this, divide each row by its positive first entry and take differences of successive rows, discarding the constant first column. Each required consecutive minor of the new matrix is the corresponding consecutive minor one order larger in the normalized matrix, by row subtraction. Induct on the number of columns. For a chosen increasing list of original rows, subtract each preceding chosen row from the next, working upwards. Expanding along the constant column leaves sums of successive differences over disjoint, ordered intervals. Every term in the multilinear expansion is positive by induction. The single-column case starts the induction.

It follows that all solid minors positive implies all minors positive. Apply the preceding paragraph to each consecutive column block to allow arbitrary rows. Apply it to the transpose restricted to any chosen row set of the original matrix to allow arbitrary columns. This is the strict version of [Fekete’s criterion](https://arxiv.org/abs/1612.02210). It proves the first conclusion on every finite portion of the rectangle.

Next, initial minors suffice to give the solid minors. Denote the order $`r`$ solid determinant starting at $`(i,j)`$ by $`S_r(i,j)`$ and take $`S_0=1`$. For $`i,j>0`$ the Desnanot–Jacobi identity gives

```math
\begin{aligned}
S_r(i,j)S_r(i-1,j-1)
&= S_{r+1}(i-1,j-1)S_{r-1}(i,j)
\\ &\quad+ S_r(i-1,j)S_r(i,j-1).
\end{aligned}
```

Induct on $`i+j`$ and within each sum on increasing $`r`$. The larger minor on the right fits in the original rectangle whenever the minor sought does. Thus positivity propagates from the two axes. For the first $`M`$ columns of the Eulerian square in symmetric indexing, the initial tests are exactly of the form $`D_m(a)`$ by symmetry, with $`m\le M`$. Applying the second bound proves the finite reduction.

### Exact checks

For $`m\le20`$ we have $`\log m\lt3`$ and $`\log(1+\log m)\lt2`$. The integers $`0\le a\lt220`$ thus include every required starting index below the second threshold. The script forms the first 239 rows of the first twenty columns with the Eulerian recurrence. It checks each initial determinant on the first $`k`$ columns for every possible starting row and $`1\le k\le20`$.

In the condensation step the entry indexed by $`a,j`$ at order $`k`$ uses rows $`a,\ldots,a+k-1`$ and columns $`0,\ldots,k-2,j`$. Applying Desnanot–Jacobi with the outer two rows and last two columns gives the next entry by dividing a two-by-two determinant by the order $`k-1`$ initial determinant at $`a+1`$. The script checks exact divisibility and positivity of the pivots. The resulting 4,590 positive determinants cover the finite part. A separate check uses every nonempty subset of the first seven nodes at $`a=100`$, verifying (1) and the strict row norm on 448 scaled rows by integer arithmetic.

Run `python3 check_mixed.py` in this directory. These finite tests supplement the argument. They give no verification of the remaining unbounded range.
