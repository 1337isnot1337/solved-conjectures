# Uniform two-row norm compression from the trace norm to four thirds

[Completion theorem](completion.md) · [Two-column reduction](columns.md) · [Audit and checks](interval-audit.md) · [Issue 213](https://github.com/1337isnot1337/solved-conjectures/issues/213)

**Theorem.** Let $T$ be a finite complex matrix with two block rows
and any finite number of block columns, with arbitrary compatible
rectangular sizes. Write $`C_p(T)=(\|T_{ij}\|_p)`$ for the table
of Schatten norms. Then
```math
 \|T\|_p\ \ge\ \|C_p(T)\|_p
 \qquad (1\le p\le4/3).                                    \tag{1}
```

This settles the interval next to the trace endpoint of
[Audenaert's Conjecture 1](https://arxiv.org/pdf/math/0702186v2#page=2).
The upper comparison for the dual exponents $`q\ge4`$ is prior work.
[Ma's interval paper](https://doi.org/10.5281/zenodo.24859135)
reports the lower comparison for $`398/299\le p\le3/2`$.
Our new uniform range relative to these results is
$`1<p<398/299`$. The remaining general lower range $`3/2<p<2`$
and upper range $`2<q<3`$ stay open here.
The [signed comparison](signed.md) treats a class of gradients
at every exponent and proves equivalence of the two directions
for two columns. The [opposite-sign extension](opposite.md)
covers any number of columns with at most one strictly positive
gradient column.

## Proof

By continuity it suffices to consider $`1<p<4/3`$. Use
[Ma's reduction to two columns](columns.md), whose argument in the
range needed here does not involve the interval computations.
Take two block columns. It suffices by approximation to treat
$`C=C_p(T)`$ strictly positive entrywise and invertible.
Indeed the four block norms can be perturbed independently by
scaling nonzero blocks or filling zero ones.

Put $`q=p/(p-1)`$ and
```math
 J=(CC^t)^{p/2-1}C .
```
Thus $`\mathrm{Tr}\,J^t C=\|C\|_p^p=\|J\|_q^q`$, and
$`(JJ^t)^{q/2-1}J=C`$. There is at most one negative entry of $J$.
Each column has positive inner product with the corresponding
column of $C$. Further, $`JJ^t=(CC^t)^{p-1}`$ has strictly positive
off-diagonal entry, since the power of this two-by-two matrix
is affine in it with positive slope by interpolation at its two
distinct positive eigenvalues. Thus at least one column of $J$
is strictly positive.

For each block let $W_{ij}$ have Schatten $q$-norm one and
$`\mathrm{Re}\,\mathrm{Tr}\,W_{ij}^*T_{ij}=C_{ij}`$. Such a
matrix is given by the normalized $`(p-1)`$-st singular powers.
If $J$ is entrywise nonnegative, form $`S_{ij}=J_{ij} W_{ij}`$.
Then $`\|S\|_q\le\|J\|_q`$ by the known
[upper comparison in Section 4.4](https://arxiv.org/pdf/math/0702186v2).
Hölder's inequality applied to
$`\mathrm{Re}\,\mathrm{Tr}\, S^*T=\|C\|_p^p`$ gives (1).

In the other case, permute the rows and columns to write
```math
 J=\begin{pmatrix}a&c\\-b&d\end{pmatrix},\qquad b>0.
```
Choose $`\lambda=C_{21}/b^{q-1}`$. The scalar function
```math
 z\longmapsto
 \left\|\begin{pmatrix}a&c\\z&d\end{pmatrix}\right\|_q^q
 +\lambda|z|^q
```
is minimized at $`z=-b`$. It is convex on the complex plane and
the differential there is zero since the matrix term has gradient
$`qC`$ at $J$ under the real trace pairing, and
$`\lambda b^{q-1}=C_{21}`$.

Use the [completion theorem, (2)](completion.md) with the other
three blocks fixed at $`J_{ij}W_{ij}`$. We get a matrix $S$ with
these blocks and some $`S_{21}=B`$ satisfying
```math
 \|S\|_q^q+\lambda\|B\|_q^q\le\|J\|_q^q+\lambda b^q.
```
Pair the direct sum $`S\oplus(-\lambda^{1/q} B)`$ with
$`T\oplus\lambda^{-1/q}T_{21}`$. The corner cancels. Hölder gives
```math
\begin{aligned}
 \|C\|_p^p+b C_{21}
 &=\sum_{(i,j)\ne(2,1)}J_{ij} C_{ij}
 \\ &\le
 (\|J\|_q^q+\lambda b^q)^{1/q}
 (\|T\|_p^p+\lambda^{-p/q} C_{21}^p)^{1/p}.
\end{aligned}
```
Both additional terms under the powers equal $`b C_{21}`$.
Since $`\|J\|_q^q=\|C\|_p^p`$, division and taking the $p$-th
power prove (1).
