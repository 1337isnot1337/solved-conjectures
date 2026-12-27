# A projection for ordered copies of a quantum seed

This reduction concerns the full [quantum Laurent positivity question](https://github.com/1337isnot1337/solved-conjectures/issues/3042). The [uniform folding argument](https://github.com/firatmihci/quantum-positivity-skew-symmetrizable/blob/3247dc3c6a3d7c11e96824ac4cf9e92187aebdbc/notes/folding.md) replaces each label by finitely many copies and raises its compatibility integer. Here each label instead has copies indexed by $`\mathbb Z`$, with unchanged compatibility integer. The entries on a block can be nonconstant. A quadratic power of $`v`$ in the projection turns a product of quantum binomial strings of different lengths into one string.

The criterion below requires a sign test along the chosen path. We have no proof that a cover satisfying both the sign test and a known positivity criterion always exists.

## Data and statement

Fix the starting seed with principal coefficients, principal matrix $`B`$ and positive integral symmetrizer $`D`$. Fix a finite path of mutation labels and a starting variable $`x_j`$. For each ordered pair of distinct labels choose integers $`b_{il}(m)`$ of finite support in $`m\in\mathbb Z`$, with
```math
 \sum_m b_{il}(m)=b_{il},\qquad
 d_i b_{il}(m)=-d_l b_{li}(-m).
```
On copies $`(i,s)`$ put
```math
 \widehat B_{(i,s),(l,t)}=b_{il}(s-t),\qquad
 \widehat D_{(i,s),(i,s)}=d_i,
```
with zero diagonal blocks. Start with principal coefficients also on the copies. Mutation at $`k`$ means simultaneous mutation at all $`(k,s)`$. The test is as follows.

**Sign test.** Immediately before each step $`k`$, every block in block column $`k`$ of the current principal matrix has all its entries weakly of one sign. This is checked separately for each block. Blocks not touching $`k`$ may have mixed signs.

The block mutations are well-defined. Each matrix has finite support in the differences $`s-t`$ on each block. An active diagonal block is zero, and all diagonal blocks stay zero because opposite blocks at $`k`$ have opposite weak signs, so no two-step correction joins two copies of a single label. The same argument allows us to add all the two-step corrections at $`k`$ at once. The test thus involves only finitely many integers.

**Projection theorem.** Suppose the sign test holds. Take the finite induced principal matrix on the copies with $`-L\le s\le L`$, with its own principal coefficients. At step $`t=1,\ldots,\ell`$ mutate the copies of the active label with $`|s|\le L-(2t-1)R`$, where $`R`$ is any positive integer greater than the largest range in $`s-t`$ of the principal and frozen exchange blocks along the infinite path. Expand the variable at $`(j,0)`$ in the resulting seed. If the coefficients are nonnegative Laurent polynomials in $`v`$ for arbitrarily large $`L`$, then so are all the coefficients of $`x_j`$ at the end of the original path.

The decreasing radii keep the calculation away from the boundary. We give the exact projection formula below.

In particular, if $`b_{il}(m)>0`$ implies $`m>0`$, then every finite initial lift is acyclic, as all arrows go in the same strict height direction. In this case the sign test alone suffices, assuming [Tang's mutation-acyclic theorem](https://hexagonmath.org/pdf/2609.00124v4). More generally one may use any independent positive result applicable to the finite lifts. The projection identity itself uses no positivity theorem.

## Finite dependence and the binomial recurrence

At a seed on the path denote the principal and frozen exchange rows by $`B_T,C`$ and use hats upstairs. Let $`\pi`$ sum entries within each block. Matrices constant along simultaneous translation of both indices and of finite range in $`s-t`$ are block matrices of finite Laurent polynomials in the shift. Write $`\overline U`$ for the matrix obtained by summing each block column within each row block. Thus $`\pi U=\overline U\pi`$ on finitely supported vectors. This operation preserves products and transposes.

We recall the recurrence from the [first-degree argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/first-layer.md). In principal coefficients, the coefficient at frozen exponent $`r`$ determines a single normalized monomial, with mutable exponent
```math
 h_T(r)=D^{-1} C^T D(e_j+B r),\qquad r\ge0.                  \tag{1}
```
Here $`B`$ is always the starting matrix. For the active column $`c=C e_k`$, write $`\sigma`$ for its sign. A term at $`r`$ contributes to $`r+a\sigma c`$ for $`a\ge0`$ by the coefficient of $`z^a`$ in $`F_{h_T(r)_k}^{d_k}(z)`$, where
```math
 F_h^d(z)=\prod_{i=0}^{h-1}(1+v^{d(2i+1-h)}z)\quad(h\ge0),
 \qquad F_{-h}^d(z)=1/F_h^d(z).
```
Use expansion at zero. The step is an equality of series whose sum is Laurent by the quantum Laurent phenomenon. The signed matrix mutation also gives $`C^T D B C=D B_T`$.

For the finite interpretation upstairs, start in the infinite array with $`\widehat C=I`$. The mutation rules use finite sums and products in each block, so the ranges remain finite. After step $`t`$ in the finite window of the theorem, all entries incident to any index within $`|s|\le L-2tR`$ agree with the infinite arrays, for entries whose other endpoint lies in the window. Here an index can be a mutable or a frozen copy. At $`t=0`$ this holds by construction. Before step $`t`$, every retained active index has its complete incident data, including zero entries to the exterior, by the previous bound and the margin of $`R`$. The retained mutations therefore commute. For an endpoint within $`|s|\le L-2tR`$ no omitted active index can affect an incident entry, since at least one of the two factors in its correction would be zero. This proves the assertion.

Consequently sign coherence applies to each column of $`\widehat C`$, by taking $`L`$ large. All copies of that column have the same sign by translation invariance. The sign test ensures that taking the positive part on the active principal blocks commutes with projection. Thus ordinary matrix mutation gives by induction
```math
 \overline{\widehat B_T}=B_T,\qquad \overline{\widehat C}=C.
```
In particular the common sign of the active frozen columns equals $`\sigma`$. The matrix identities in (1) and $`\widehat C^T\widehat D\widehat B\widehat C=\widehat D\widehat B_T`$ apply at every fixed index by the same finite interpretation.

At each step the Laurent expansion of the variable at $`(j,0)`$ stabilizes as $`L`$ increases. This assertion includes the entire support. It holds initially. Suppose it holds up to some step. For each of the finitely many input terms the mutable exponent in (1) has finite support and agrees with the finite calculation for all large $`L`$. Only copies with nonzero active exponent contribute nonconstant binomial strings. All of them lie within the retained active range for large $`L`$, and their columns agree with the infinite ones. The simultaneous binomial series is therefore the same for all large $`L`$, supported on a fixed finite set of coordinate directions. Its sum has only finitely many terms by applying the Laurent phenomenon at any one of those finite windows. This proves stabilization. Each fixed frozen degree in these series receives finitely many contributions since nonconstant steps add nonzero nonnegative vectors.

## The quadratic shift

Use $`s`$ for a copy number and put
```math
 J_{(i,s),(l,t)}=\delta_{il}\,\mathop{\mathrm{sgn}}(s-t).
```
Although $`J`$ has infinite rows, we use it only between finitely supported vectors or with finite-range matrices, entry by entry. It commutes with every block matrix of finite sums of shifts, and with $`\widehat D`$. The matrix $`J\widehat D\widehat B`$ is symmetric since its two commuting factors are skew-symmetric. It has zero diagonal by the zero diagonal blocks of $`\widehat B`$. The following function on finitely supported integral vectors is therefore integral.
```math
 Q(r)=r^T J\widehat D e_{(j,0)}
       +\tfrac12 r^T J\widehat D\widehat B r.                \tag{2}
```

Let $`a_T(u)`$ be the coefficient at frozen degree $`u`$ downstairs and $`\widehat a_T(r)`$ the stabilized coefficient upstairs. The identity is
```math
 a_T(u)=\sum_{r:\,\pi r=u} v^{Q(r)}\widehat a_T(r).           \tag{3}
```
At the initial seed it holds because $`Q(0)=0`$.

To verify a step, let $`z`$ be a finitely supported nonnegative vector on the active copies, extended by zero outside them. A term at $`r`$ changes its degree to $`r+\sigma\widehat C z`$. By (1) and (2),
```math
\begin{aligned}
 Q(r+\sigma\widehat C z)-Q(r)
 &=\sigma z^T J\widehat D\,\widehat h_T(r)
 \\ &\quad+\tfrac12 z^T J\widehat D\widehat B_T z
 =\sigma z^T J\widehat D\,\widehat h_T(r).
\end{aligned}
```
The last term in the first equality vanishes because there are no edges within the active block. Set $`m_s=\widehat h_T(r)_{(k,s)}`$. Formula (1) and block projection give $`\sum_s m_s=h_T(\pi r)_k`$. Moreover the total increment downstairs is $`(\sum_s z_{(k,s)})\sigma c`$.

It remains to sum the weights with the same total increment. They are the coefficients in
```math
 \prod_s F_{m_s}^{d_k}\left(
 v^{\sigma d_k(\sum_{t\lt s}m_t-\sum_{t>s}m_t)}\,Z\right)
 = F_{\sum_s m_s}^{d_k}(Z).                                 \tag{4}
```
Indeed for any two integers $`m,n`$,
```math
 F_{m+n}^d(Z)=F_m^d(v^{-dn}Z)\,F_n^d(v^{dm}Z).
```
For positive lengths this juxtaposes two adjacent strings. For arbitrary lengths interpret each factor as the product on an oriented interval of length $`2dm`$ or $`2dn`$, with spacing $`2d`$ and midpoints as exponents. A reversed interval contributes the reciprocal, so overlapping portions with opposite orientations cancel. Iterating in increasing order for $`\sigma=1`$ and decreasing order for $`\sigma=-1`$ proves (4). Only finitely many $`m_s`$ are nonzero.

This proves (3) by the coefficient recurrence. Since a power of $`v`$ preserves nonnegative Laurent coefficients, stabilization proves the theorem. The formula needs no assertion that projection is a homomorphism of the two quantum tori.

## An obstruction to this construction

For the acyclic height choice above, a directed triangle may already prevent the sign test after one step. For instance take $`b_{12}=b_{23}=b_{31}=2`$ with opposite entries $`-2`$. After mutation at 2 the $`(1,3)`$ block receives the positive product of the $`(1,2)`$ and $`(2,3)`$ blocks. If these blocks have positive shifts only and the reverse edge has negative shifts only, the correction and the old negative block have disjoint shift supports. The mixed block fails the test at a following mutation of 1 or 3. This example is skew-symmetric and is already positive by [Davison](https://arxiv.org/abs/1601.07918). It shows why an argument using only strictly directed shifts cannot settle the general question.
