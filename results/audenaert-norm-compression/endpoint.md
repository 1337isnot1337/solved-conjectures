# Positive first variation at the trace-norm endpoint

[Signed resolvent proof](resolvent.md) · [Source and checks](audit.md) · [Issue 213](https://github.com/1337isnot1337/solved-conjectures/issues/213)

The [uniform interval theorem](interval.md) now proves the lower comparison
for all inputs up to four thirds. The result here gives separate
information about equality and the derivative.

Consider [Audenaert, Conjecture 1](https://arxiv.org/pdf/math/0702186v2#page=2).
Let $T$ have two block rows and any finite number of block columns,
with arbitrary compatible complex blocks. Write
```math
 C_p(T)=(\|T_{ij}\|_p)_{ij},\qquad
 F_T(p)=\|T\|_p^p-\|C_p(T)\|_p^p
```
using Schatten norms.

**Pointwise neighborhood theorem.** For every fixed $T$ there is
$`\epsilon(T)>0`$ such that $`F_T(p)\ge0`$ for
$`1\le p\le 1+\epsilon(T)`$. More precisely, if $`F_T(1)=0`$ then
either $`F'_T(1+)>0`$ or the norm comparison is an equality for
every $`1\le p\le\infty`$.

In the second alternative, after zero padding and unitary changes
of basis in each block row and each block column, $T$ is either
a nonnegative scalar table tensored with one positive semidefinite
matrix or such a tensor separately on each of two rows with
disjoint column supports. Both forms give equality at all exponents.
The neighborhood is allowed to depend on *all* the entries. The
full exponent comparison is reported in [Vuong’s Theorem 1.1](https://zenodo.org/records/25179211/files/Schatten%20norm%20compression.pdf#page=1).
The strict first variation and the equality cases above require a separate argument.

## 1. The trace-norm equality case

We use the known trace endpoint and its equality criterion from
[Ma, Theorem 1](https://doi.org/10.5281/zenodo.24771247) and the
[earlier deficit identity](https://github.com/mxym/math/blob/4a51ff772a566451627b9ff41f6248518561d9d4/research/two-row-trace-norm-compression/README.md).
In particular $`F_T(1)\ge0`$. A strict inequality persists by
continuity. Suppose henceforth that equality holds. Omit zero block
columns. The zero table needs no argument.

Factor $`T=XY^*`$ with $`X^*X=Y^*Y`$ by splitting the singular
values into square roots, and write $X_i,Y_j$ for their block rows.
After padding each block row and column of $T$ to a common size $d$,
all factors have $d$ rows. We may take $d$ at least the rank of $T$.
Let
```math
 K_{i\ell}=\|X_iX_\ell^*\|_1,\qquad C=C_1(T),\qquad
 c_j=C_{\bullet j},\qquad b_j=\|Y_j\|_2^2.
```
The cited results give
```math
 K=(CC^t)^{1/2},\qquad c_j\in\mathrm{ran}\,K,\qquad
 b_j=c_j^t K^\dagger c_j
```
where the dagger denotes the Moore–Penrose inverse. Equivalently
the individual nonnegative Schur gaps sum to zero.

Independently rotating each block row of $X$ or $Y$ on the left
corresponds to the allowed block unitaries on $T$. Arrange
$`X_1X_2^*\succeq0`$. This maximizes the real Hilbert–Schmidt
inner product of the two factors at $`K_{12}`$, by the trace-norm
variational formula. We use repeatedly the fact that
$`\mathrm{Re}\,\mathrm{Tr}\,H=\|H\|_1`$ forces $`H\succeq0`$,
by equality in the singular vector expansion.

If $K$ has rank one then the aligned $X_i$ are nonnegative
multiples of one common factor. Each nonzero $X_i$ satisfies
$`C_{ij}^2=K_{ii} b_j`$ by the displayed formulas. Thus each
$Y_j$ can be aligned as a nonnegative multiple of that same
factor, by equality in Cauchy–Schwarz. This gives the tensor
form, also covering a zero row.

For invertible $K$ put $`\Gamma=K^{-1}C`$. Then
$`\Gamma\Gamma^t=I_2`$. We show that the row alignments can be
chosen so that **simultaneously**
```math
 Y_j=\Gamma_{1j}X_1+\Gamma_{2j}X_2\quad\text{for all }j,
 \qquad X_iY_j^*\succeq0\quad\text{for all }i,j .           \tag{1}
```
Write $`(\alpha,\beta)^t=\Gamma_{\bullet j}`$. The nonnegative
nonzero vector $`c_j=K(\alpha,\beta)^t`$ forces at least one
coefficient to be positive.

If $`\alpha>0,\ \beta\le0`$, take **any** aligned pair $X_1,X_2$
and rotate $Y_j$ to achieve real inner product $`C_{1j}`$ with $X_1$.
Then
```math
 \mathrm{Re}\,\langle \alpha X_1+\beta X_2,Y_j\rangle
 \ge\alpha C_{1j}+\beta C_{2j}=b_j.
```
The two arguments have squared norm $b_j$, so are equal. Their
real inner products with the $X_i$ therefore form the column $c_j$
and both products in (1) are positive semidefinite. The other row
order works identically.

If both coefficients are positive, first allow temporary alignments
$`X'_i`$ chosen separately so that
$`\mathrm{Re}\,\langle X'_i,Y_j\rangle=C_{ij}`$. Then
```math
 b_j=\mathrm{Re}\,\langle\alpha X'_1+\beta X'_2,Y_j\rangle,
 \qquad
 \|\alpha X'_1+\beta X'_2\|_2^2\le b_j .
```
Thus $`Y_j=\alpha X'_1+\beta X'_2`$ and the temporary pair itself
is aligned, since its real inner product attains $`K_{12}`$.

The presence of a column with positive product forces one with
**negative** product, by orthogonality of the rows of $\Gamma$.
For that negative column the first argument works for every aligned
pair. Taking the right Gram of the corresponding linear combination
shows that
```math
 X_1^*X_2+X_2^*X_1
```
is independent of the alignment. Indeed its coefficient is the
nonzero product of the two signed scalars and the other terms
are fixed. Consequently the right Gram of
$`\alpha X_1+\beta X_2`$ is also independent of the alignment.
It equals $`Y_j^*Y_j`$ by the temporary calculation. Equal right
Grams give a unitary on the left, even at deficient rank. Rotate
each such $Y_j$ accordingly. The real inner products again equal
$c_j$, proving (1) with one common pair throughout.

Hence in these coordinates
```math
 T=M(\Gamma\otimes I_d),\qquad M=XX^*\succeq0,\qquad
 M_{12}=M_{21}\succeq0,\qquad T_{ij}\succeq0,
 \qquad K_{i\ell}=\mathrm{Tr}\,M_{i\ell}.                \tag{2}
```
If $`K_{12}=0`$, the block $M_{12}$ vanishes, and the two rows
of $\Gamma$ are nonnegative with disjoint supports. This is the
second equality form.

## 2. Derivative and strictness

It remains to assume $`K_{12}>0`$ and $K$ invertible. Write
$`f(P)=\mathrm{Tr}\,P\log P`$ with $`0\log0=0`$. From (2),
$`TT^*=M^2`$, so the derivative of $`\|T\|_p^p`$ at one is
$`f(M)`$. Each cell norm has derivative
```math
 \left.\frac{d}{dp}\right|_{p=1}\|T_{ij}\|_p
 =f(T_{ij})-C_{ij}\log C_{ij}.
```
For a zero block both terms are zero. The scalar table has full
row rank. At fixed table the derivative of its trace power is
$`f(K)`$, and the derivative of its trace norm in a table direction
$H$ is $`\mathrm{Tr}(\Gamma^t H)`$, by differentiating
$`\mathrm{Tr}(CC^t)^{1/2}`$. Consequently
```math
 F_T'(1+)= f(M)-\sum_{ij}\Gamma_{ij} f(T_{ij})
           -f(K)+\sum_{ij}\Gamma_{ij} C_{ij}\log C_{ij}
         =\Phi(M)-\Phi(K).
```
[The signed resolvent comparison and strictness argument](resolvent.md)
show that this is positive unless $`M=K\otimes P`$ for a positive
semidefinite $P$ of trace one. In that case $`T=C\otimes P`$.
A strictly positive derivative proves the asserted one-sided
neighborhood in all remaining cases.
