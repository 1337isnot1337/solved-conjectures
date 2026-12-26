# An irreducible obstruction to Lorentz compression

**Scope, November 29, 2026.** Taking the exterior power does put Mahler
measure into a single expanding eigenvalue. For the explicit irreducible
polynomial below, retaining the rational Galois closure of that eigenvalue
requires dimension 144 and real Witt index at least 29. Both bounds are
attained. They hold for every positive power of the eigenvalue. Thus a
Lorentz section preserving this eigenvalue cannot be obtained by changing
the invariant form, adding cyclotomic spectrum, or passing to a power.
This is an obstruction to this particular reduction, not a lower bound
settling Lehmer's conjecture or an obstruction to every geometric method.

The polynomial is a classical small-measure example, listed in
[Mossinghoff's database by exterior-root count](https://raw.githubusercontent.com/mossinghoff/Mahler-Measure-Database/main/BestByRootCount_200.txt).
That table gives $`M=1.201396186235\ldots`$ and exterior-root count two.
We prove the required properties independently below. The Galois and
linear algebra deductions are included in full; no priority claim is made
for this computation. The [standard-library checker](verify_exterior_lorentz.py)
replays the finite arithmetic certificates without numerical roots or a
computer algebra system.

## The example and the exact conclusion

Set

```math
P(x)=x^{18}+x^{17}+x^{16}-x^{13}-x^{11}-x^9-x^7-x^5+x^2+x+1.
```

**Proposition.** This polynomial is irreducible over $`\mathbb Q`$ and has
exactly two exterior roots, a conjugate pair $`\alpha,\bar\alpha`$.
Writing $`r=|\alpha|>1`$ and $`\lambda=M(P)=r^2`$, we have

```math
\frac65\lt\lambda\lt\frac{121}{100}.
```

For every integer $`n\ge1`$, the minimal polynomial $`Q_n`$ of
$`\lambda^n`$ has degree 144. Its roots comprise one root of modulus
$`r^{2n}`$, 28 of modulus $`r^n`$, 86 on the unit circle, and the 29
reciprocal interior roots. In particular:

- Every rational matrix having eigenvalue $`\lambda^n`$ has dimension
  at least 144.
- If such a matrix preserves a nondegenerate real symmetric form of
  signature $`(a,b)`$, then $`\min(a,b)\ge29`$.
- There is an integral matrix in dimension 144, with spectral radius
  $`\lambda^n`$, preserving an integral form of signature $`(115,29)`$.

Here the real Witt index means $`\min(a,b)`$. The conclusion concerns
rational matrices; over the real numbers alone, the matrix
$`\mathop{\rm diag}(\lambda^n,\lambda^{-n})`$ preserves a hyperbolic plane.
The lost property in that two-dimensional construction is rationality.

## Root location and a small Galois certificate

The reciprocal trace polynomial satisfying
$`P(x)=x^9R(x+x^{-1})`$ is

```math
R(t)=t^9+t^8-8t^7-8t^6+20t^5+19t^4-16t^3-13t^2+2t+1.
```

The Sturm variation counts at $`-\infty,-2,2,+\infty`$ are respectively
$`8,8,1,1`$. Neither endpoint is a root. Thus exactly seven roots of
$`R`$ are real, all in $`(-2,2)`$. The other two form a nonreal conjugate
pair. A real trace in $`(-2,2)`$ gives two unit roots of $`x+x^{-1}=t`$;
a nonreal trace gives one root on either side of the unit circle. This
proves the asserted root distribution for $`P`$.

The following factorizations are squarefree, and each displayed factor
is irreducible in the indicated finite field:

```math
R(t)\equiv t^9+t^8+t^4+t^2+1\pmod 2;
```

```math
R(t)\equiv
(t^2-6t+3)
(t^7+7t^6-3t^5+4t^4+2t^3+2t^2+7t+6)\pmod {17};
```

```math
R(t)\equiv
(t-3)(t^8+4t^7+4t^6+4t^5+t^4-9t^3-12t^2+13t+10)\pmod {31}.
```

Modulo 31 the polynomial $`P`$ factors as $`(x+11)(x-14)F(x)`$, where

```math
\begin{aligned}
F(x)={}&x^{16}+4x^{15}+12x^{14}+x^{13}-9x^{12}+2x^{11}
\\ &+15x^{10}+11x^9-13x^8+11x^7+15x^6+2x^5
\\ &-9x^4+x^3+12x^2+4x+1.
\end{aligned}
```

The checker verifies these claims using polynomial division and the
finite-field irreducibility criterion: a degree-$`d`$ polynomial $`f`$
over $`\mathbb F_p`$ is irreducible precisely when
$`x^{p^d}\equiv x\pmod f`$ and
$`\gcd(f,x^{p^{d/q}}-x)=1`$ for every prime divisor $`q`$ of $`d`$.

Let $`G_R`$ be the Galois group of $`R`$. Irreducibility modulo two
makes it transitive on nine roots. The factorization modulo 31 gives
an eight-cycle fixing one root. The stabilizer of this root is therefore
transitive on the remaining roots, so $`G_R`$ is doubly transitive.
The factorization modulo 17 gives a permutation of cycle type $`(2,7)`$;
its seventh power is a transposition. Double transitivity conjugates
this transposition to every transposition. Hence $`G_R=S_9`$.

Let $`G`$ be the Galois group of $`P`$. The nine reciprocal pairs of
roots are blocks for $`G`$, and its action on these blocks is $`S_9`$.
The modulo-31 factorization of $`P`$ gives a permutation $`g`$ consisting
of a 16-cycle and two fixed roots. Inversion commutes with $`g`$ and
has no fixed root. On the 16-cycle it is the eighth power of that
cycle. The two fixed roots form the ninth reciprocal pair. Consequently
$`g^8`$ flips exactly eight reciprocal pairs and fixes the ninth.

Conjugating by $`G`$ gives the sign vector with eight ones and one zero
at any desired position. Adding two such vectors over $`\mathbb F_2`$
gives a flip of any two pairs. Thus the kernel of the action on trace
roots contains every even sign flip. Together with transitivity on
the pairs, this also makes $`G`$ transitive on the 18 individual roots.
It proves that $`P`$ is irreducible over $`\mathbb Q`$.

## Why the exterior products cannot collapse, even after powers

Choose one representative $`z_i`$ from each reciprocal pair, with
$`z_1=\alpha`$, $`z_2=\bar\alpha`$ and $`|z_i|=1`$ for $`3\le i\le9`$.
These nine numbers are multiplicatively independent modulo roots of
unity. To prove this, suppose

```math
\prod_{i=1}^9 z_i^{m_i}=\zeta,
\qquad m_i\in\mathbb Z,
\qquad \zeta\text{ a root of unity}.
```

Apply the available Galois automorphism flipping pairs one and three,
and divide the original equality by its image. Taking absolute values
gives $`r^{2m_1}=1`$, so $`m_1=0`$. For any index $`i`$, first apply a
Galois automorphism sending pair $`i`$ to pair one. The exponent of
$`z_1`$ in the transformed relation is $`m_i`$ or $`-m_i`$; the same
argument forces it to vanish. Therefore all $`m_i=0`$.

Consider the 144 products

```math
\mathcal S=
\{z_i^\varepsilon z_j^\delta:
1\le i\lt j\le9,\quad \varepsilon,\delta\in\{1,-1\}\}.
```

They are distinct, none equals one, and no quotient of two distinct
members is a root of unity. This follows immediately from the proved
multiplicative independence. In particular, raising every member to
any positive integer power preserves distinctness.

The Galois group is transitive on $`\mathcal S`$: its projection
$`S_9`$ moves the chosen pair of indices anywhere, and the even sign
flips set the two selected signs arbitrarily, using a third unselected
index if one additional flip is needed. The same transitivity holds
for the powered set $`\mathcal S^n`$. Since $`\lambda=z_1z_2`$, we obtain

```math
Q_n(y)=\prod_{\beta\in\mathcal S}(y-\beta^n).
```

This is a monic irreducible integer polynomial of degree 144. The
integrality follows because all its roots are algebraic integers and
its coefficients are Galois invariant. The root set is invariant under
inversion, so $`Q_n`$ is reciprocal with constant term one.

For $`n=1`$, the exterior-square characteristic polynomial is exactly

```math
\det(yI-\bigwedge^2 C_P)
=(y-1)^9Q_1(y).
```

The nine omitted products pair each root with its reciprocal. The
remaining products outside the unit circle consist of $`\alpha\bar\alpha`$
and the 28 products of either exterior root with one of the 14 unit
roots. Their moduli are $`r^2`$ and $`r`$, respectively. There are 29
reciprocal interior products and $`144-58=86`$ unit products. Powering
changes the moduli as stated without creating coincidences. This proves
the degree and root-count claims for every $`n`$.

As an independent arithmetic cross-check, the script constructs the
degree-153 exterior polynomial from the identities

```math
s_j=\sum_{P(\alpha)=0}\alpha^j,
\qquad
\mathop{\rm tr}((\bigwedge^2 C_P)^j)
=\frac{s_j^2-s_{2j}}2
```

and Newton's recurrence. It verifies $`Q_1(1)=-5537520119`$ and that
$`Q_1`$ is squarefree modulo three. These checks are redundant with
the Galois argument but replay the actual exterior construction.

## The minimum possible index and the available arithmetic section

If a real isometry $`A`$ preserves a nondegenerate symmetric form $`B`$,
its expanding real generalized eigenspace is totally isotropic. Indeed,
for vectors $`u,v`$ in that space, $`A^{-m}u,A^{-m}v\to0`$, and

```math
B(u,v)=B(A^{-m}u,A^{-m}v)\longrightarrow0.
```

A form of signature $`(a,b)`$ has no totally isotropic subspace larger
than $`\min(a,b)`$. For rational $`A`$, having eigenvalue $`\lambda^n`$
forces its characteristic polynomial to contain $`Q_n`$. Its expanding
space therefore has real dimension at least 29. This proves the lower
bound on the index. It also rules out a Lorentz form in any dimension,
including after adding auxiliary eigenvalues on the unit circle.

The index bound is attained, not just necessary. Let $`C_n`$ be the
integral companion matrix of $`Q_n`$, and put

```math
(H_n)_{ij}=\sum_{Q_n(\beta)=0}\beta^{i-j},
\qquad 0\le i,j\le143.
```

Reciprocity makes $`H_n`$ symmetric. Newton's identities make its entries
integers, and the trace pairing gives $`C_n^{\mathsf T}H_nC_n=H_n`$.
This is the construction proved in [the geometry note](hyperbolic-geodesics.md).
For completeness, each real reciprocal pair off the unit circle gives
a plane of signature $`(1,1)`$; a nonreal off-circle quadruple gives
$`(2,2)`$; a conjugate unit pair gives a positive plane. The roots are
distinct, so the pairing is nondegenerate. With 29 exterior roots its
signature is $`(144-29,29)=(115,29)`$. The unique largest root modulus
is $`\lambda^n`$, proving the realization assertion.

The original degree-18 trace form has signature $`(16,2)`$. In general,
if a real form has signature $`(p,q)`$, its exterior-$`k`$ form has
positive and negative dimensions

```math
\sum_{j\text{ even}}\binom qj\binom p{k-j},
\qquad
\sum_{j\text{ odd}}\binom qj\binom p{k-j},
```

with out-of-range binomial coefficients zero. This follows by taking
wedge products of an orthogonal basis: the sign is $`(-1)^j`$ when
$`j`$ negative basis vectors are chosen. Here the exterior-square
signature is $`(121,32)`$.

The smallest rational invariant subspace of $`\bigwedge^2 C_P`$
containing the $`\lambda`$ eigenline is the 144-dimensional
$`Q_1`$ constituent. It is available over $`\mathbb Q`$ as
$`\mathop{\rm im}(\bigwedge^2 C_P-I)`$; the complementary eigenspace
has eigenvalue one. Hence the arithmetic section itself can be taken.
It is the proposed Lorentz signature on that section which is impossible.

## Certifying that the example has small measure

The decimal value from the database is not used in the proof. Starting
with $`P`$, the checker applies 13 exact Graeffe iterations. If
$`A(x)=E(x^2)+xO(x^2)`$ is monic of degree $`d`$, the polynomial

```math
(-1)^d(E(y)^2-yO(y)^2)
```

is monic with roots the squares of the roots of $`A`$. Write the
result after 13 iterations as $`A(y)=\sum_{j=0}^{18}a_jy^j`$. Then
$`M(A)=M(P)^{8192}`$. The elementary coefficient bound and Jensen's
inequality give

```math
\max_j\frac{|a_j|}{\binom{18}j}
\le M(A)\le\left(\sum_j a_j^2\right)^{1/2}.
```

The script verifies, with integers only, that some coefficient satisfies
$`|a_j|5^{8192}>\binom{18}j6^{8192}`$ and that
$`(\sum_j a_j^2)100^{16384}\lt121^{16384}`$. These certify the
strict interval $`6/5\lt M(P)\lt121/100`$.

Run the complete replay from the repository root:

```sh
python3 research/lehmer-mahler-measure/verify_exterior_lorentz.py
```

## What this leaves for the geometric approach

The tensor operation captures all of the expansion, and an arithmetic
section containing that expansion exists. The example proves that its
Galois closure need not have real rank one, even for an irreducible
reciprocal input with measure below 1.21 and only two exterior roots.
Any proposed passage from this section to an arithmetic hyperbolic
geodesic must change something beyond the invariant form, the power,
or cyclotomic auxiliary spectrum.

The same counting argument has a general conditional form. For a
degree-$`2d`$ reciprocal polynomial with two exterior conjugate roots,
at least one unit pair, and a Galois action containing all even pair
flips and projecting onto $`S_d`$, the Mahler measure has degree
$`4\binom d2=2d(d-1)`$ and exactly $`4d-7`$ exterior conjugates.
These counts persist under every positive power. Thus capturing the
single maximal exterior eigenvalue can increase the minimum index
from two to a quantity growing with the original degree. This
conditional statement does not assert the existence of arbitrarily
large-degree examples with a uniformly small Mahler measure.

A proof of the unrestricted Mahler gap would still need an arithmetic
estimate that controls the expanding section with its full conjugacy
orbit, or a different construction with a proved bound relating its
geodesic length to $`\log M(P)`$. No such degree-uniform estimate is
established here.
