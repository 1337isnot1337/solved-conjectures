# Tensor sections for the Mahler gap

**Research audit, 2026-11-29.** The tensor encoding is exact, but no Mahler
gap for unrestricted reciprocal inputs is obtained. The calculations below identify
what an existence-style tensor argument would still have to prove. They
are method diagnostics for [issue #359](https://github.com/1337isnot1337/solved-conjectures/issues/359),
not a new resolution or a priority claim. The related
[geodesic route](hyperbolic-geodesics.md) keeps the same distinction.

Rivin's tensorCSP work points to the constraint-counting construction of
Kourtis, Chamon, Mucciolo and Ruckenstein: local tensors encode constraints,
and contraction counts compatible assignments. For Mahler measure the
natural replacement is a transfer operator. Its asymptotic growth rate,
rather than nonvanishing of one contraction, is the target.
[Rivin](https://impurethoughts.substack.com/p/tensor-networks-meet-self-maintaining),
[Kourtis et al.](https://arxiv.org/abs/1805.00475v2).

There is also a finite modular coloring formulation with two signed convolution constraints. On sufficiently large prime cycles either reflection section has a count whose maximal growth rate over the color modulus is half the logarithmic measure of the isolated reciprocal factor. For each fixed modulus the prime-cycle sections eventually contain only the zero coloring. [Exact reflection counts](reflection-sections-of-cyclic-signed-coloring-tensors.md).

## Exact encoding

Let $`P`$ be monic of degree $`D`$, let $`C`$ be its companion matrix,
and write its roots, with multiplicity, as $`\alpha_1,\ldots,\alpha_D`$.
The matrix of $`\bigwedge^k C`$ consists of signed minors of $`C`$ and
has integer entries. Over the complex numbers its eigenvalues are
the products of $`k`$ distinct indexed roots. Triangularizing $`C`$
proves this even when $`C`$ is not diagonalizable. Hence

```math
M(P)=\max_{0\le k\le D}\rho(\bigwedge^k C),
```

where $`\rho`$ is the spectral radius and the zeroth exterior power is
the scalar $`1`$. The maximizing grade can be chosen as the number of
roots outside the unit circle. This is the precise version of selecting
the expanding tensor section.

For any $`k,n`$, the integer

```math
Z_{k,n}=\mathop{\mathrm{tr}}((\bigwedge^k C)^n)
       =e_k(\alpha_1^n,\ldots,\alpha_D^n)
```

is a closed tensor contraction: sum over cyclic sequences of basis
indices and multiply the corresponding matrix entries. These entries
can be negative. Thus it is a signed sum, not generally a nonnegative
count of colorings. A nonzero $`Z_{k,n}`$ does not by itself give a
uniform lower bound for $`M(P)`$.

One can eliminate sign cancellation from a different contraction by
putting $`B=\bigoplus_{k=0}^D\bigwedge^k C`$ and taking

```math
S_n=\mathop{\mathrm{tr}}((B^n)^T B^n)
   =\sum_{i,j}(B^n_{ij})^2.
```

This is a nonnegative integer and
$`\lim_{n\to\infty}S_n^{1/(2n)}=\rho(B)=M(P)`$.
The limit follows from the usual spectral-radius formula for matrix
norms; possible Jordan factors contribute only polynomial growth.
But $`S_n\ge1`$ even for cyclotomic $`P`$, owing to the zeroth exterior
grade. Nonvanishing is therefore much weaker than the needed exponential
growth gap.

## An exact obstruction to a fixed collection of sections

Use the reciprocal polynomial

```math
Q(x)=x^4-x^3-x^2-x+1,
\qquad Q_L(x)=Q(x^L).
```

The identity
$`x^{-2}Q(x)=(x+x^{-1})^2-(x+x^{-1})-3`$ shows that $`Q`$ has one
real root $`\lambda>1`$, its inverse, and two unit-circle roots. Indeed,
the two values of $`x+x^{-1}`$ are $`(1\pm\sqrt{13})/2`$;
one is greater than $`2`$ and the other lies strictly between $`-2`$
and $`2`$. In particular, $`M(Q)=\lambda>1`$.

Each root of $`Q`$ gives $`L`$ roots of $`Q_L`$ of modulus its
$`L`$th root. Consequently

```math
M(Q_L)=\lambda,
\qquad
\rho(\bigwedge^k C_L)=\lambda^{k/L}\quad(0\le k\le L).
```

Thus every fixed exterior grade has spectral radius tending to one,
although the full Mahler measure is constant. A maximizing grade grows
with $`L`$. The tensor encoding cannot discard that dependence.

There is also exact indistinguishability at bounded trace depth:

```math
\mathop{\mathrm{tr}}((\bigwedge^k C_L)^n)=0
\quad\text{if }k\ge1\text{ and }kn\lt L.
```

To prove this, sum the $`r`$th powers of the $`L`$ roots lying above
each root of $`Q`$. The sum is zero unless $`L`$ divides $`r`$.
Hence $`\mathop{\mathrm{tr}}(C_L^r)=0`$ for $`1\le r\lt L`$.
Newton's identities applied to the eigenvalues of $`C_L^n`$ then
give the displayed assertion. The same sections vanish for the
cyclotomic control $`x^{4L}+1`$. Therefore any fixed finite list of
these closed trace sections fails to distinguish those two families
once $`L`$ is sufficiently large.

This claim is about the specified sections, not an impossibility theorem
for arbitrary tensor algorithms. Reading other entries, using an exterior
grade increasing with the degree, or exploiting further arithmetic
structure can distinguish the polynomials.

## Nonzero resultants can remain units for arbitrarily long

The full alternating contraction is

```math
R_n(P)=\det(I-C^n)
      =\sum_{k=0}^D(-1)^k Z_{k,n}.
```

For the even-degree $`Q_L`$, the resultant identity gives

```math
R_n(Q_L)=\prod_{\zeta^n=1}Q_L(\zeta)=(-1)^n
\quad\text{whenever }n\mid L.
```

Here $`\zeta^L=1`$ and $`Q(1)=-1`$. Given any finite cutoff
$`R`$, choose $`L`$ divisible by $`1,\ldots,R`$. All the cyclic
resultants through that cutoff are then nonzero integer units,
while $`M(Q_L)=\lambda>1`$. This is an obstruction to a proposed
universal cutoff at which a noncyclotomic input must give a resultant
of absolute value at least two. No irreducibility of $`Q_L`$ is claimed.
The uniform-gap problem includes these inputs, but a method explicitly
reducing to irreducibles could use that extra information.

## A quantitative property that would suffice

For a nonnegative integer matrix $`T`$, if $`(T^r)_{ii}\ge2`$, then
$`(T^{jr})_{ii}\ge2^j`$ and hence $`\rho(T)\ge2^{1/r}`$.
Thus a useful section theorem could supply a nonnegative transfer
operator whose growth is bounded above by $`M(P)`$, together with two
returning walks of one universally bounded length. Neither such an
operator nor such a universal return-length bound is established here.

The bound on return length cannot be omitted even in a positive integral
model. The directed graph with edges $`i\to i+1`$ for
$`0\le i<n-1`$ and edges $`n-1\to0,n-1\to1`$ has a primitive
zero-one adjacency matrix. Its Perron root $`r_n`$ satisfies

```math
r_n^n=r_n+1,
\qquad 1\lt r_n<2^{1/(n-1)},
```

so it tends to one. The graph is strongly connected and has cycles of
coprime lengths $`n`$ and $`n-1`$, proving primitivity. The upper bound
follows from $`r_n+1<2r_n`$. Positivity and integrality alone therefore
do not yield a uniform growth gap. These matrices are controls for the
proposed inference; their Perron roots are not being identified with the
Mahler measures of their characteristic polynomials.

## Matrix Schur sections: the arithmetic coefficient needed

The following conditional tools retain the useful part of the matrix
approach. They do not supply a realization for an arbitrary reciprocal
polynomial and settle no new Lehmer case. The scalar coefficient argument
belongs to the Salem–Siegel–Smyth method; the constant below already occurs
in the preliminary bound in Smyth's proof.
[Smyth (1971)](https://doi.org/10.1112/blms/3.2.169),
[Pengo, Theorem 1.16](https://www.uni-goettingen.de/de/document/download/cc18a205a1480f601ca43586085ef080.pdf/Pengo-Goettingen2024.pdf).

Let $`F,G`$ be analytic $`s\times s`$ matrix functions on the unit disk,
contractive in operator norm, with a common invertible constant
$`F(0)=G(0)=A`$. Suppose their quotient near zero has first nonzero
coefficient

```math
\Psi(z)=F(z)G(z)^{-1}=I+z^r C+O(z^{r+1}),\qquad r\ge1.
```

Write $`a=\sigma_{\min}(A)>0`$ and $`h=-\log|\det A|`$. If
$`\|C\|_{\mathrm{op}}\ge1`$, then

```math
a\le\frac{\sqrt{17}-1}{4},
\qquad h\ge\log\frac{1+\sqrt{17}}4.
```

Here is a proof including the coefficient estimate. For any analytic
contraction $`H(z)=A+\sum_{j\ge1}H_jz^j`$, averaging
$`H(\zeta z)`$ over $`\zeta^r=1`$ gives a contraction of the form
$`K(z^r)`$, where $`K(0)=A`$ and $`K'(0)=H_r=B`$.
Parseval, applied to $`K(z)(u+zv)`$ and retaining its first two
coefficients, gives

```math
\|Au\|^2+\|Bu+Av\|^2\le\|u\|^2+\|v\|^2.
```

For $`\|A\|_{\mathrm{op}}\lt1`$, optimizing over $`v`$ yields
$`B^*(I-AA^*)^{-1}B\le I-A^*A`$. Both defect matrices are at most
$`(1-a^2)I`$, so $`\|H_r\|_{\mathrm{op}}\le1-a^2`$.
Applying this first to $`\delta H`$ and then letting
$`\delta\uparrow1`$ proves the same assertion for a non-strict
contraction. This is the usual operator Schur coefficient estimate;
the defect-operator formulation is also given in
[Arlinskiĭ, Theorem 1.1](https://files.ele-math.com/articles/oam-03-03.pdf).
Since $`F=\Psi G`$, comparison at degree $`r`$ now gives

```math
F_r-G_r=CA,
\qquad
a\le a\|C\|_{\mathrm{op}}
\le\|CA\|_{\mathrm{op}}
\le2(1-a^2).
```

Finally, every singular value of $`A`$ is at most one, so
$`|\det A|\le a`$, proving the claimed bound for $`h`$.

A nonzero integer matrix $`C`$ satisfies the required norm bound.
So does any matrix similar to a nonnilpotent integer matrix: the product
of that integer matrix's nonzero eigenvalues is a nonzero integer,
forcing spectral radius at least one. Similarity to a nonzero nilpotent
integer matrix alone does not suffice. This distinction matters when a
positive metric is changed to the Euclidean metric: entrywise integrality
need not survive that change.

For comparison, direct Frobenius Parseval gives the weaker, but useful,
dimension-independent estimate

```math
\sum_{j\ge1}\|F_j\|_F^2\le s-\|A\|_F^2\le2h,
\qquad
\|C\|_F^2\le8h e^{2h}.
```

The second inequality follows from $`F_r-G_r=CA`$,
$`\sigma_{\min}(A)\ge|\det A|=e^{-h}`$, and the same bound for
$`G`$. Thus $`\|C\|_F\ge1`$ already implies $`h>1/10`$;
indeed $`(4/5)e^{1/5}\lt1`$.

If the stronger normalization $`A=\rho U`$ holds, with $`U`$ unitary
and $`0\lt\rho\lt1`$, the Schur estimate bounds the defect per
dimension directly:

```math
-\log\rho\ge\log\frac{1+\sqrt{17}}4
\quad\text{provided }\|C\|_{\mathrm{op}}\ge1.
```

In particular, similarity to an invertible integer coefficient suffices;
its determinant has absolute value at least one. The earlier Frobenius
argument in this case gives $`\rho^2\le4/5`$, because
$`\|C\|_F\ge\sqrt{s}`$ and each nonconstant coefficient tail has
squared Frobenius norm at most $`s(1-\rho^2)`$. The sharper Schur
bound needs neither invertibility nor this Frobenius lower bound.
Equal moduli of the poles do not by themselves imply $`A=\rho U`$.

## Constructive inner factorization and its exact determinant budget

Let $`M,N`$ be complex square polynomial matrices with
$`M(0)=N(0)=I`$, and suppose $`\Psi=NM^{-1}`$ is unitary on the
unit circle wherever defined. There are rational inner matrices $`F,G`$
with

```math
\Psi=FG^{-1},\qquad F(0)=G(0)=A,
\qquad -\log|\det A|=m(\det M).
```

Here $`m`$ denotes logarithmic Mahler measure. The equality has no extra
factor of the matrix size. It counts the chosen denominator determinant;
it need not be the minimal pole budget when numerator and denominator
have common factors.

For completeness, construct the factorization by removing zeros of
$`\det M`$ inside the disk. At such a zero $`a`$, let $`E`$ be the
orthogonal projection onto $`\ker M(a)^*`$ and put

```math
b_a(z)=\frac{z-a}{1-\overline a z},
\qquad B_a(z)=I-E+b_a(z)E.
```

Since $`EM(a)=0`$, the matrix

```math
M_1=B_a^{-1}M
   =(I-E)M+\frac{1-\overline a z}{z-a}EM
```

is polynomial. Put $`e=\dim\ker M(a)^*`$. Its determinant is
$`\det M/b_a^e`$, so the zero at $`a`$ loses exactly $`e`$
multiplicities and only zeros outside the disk are added.
The constant matrix stays invertible:
$`a\ne0`$ and $`B_a(0)`$ is invertible. Repeating terminates and
gives $`M=GO`$, where $`G`$ is the ordered product of these elementary
inner matrices and $`\det O`$ has no zero in the disk. Consequently

```math
-\log|\det G(0)|
=\sum_{\substack{\det M(a)=0\\ |a|\lt1}}
  \mathrm{mult}(a)\log\frac1{|a|}
=m(\det M).
```

The last equality is Jensen's formula and $`\det M(0)=1`$.
These are the standard Blaschke–Potapov factors; see
[Alpay–Jorgensen–Lewkowicz, Section 3](https://www.opuscula.agh.edu.pl/vol36/6/art/opuscula_math_3642.pdf).
The construction is included to make the determinant accounting explicit.

Set $`F=NO^{-1}=\Psi G`$. This is analytic in the disk and unitary
on the circle except at finitely many possible singularities. Those
singularities are removable: a genuine rational pole would be unbounded
along the circle, whereas every entry has absolute value at most one
there. The maximum principle then makes $`F`$ contractive. Finally,
$`M(0)=G(0)O(0)=I=N(0)`$ gives $`F(0)=G(0)=O(0)^{-1}`$.
This factors the denominator on the left and clears the poles of
$`\Psi`$ on the right, consistently with $`F_r-G_r=CA`$ above.

If $`M,N\in\mathbb Z[z]^{s\times s}`$ and $`\Psi`$ is nonconstant,
its first nonzero Taylor coefficient after $`I`$ is a nonzero integer
matrix. The preceding criterion therefore bounds $`m(\det M)`$ below
by $`\log((1+\sqrt{17})/4)`$. This is a conditional realization
criterion, not a construction for the unresolved reciprocal inputs.
The explicit skew-symmetric norm realizations considered here are already
controlled more strongly by elementary norm inequalities.

## Salem poles and the established half-norm construction

A rational matrix function over $`\mathbb Q`$ which is unitary on the
unit circle cannot have a genuine pole there. If a reduced scalar entry
had an irreducible denominator factor with one unit-circle root, that
root would be a pole; equivalently, removability forces cancellation of
the entire irreducible factor over $`\mathbb Q`$. Thus a rational
unitary loop whose only possible finite poles are roots of a Salem
polynomial has no finite poles at all. It is polynomial, and normalization
$`\Psi(0)=I`$ forces it to be constant by Parseval. This obstructs that
specific positive-unitary realization preserving the Salem pole set;
it does not rule out other tensor sections.

There is an established way to change the pole set. For a Salem number
$`\tau`$ of degree $`2r`$, choose one root from each reciprocal pair
and multiply the choices. These are the **Salem half-norms** of
[Dubickas–Smyth (2001), Section 2](https://doi.org/10.1017/S001309159900098X).
Every conjugate of a chosen product has modulus $`\tau`$ or
$`\tau^{-1}`$, with exactly half on each circle. If its degree is
$`e`$, its logarithmic Mahler measure is therefore
$`(e/2)\log\tau`$. The products can split into several Galois orbits.
This removes unit-circle conjugates but introduces a dimension factor
in the scalar determinant budget. To use the scalar-unitary matrix
refinement above, one still needs an actual arithmetic realization with
$`A=\rho U`$ and the required coefficient norm. Neither the equal
pole radii nor the half-norm construction establishes those conditions.

The required cost must also be stated: if a realization gave
$`-\log\rho\le c\log\tau`$ for an absolute constant $`c>0`$, the
criterion would imply $`\tau\ge((1+\sqrt{17})/4)^{1/c}`$.
Cost $`c=1`$ is already incompatible with the known Lehmer number
$`\tau\approx1.17628`$, which is smaller than
$`(1+\sqrt{17})/4\approx1.28078`$. A larger fixed cost, for example
$`c=2`$, would avoid that immediate contradiction but still requires
the missing realization.
[Lehmer's example and target](README.md#the-target-and-earlier-work).

## Replay and remaining target

[verify_tensor_geometry.py](verify_tensor_geometry.py) checks the signed
exterior-power identities, the unit-resultant controls, and the integral
isometries used in the geodesic note, using exact integer and rational
arithmetic. Its finite tests are implementation checks, not evidence
that the unrestricted gap has been proved.

The matrix arguments above are analytic proofs with stated standard
dependencies; that replay script does not verify them or construct the
missing arithmetic realization.

**Independent review receipts, 2026-11-29.** The coordinating agent and
the separate `prove_five_flow` agent each checked the written matrix
coefficient estimates, arithmetic norm condition, factorization and
determinant accounting, rational Salem-pole cancellation, half-norm mass
formula, and fixed-cost qualification. Neither found a mathematical
correction. These reviews verify the conditional tools, not the missing
realization or a new Lehmer case.

The missing theorem remains a uniform growth bound that uses the special
arithmetic origin of the transfer operator and survives increasing
degree. The elementary obstacles above do not rule out that theorem.
