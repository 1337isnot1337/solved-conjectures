# A unique finite correction test for rational unit-frame constructions

This note gives an exact supporting reduction for the Mahler campaign. It
constructs a rational starting frame for one copy of the canonical
isometry of every Salem polynomial, then decides whether that frame can
be completed by positive finite-order directions and fixed directions
to an integral symmetric maximal unit frame. The test has one candidate, with no mass
search or period search. It is not a proof that a passing frame always
exists, and is not presented as a standalone resolution or priority claim.

The target model and its uniform spectral gap are proved in
[the unit-cusp note](unit-cusp-gap.md). The scalar
[periodic-completion note](periodic-cusp-completion.md) supplies related
constructions; the period argument needed here is elementary.

## Rational input and the completion problem

Let $`W`$ be a rational vector space with a nondegenerate rational
symmetric form $`J`$ of negative index $`m`$, and let $`C`$ be a rational
isometry. Assume its characteristic polynomial is monic integral, has
constant term $`\pm1`$, and has no cyclotomic factor. Let
$`V:\mathbb Q^k\to W`$ be injective, with $`k\ge m`$, and require

```math
W=\mathop{\rm span}_{\mathbb Q}\{C^jVx:j\in\mathbb Z,\ x\in\mathbb Q^k\}.
```

Write

```math
F_j=V^TJC^jV,\qquad F_j=F_j^T,
\qquad S=F_0-F_1,
\qquad D=I_k-S\ge0,
\qquad D_{aa}\lt\frac14\quad(1\le a\le k).
```

The symmetry implies $`F_{-j}=F_j`$. All matrices are rational. Fix a
period $`N\ge2`$ of $`F_j-F_0`$ modulo entrywise integer matrices. Such a
period is effective: the monic unit characteristic polynomial gives a
full $`C`$-stable lattice, and reduction of its integral matrix modulo
a common denominator gives a finite invertible group. A period may be
doubled to ensure $`N\ge2`$. The hypotheses allow singular $`D`$,
including $`D=0`$; they do not require equal diagonal displacements.

A correction is a real symmetric matrix sequence $`H_j=H_{-j}`$ which
is positive definite in the Gram sense: every finite block Toeplitz
matrix $`[H_{b-a}]_{a,b}`$ is positive semidefinite. Require

```math
H_0-H_1=D,
\qquad
G_j:=F_j+H_j-F_0-H_0\in M_k(\mathbb Z).
```

Then $`G_0=0`$ and $`G_1=-I_k`$. The objective is an even integral
orbit lattice with these Gram matrices, whose negative index is exactly
$`k`$. Its initial columns and their images form a unimodular
hyperbolic space $`U^k`$, so this index condition makes the unit frame
maximal. The source-cyclicity and noncyclotomic hypotheses prevent
unused or cancelling source summands from distorting the index test.

## Every correction has the prescribed period

A Hilbert-space Gram realization writes
$`(H_j)_{ab}=\langle u_a,R^ju_b\rangle`$ for an orthogonal operator
$`R`$. No finite-order assumption is needed at this stage. Put
$`w_a=(I-R)u_a`$, so $`\|w_a\|^2=2D_{aa}`$.

The integrality conditions and the residue period imply
$`(H_{j+N}-H_j)_{ab}\in\mathbb Z`$. Consequently

```math
\|w_a\|^2-\langle w_a,R^Nw_a\rangle
\in\mathbb Z\cap[0,4D_{aa}]=\{0\}.
```

Here $`4D_{aa}\lt1`$ is essential; zero diagonal entries are allowed.
Thus $`R^Nw_a=w_a`$. The vector
$`x=R^Nu_a-u_a`$ is fixed by $`R`$, because $`(I-R)x=0`$; it is also
perpendicular to every fixed vector of $`R`$. Hence $`x=0`$. Every
$`u_a`$ is fixed by $`R^N`$, and all entries of $`H`$ are
$`N`$-periodic. We can therefore use the finite-dimensional span of
these finite orbits, with $`R^N=I`$.

## The finite test

Choose literal periodic representatives by taking the entrywise
fractional part

```math
r_j=(F_0-F_j)\bmod\mathbb Z\in[0,1)^{k\times k},
\qquad j\in\mathbb Z/N\mathbb Z.
```

They are symmetric both in the matrix indices and under $`j\mapsto-j`$,
with $`r_0=0`$ and $`r_1=S\bmod\mathbb Z`$. Apply the **cyclic** Laplacian

```math
(Lr)_j=2r_j-r_{j-1}-r_{j+1}.
```

At $`N=2`$, the two equal neighbours are both counted. The actual
sequence $`LF_j`$ need not be periodic; it must not be substituted into
an integer cycle-image argument. Its residues agree with $`-Lr`$.

There is only one possible displacement Gram sequence:

```math
B_j=(Lr)_j-\mathop{\rm round}((Lr)_j),
```

where rounding is entrywise to the nearest integer. A tie is an
immediate rejection. Perform the following checks.

1. Require $`B_0=2D`$ and
   $`(B_j)_{ab}^2\le4D_{aa}D_{bb}`$ for every entry.
2. Require $`\sum_j B_j=0`$ and positive semidefiniteness of the rational
   block-circulant matrix $`[B_{b-a}]_{a,b=0}^{N-1}`$.
3. Let $`g`$ be the unique mean-zero periodic solution of $`Lg=B`$.
   Put $`A_0=F_0+g_0`$ and require

```math
n_+(A_0)=k-m.
```

Here $`n_+`$ counts strictly positive eigenvalues. Equivalently, $`A_0`$
must have exactly $`m`$ **nonpositive** eigenvalues, counting zeros.
All computations are rational linear algebra; no numerical eigenvalue
tolerance is part of the criterion.

An explicit unnormalized convolution for the third step is

```math
\kappa_j=\frac{j(N-j)}{2N},
\qquad
g_j=-\sum_{a=0}^{N-1}\kappa_{j-a}B_a.
```

Indeed $`L\kappa=N^{-1}\mathbf{1}-e_0`$, and $`\sum_aB_a=0`$ makes
this solution mean zero. This formula also holds for $`N=2`$.

**Criterion.** The test succeeds if and only if a correction gives the
required maximal unit-frame orbit construction for this rational input.
If it succeeds, the output retains the source characteristic polynomial
and adds only cyclotomic factors. If either of the first two checks
fails, no correction exists at all. If only the signature check fails,
the resulting orbit form has excess negative index. A failed test does
not exclude a different rational frame for the same source.

## Uniqueness, positivity and integral reconstruction

For any correction, $`B=LH`$ is the Gram sequence of the displacement
vectors $`w_a`$, with $`B_0=2D`$. Cauchy--Schwarz gives
$`|(B_j)_{ab}|\le2\sqrt{D_{aa}D_{bb}}\lt1/2`$, including zero rows
when $`D_{aa}=0`$. Its zero Fourier
coefficient vanishes, and the integrality requirement gives
$`B_j-(Lr)_j\in M_k(\mathbb Z)`$. The strict entry bound leaves at most
one such value, proving the nearest-integer rule. The squared test uses
only rational arithmetic.

Conversely, the nonzero Fourier matrices of the mean-zero solution are

```math
\widehat g_\ell=
\frac{\widehat B_\ell}{2-2\cos(2\pi\ell/N)},
\qquad 1\le\ell\lt N,
\qquad \widehat g_0=0.
```

The block-circulant positivity test therefore makes $`g`$ positive
definite. Every positive correction with this Laplacian is
$`H_j=g_j+P`$ for a constant positive semidefinite matrix $`P`$.
The constant matrix cancels from all $`G_j`$, so it cannot repair a
failed signature test.

It remains to establish integrality; entrywise congruence of Laplacians
alone would not suffice without the cycle-image check. Put

```math
z_j=B_j-(Lr)_j.
```

This is an integer matrix sequence, even in $`j`$, of sum zero, and

```math
z_0=2D+2r_1=2(I_k-S+r_1)\in2M_k(\mathbb Z).
```

The image of the integer cycle
Laplacian consists of sequences with sum zero and
$`\sum_jjz_j\equiv0\pmod N`$. For an even sequence of sum zero,
$`\sum_jjz_j=-Nz_0/2`$, so the second condition holds entrywise.
This includes the doubled-neighbour cycle at $`N=2`$.

Choose the integer solution $`n`$ of $`Ln=z`$ with $`n_0=0`$.
Reflection in zero makes $`n`$ even, and uniqueness modulo constants
gives

```math
n_j=g_j-g_0-r_j.
```

Thus $`G_j=F_j-F_0+g_j-g_0`$ is integral at every integer index.
Furthermore $`g_0-g_1=D`$, so $`G_1=-S-D=-I_k`$, as required.

## The signature condition and the exact target spectrum

Realize $`g`$ by rational vectors $`u_i`$ in a positive rational space
$`K`$ and a finite-order isometry $`R`$. One explicit construction uses
the rational block-circulant Gram matrix, quotients its radical, and
takes cyclic shift. Since $`g`$ has zero mean, the active space has no
fixed vector of $`R`$.

Realize the symmetric form $`-A_0`$ on its rational nondegenerate
quotient $`T`$, with spanning vectors $`h_i`$. On

```math
W\mathbin\perp K\mathbin\perp T,
\qquad \widetilde C=C\oplus R\oplus I,
\qquad e_i=(v_i,u_i,h_i),
```

the orbit pairings are exactly $`\langle e_a,\widetilde C^je_b\rangle
=(G_j)_{ab}`$. In particular the spans $`E`$ and $`\widetilde CE`$
have joint Gram matrix

```math
\begin{pmatrix}0&-I_k\\-I_k&0\end{pmatrix}.
```

The total negative index of this construction is
$`m+n_+(A_0)`$. Source cyclicity and coprimeness of the source
characteristic polynomial with all cyclotomic polynomials ensure that
the $`e_i`$ orbits span each of the three displayed summands: their
rational spectral projectors separate the source, nonfixed finite
space, and fixed space. Thus this is also the negative index of the
orbit form. It equals $`k`$ exactly in the stated test.

The restriction $`F_0`$ has at least $`k-m`$ positive directions, since
it is the restriction of an index-$`m`$ nondegenerate form to an
injective $`k`$-dimensional subspace. Also $`g_0\ge0`$. Consequently
$`n_+(A_0)\ge k-m`$: a failure gives excess negative index, not a
deficit. Null directions of $`A_0`$ are legitimate and are removed
only from the fixed auxiliary form. Requiring $`m`$ strictly negative
eigenvalues would incorrectly discard these boundary realizations.

The constant mode has no additional geometric freedom. If one realizes
$`g+P`$ instead, its positive fixed $`P`$-space and the fixed auxiliary
form $`-(A_0+P)`$ give fixed orbit projection Gram matrix $`-A_0`$.
After its radical is removed, the same index and the same $`G_j`$
remain.

The integer span of all $`\widetilde C^je_i`$ is finitely generated:
$`\widetilde C`$ satisfies a monic integral polynomial with unit
constant term. Its pairings are integral, and its generators are null,
so it is even. The displayed $`U^k`$ is unimodular and splits off
integrally. Under the signature test its orthogonal complement is
positive definite, giving the integral maximal unit-frame model.
The symmetry of every $`G_j`$ gives symmetric compressed moments in
that model. Explicitly, write its standard block coefficients as
$`Q,T,R_0`$, with $`R_0`$ acting on the positive complement. The
block-resolvent identity from the unit-cusp note is

```math
\sum_{j\ge0}G_jz^{-j-1}
=-z^{-1}\bigl[(z-z^{-1})I-Q
-T^*R_0(zI-R_0)^{-1}T\bigr]^{-1}.
```

The left side is symmetric and has invertible leading coefficient
$`-I_k`$. Its formal inverse is symmetric. Comparing coefficients on
the right gives $`Q=Q^T`$ and symmetry of every
$`T^*R_0^jT`$. The positive integral isometry $`R_0`$ has finite order.

The source characteristic polynomial is retained with all
multiplicities, while $`R\oplus I`$ contributes only cyclotomic
factors. More generally, in a larger ambient realization a cyclic
space containing $`U^k`$ at full negative index has positive invariant
orthogonal complement; such a complement cannot remove a noncyclotomic
factor. Thus the construction preserves both the source Mahler measure
and its largest expanding modulus.

## A rational starting frame for every Salem polynomial

Let $`P(z)=z^d p(z+z^{-1})`$ be irreducible Salem, with expanding root
$`\tau`$ and trace $`\lambda=\tau+\tau^{-1}`$. In
$`K=\mathbb Q(\tau)`$, write $`\overline\tau=\tau^{-1}`$ and use

```math
J(x,y)=\mathop{\rm Tr}_{K/\mathbb Q}(x\overline y),
\qquad Cx=\tau x.
```

This is an integral form on $`\mathbb Z[\tau]`$ with signature
$`(2d-1,1)`$. Each unit-conjugate plane is positive; the two real
embeddings give one positive and one negative direction.

The involution $`x\mapsto-\overline x`$ reverses $`C`$. Its fixed
half-space consists of
$`x=(\tau-\tau^{-1})a`$, $`a\in K_0=\mathbb Q(\lambda)`$.
On this space,

```math
J(x,x)=2\mathop{\rm Tr}_{K_0/\mathbb Q}((4-\lambda^2)a^2),
```

so the restricted form has signature $`(d-1,1)`$. Its displacement
form is positive definite:

```math
J(x,(I-C)x)
=\mathop{\rm Tr}_{K_0/\mathbb Q}
\bigl((\lambda-2)^2(\lambda+2)a^2\bigr)>0
\quad(a\ne0).
```

Every trace conjugate is greater than $`-2`$, and none equals two.
Polarization gives the symmetric bilinear displacement form; reversal
also makes every compressed orbit matrix symmetric.

Diagonalize this positive displacement form over $`\mathbb Q`$, with
diagonal coefficients $`a_1,\ldots,a_d>0`$. For each $`i`$, choose a
positive rational $`t_i`$ in the open interval

```math
\sqrt{\frac{3}{4a_i}}\lt t_i\lt\frac1{\sqrt{a_i}}.
```

Rational density guarantees a choice, and rational squared inequalities
give an effective search. Scale the $`i`$th basis vector by $`t_i`$.
The resulting one-copy frame satisfies

```math
k=d,\qquad m=1,\qquad
S=\mathop{\rm diag}(s_1,\ldots,s_d),\qquad
s_i=a_it_i^2\in(3/4,1),\qquad D=I_d-S>0.
```

Equal displacements are unnecessary: no rational square root of an
$`a_i`$ and no repeated source copy is required. The anti-fixed
half-space and its image under $`C`$ span $`K`$. Indeed their
intersection is zero: if both $`x`$ and $`Cx`$ are anti-fixed, then
$`Cx=C^{-1}x`$, so $`(\tau-\tau^{-1})x=0`$ and $`x=0`$.
Thus the frame is source-cyclic. Its source characteristic polynomial
is exactly $`P`$, and all residue periods and matrices in the test are
rational and effective.

A successful test therefore constructs an integral symmetric maximal
unit-frame model with characteristic polynomial $`P`$ times cyclotomic
factors. Both its Mahler measure and its largest expanding modulus are
exactly $`\tau`$. The signature test is $`n_+(F_0+g_0)=d-1`$, and
the uniform spectral-radius gap from the unit-cusp note would then
apply to this original Salem number. The rational starting frame alone
does not establish that its correction passes.

## An intrinsic arithmetic return time

The stronger bound in this section concerns the **additional equal
displacement normalization** $`S=sI`$ on a full anti-fixed half-space,
possibly repeated. It is not asserted for the unequal diagonal
normalization above. In this subclass, rational orthogonal changes of
frame and additional repeated copies cannot make the residue period
arbitrarily short. Write $`s=a/b`$ in lowest terms, and let $`Q`$ be
the rational symmetric trace operator in the normalized coordinates.
Its characteristic polynomial is a power of $`p`$. With
$`L_0(y)=2`$, $`L_1(y)=y`$, and $`L_{j+1}=yL_j-L_{j-1}`$,

```math
F_j=s(2I-Q)^{-1}L_j(Q),
\qquad
(LF)_j=sL_j(Q).
```

Indeed the displacement identity is $`F_0(2I-Q)/2=sI`$, and reversal
replaces $`C^j`$ in the compressed form by $`L_j(Q)/2`$.

If $`N`$ is any residue period, the matrix

```math
K_N=F_0-F_N=sA_N(Q),
\qquad
A_N(y)=\frac{L_N(y)-2}{y-2}\in\mathbb Z[y]
```

is integral symmetric and positive definite. Positivity follows at
each trace conjugate: both numerator and denominator are negative at
a unit trace, and both are positive at the expanding trace. A unit
conjugate cannot be a root of unity, since $`P`$ is irreducible Salem.

In particular $`sA_N(\lambda)`$ is an algebraic integer. Since
$`A_N(\lambda)`$ is also integral and $`\gcd(a,b)=1`$, Bezout's identity
gives

```math
A_N(\lambda)\in b\mathcal O_{K_0},
\qquad
b^d\le \mathop{\rm N}_{K_0/\mathbb Q}A_N(\lambda).
```

Pairing the reciprocal conjugates gives the exact norm identity and
the estimate

```math
\mathop{\rm N}_{K_0/\mathbb Q}A_N(\lambda)
=\left|\frac{\mathop{\rm Res}(P,z^N-1)}{P(1)}\right|
\le\frac{4^{d-1}(\tau^N+\tau^{-N}-2)}{|P(1)|}.
```

Every unit-circle pair contributes at most four to the numerator.
Consequently every residue period satisfies

```math
\tau^N+\tau^{-N}-2
\ge4\left(\frac b4\right)^d|P(1)|,
\qquad
\sinh\frac{N\ell}{2}
\ge\left(\frac b4\right)^{d/2}\sqrt{|P(1)|},
\qquad \ell=\log\tau.
```

Here $`\ell`$ is the translation length of the original Lorentz
isometry in curvature-minus-one hyperbolic space; it is not a choice
of metric normalization for the higher-index direct sum. Its invariant
Lorentz plane has eigenvalues $`\tau,\tau^{-1}`$, hence boost parameter
$`\log\tau`$. For the
explicit $`s=49/64`$ frame, the last lower bound is
$`4^d\sqrt{|P(1)|}`$. The divisibility and norm argument uses the
trace field and $`s`$, so repeating the spectrum or rotating the full
frame does not remove it. This is a lower bound on return time, not
an obstruction to a completion with unbounded period.

This optional equal normalization is available on four copies. After
rational diagonalization, Lagrange's four-square theorem writes each
positive rational diagonal coefficient as four rational squares. Its
quaternion multiplication matrix has $`M^TM=aI_4`$, so four copies of
the displacement form are rationally isometric to $`I_{4d}`$.
Multiplying columns by $`7/8`$ gives the stated $`s=49/64`$ example.
More generally rational quaternion blocks with $`M^TM=sI_4`$ permit
every rational $`3/4\lt s\lt1`$. The least possible reduced denominator
is five, attained at $`s=4/5`$; for instance
$`(2/5)^2+(4/5)^2=4/5`$ supplies such a block. These four-copy inputs
have source $`P^4`$ and remain legitimate special cases of the test;
they are not needed for the one-copy construction.

## A single unit pairing in index two is universal

The maximal-frame requirement cannot be replaced by the existence of
one unit-paired null vector in a space of negative index two. The
following construction makes this distinction exact without increasing
the target's expanding root.

**Supporting proposition.** Let $`P`$ be an irreducible Salem polynomial
of degree $`n`$, with Salem root $`\tau`$. There is an even integral
lattice of signature $`(n,2)`$, an integral isometry $`\widetilde C`$
with characteristic polynomial $`P(z)(z^2-1)`$, and a primitive null
vector $`e`$ such that

```math
\langle e,\widetilde Ce\rangle=-1,
\qquad \langle e,\widetilde C^2e\rangle\gt0.
```

The orbit of $`e`$ generates the lattice. This particular $`e`$ cannot
be a column of a unit-paired totally isotropic two-frame, even over the
reals. The assertion does not exclude other choices of a frame in the
same space.

**Construction.** Start with the canonical rational Lorentz isometry
$`C`$ for $`P`$ used above. Choose a full $`C`$-stable lattice $`L_0`$ on which
the form is integral. Such a lattice exists: the monic unit
characteristic polynomial gives a stable lattice, and scaling that
lattice clears the rational Gram denominators. On the invariant Lorentz
plane choose a spacelike vector $`v_*`$ of norm one. With
$`\ell=\log\tau`$ its correlations are
$`\langle v_*,C^jv_*\rangle=\cosh(j\ell)`$. Therefore the three
conditions

```math
F_0\gt0,\qquad S:=F_0-F_1\lt0,
\qquad F_2-F_0\gt0,
\qquad F_j:=\langle v,C^jv\rangle
```

hold on an open neighbourhood of $`v_*`$. Choose a rational vector
in this neighbourhood and multiply it by a positive integer to obtain
$`v_0\in L_0`$. Take $`v=m v_0`$ for an integer $`m\ge2`$.
The strict inequalities survive both scalings, and every $`F_j`$ is
integral. Irreducibility of $`P`$ makes this
nonzero rational vector $`C`$-cyclic.

Put $`\delta=1-S\in\mathbb Z_{>0}`$. Adjoin two orthogonal rational
lines with vectors $`u,h`$, and extend the isometry by

```math
\langle u,u\rangle=\frac\delta2,
\qquad \widetilde Cu=-u,
\qquad
\langle h,h\rangle=-F_0-\frac\delta2,
\qquad \widetilde Ch=h.
```

The extended rational space has signature $`(n,2)`$. For
$`e=v+u+h`$ its orbit correlations are

```math
g_j=\langle e,\widetilde C^je\rangle
=F_j-F_0+\frac\delta2\bigl((-1)^j-1\bigr)\in\mathbb Z.
```

Consequently $`g_0=0`$, $`g_1=-S-\delta=-1`$, and
$`g_2=F_2-F_0\gt0`$. The source projection is cyclic, both added
components are nonzero, and $`P, z-1, z+1`$ are pairwise coprime.
Thus $`e`$ is cyclic in the whole extended space. Its first
$`n+2`$ orbit vectors form a rational basis; their integer span is
preserved in both directions by $`\widetilde C`$, since
$`P(z)(z^2-1)`$ is monic integral with constant term $`-1`$.
Their Gram entries are $`g_{b-a}`$, so this is an integral lattice.
Its basis vectors are null, which also makes the lattice even.
The unit pairing with $`\widetilde Ce`$ makes $`e`$ primitive.
The characteristic polynomial has only the stated extra factors, so
both the Mahler measure and the spectral radius remain $`\tau`$.

**Why this column cannot extend.** In any such two-frame a second
column $`f`$ would satisfy

```math
\langle f,f\rangle=0,
\qquad
f\perp e,\ \widetilde Ce,\ \widetilde C^{-1}e.
```

The last orthogonality follows from
$`\langle e,\widetilde Cf\rangle=0`$. In that order the three orbit
vectors have Gram matrix

```math
\begin{pmatrix}
0&-1&-1
\\ -1&0&g_2
\\ -1&g_2&0
\end{pmatrix}.
```

The vector $`\widetilde Ce-\widetilde C^{-1}e`$ has negative norm
$`-2g_2`$ and is perpendicular to the other two-dimensional block,
spanned by $`e`$ and $`\widetilde Ce+\widetilde C^{-1}e`$. That block
has Gram determinant $`-4`$. The triple therefore has signature
$`(1,2)`$, so its orthogonal complement is positive definite. It
contains no nonzero null $`f`$. This proves the obstruction for the
constructed column; it does not settle the existence of an alternative
maximal frame or of another realization of $`P`$.

## The hyperbolic geometry retained by this construction

For $`\deg P=n`$, the source has dimension $`n`$ and signature
$`(n-1,1)`$, while the completed space has dimension $`n+2`$ and
signature $`(n,2)`$. Its negative unit quadric is an Anti-de Sitter
space of dimension $`n+1`$, as in
[Bonsante--Seppi, Section 2.1](https://pagine.dm.unipi.it/~a019210/Suvery_AdS.pdf).
In this construction the negative vector $`h`$ is fixed. Thus
$`h/\sqrt{-\langle h,h\rangle}`$ is an AdS fixed point of
$`\widetilde C`$; the positive number $`\log\tau`$ is not a
positive global displacement on that quadric.

Instead, the invariant orthogonal complement $`h^\perp`$ has
signature $`(n,1)`$. The restriction
$`C_*:=\widetilde C|_{h^\perp}=C\oplus(-1)`$ preserves a
timelike-cone component and acts on ordinary real hyperbolic space
$`\mathbb H^n`$. With sectional curvature $`-1`$, its translation
length is exactly $`\log\tau`$: its Lorentz plane has eigenvalues
$`\tau,\tau^{-1}`$, hence boost parameter $`\log\tau`$, and the
orthogonal positive directions contribute only an orthogonal action.
The original source similarly acts on $`\mathbb H^{n-1}`$.

There is also an integral root-orbit realization in this complement.
Put

```math
r=(I-\widetilde C)e=(I-C)v+2u\in h^\perp.
```

Then $`\langle r,r\rangle=2`$, and the pairings in its orbit are

```math
\langle r,C_*^jr\rangle
=2g_j-g_{j-1}-g_{j+1}\in\mathbb Z.
```

Since $`P(1)\ne0`$, the vector $`(I-C)v`$ is cyclic for $`C`$.
The $`u`$ component is nonzero, and $`P`$ is coprime to $`z+1`$.
Consequently $`r`$ is cyclic in $`h^\perp`$, and

```math
L_r=\sum_{j\in\mathbb Z}\mathbb Z C_*^jr
```

is a full integral lattice there. Its first $`n+1`$ orbit vectors
form a basis: the monic unit polynomial $`P(z)(z+1)`$ expresses all
other iterates integrally in that basis. Each basis vector has squared
norm two, so $`L_r`$ is even. The integral isometry $`C_*`$ has
characteristic polynomial exactly $`P(z)(z+1)`$, retaining both
Mahler measure and spectral radius $`\tau`$.

The norm-two orbit vectors define integral reflections of $`L_r`$,
and $`C_*`$ conjugates each such reflection to the next. In fact, the
extra scaling $`v=m v_0`$ ensures that no nonzero power of $`C_*`$
belongs even to the norm-two Weyl group $`W_2(L_r)`$ generated by **all**
norm-two lattice roots.

To prove this, let $`x\in L_r`$ have squared norm two. Write
$`x=f(C_*)r`$ with $`f\in\mathbb Z[z]`$. Its $`u`$ component is
$`2f(-1)u`$, of squared norm $`2\delta f(-1)^2`$. If the mirror
$`x^\perp`$ met the boost axis in $`\mathbb H^n`$, the projection
of $`x`$ onto the Lorentz plane would be perpendicular to a timelike
vector, and would therefore have nonnegative squared norm. Every
other orthogonal component has nonnegative squared norm as well.
Their sum is two, so $`\delta\ge2`$ forces $`f(-1)=0`$.
But then

```math
x=m(I-C)f(C)v_0\in mL_0,
\qquad \langle x,x\rangle\in m^2\mathbb Z,
```

contradicting $`\langle x,x\rangle=2`$ and $`m\ge2`$.
Thus the axis avoids every root mirror. It lies in one chamber of
the locally finite root arrangement, and $`C_*`$ preserves that
chamber because it preserves the axis. This Weyl group acts simply
transitively on these chambers; see
[McMullen, Section 2, Chambers and the Weyl group](https://legacy-www.math.harvard.edu/~ctm/papers/home/text/papers/pos/pos.pdf).
Its only element preserving this chamber is the identity. Since
$`C_*`$ has infinite order, $`C_*^j\notin W_2(L_r)`$ for every
nonzero integer $`j`$.

[McMullen's Coxeter theorem, Theorem 1.1](https://abel.math.harvard.edu/~ctm/papers/home/text/papers/cox/cox.pdf)
requires an element of a Coxeter system acting in its geometric
representation. The required membership fails for this realization
and its full norm-two Weyl group, even after taking a power. This
rules out that transfer through $`W_2(L_r)`$; it does not exclude
reflection groups using other root norms or other lattices and
realizations. No uniform lower bound for all Salem numbers follows.

## Reflection descent without taking a power

There is a constructive normalization when the image of the isometry
in the full reflection-group quotient has finite order. The order need
not be bounded. Here the full group includes every positive-norm
integral reflection, not just the norm-two reflections above.

**Supporting proposition.** Let $`L`$ be an integral Lorentz lattice,
let $`C\in O^+(L)`$ preserve a timelike-cone component, and suppose
$`\tau=\rho(C)>1`$. Let $`W_{\rm full}(L)`$ be generated by all
reflections preserving $`L`$ in positive-norm vectors. If
$`C^q\in W_{\rm full}(L)`$ for some positive integer $`q`$, then a
finite sequence of integral reflections constructs a scalar unit-cusp
model with spectral radius $`\tau'`$ satisfying

```math
1\lt\tau'\le\tau.
```

The construction operates on $`C`$, not $`C^q`$. It can change the
Salem polynomial; the conclusion controls the final expanding root
rather than preserving the original polynomial. Consequently the
[existing scalar unit-cusp gap](unit-cusp-gap.md) applies to this class
without an exponent depending on $`q`$.

**The reflection arrangement.** For a primitive reflective vector
$`a\in L`$, put $`N=\langle a,a\rangle>0`$ and
$`d(a)=\gcd\{\langle a,x\rangle:x\in L\}`$. Integrality of

```math
s_a(x)=x-\frac{2\langle a,x\rangle}{N}a
```

implies $`N\mid2d(a)`$. The class of $`a/d(a)`$ in $`L^*/L`$
has order exactly $`d(a)`$, since $`a`$ is primitive. Therefore
$`d(a)\mid|\det L|`$ and $`N\le2|\det L|`$. This bound makes
the mirror arrangement locally finite: a mirror meeting a fixed
compact hyperbolic set has a normal of bounded Euclidean length,
so only finitely many primitive lattice normals occur.

The full reflection group is normal in $`O^+(L)`$ and acts simply
transitively on its chambers. These are the chamber facts in
[Vinberg's lemma, stated as Lemma 2.1 by Bogachev--Kolpakov](https://arxiv.org/pdf/2112.14642v4):
a discrete hyperbolic group is the semidirect product of its maximal
reflection subgroup and the stabilizer of a reflection chamber.

**One strictly decreasing step.** Suppose the mirror of $`a`$
crosses the boost axis of a hyperbolic isometry $`C_i`$ transversely.
Write
$`\tau_i=\rho(C_i)`$, $`\lambda_i=\tau_i+\tau_i^{-1}`$, and
$`T_i=C_i+C_i^{-1}`$. The projection $`a_B`$ onto the boost plane
has positive squared norm $`b`$. All other invariant subspaces are
positive definite. Thus the scalar resolvent has the form

```math
h_i(y):=\langle a,(yI-T_i)^{-1}a\rangle
=\frac{b}{y-\lambda_i}+\sum_t\frac{w_t}{y-t},
\qquad b\gt0,\quad w_t\ge0,\quad -2\le t\le2.
```

The matrix determinant lemma and $`C_i^*=C_i^{-1}`$ give the
rational identity

```math
\frac{\det(zI-s_aC_i)}{\det(zI-C_i)}
=\frac{z-z^{-1}}{N}\,h_i(z+z^{-1}).
```

Indeed the determinant ratio is
$`1+(2/N)\langle a,C_i(zI-C_i)^{-1}a\rangle`$; averaging its
quadratic expression with its adjoint gives the displayed form.
There are no zeros of $`h_i`$ above $`\lambda_i`$ or below $`-2`$.
On $`(2,\lambda_i)`$ it is strictly decreasing and tends to
$`-\infty`$ at the upper endpoint. The original expanding eigenvalue
is cancelled by its nonzero residue. Any new expanding trace is
therefore strictly between two and $`\lambda_i`$. Since $`s_aC_i`$
also preserves the time cone, any off-unit pair is positive real.
Consequently

```math
1\le\rho(s_aC_i)\lt\rho(C_i).
```

**Why the descent reaches radius one.** Every reflection step stays
in $`O^+(L)`$ and preserves the coset modulo $`W_{\rm full}(L)`$.
If a hyperbolic step had no mirror crossing its axis, every mirror
meeting that axis would contain it. Only finitely many mirrors can
contain a point of the axis. With no transverse crossing, the adjacent
chambers stay the same along the whole axis. The axis is therefore
incident to finitely many chambers, which the isometry permutes. Some positive
power preserves one such chamber. A further power belongs to
$`W_{\rm full}(L)`$ by the finite-order coset hypothesis, so simple
transitivity would make that power the identity. This contradicts
hyperbolicity. Thus every hyperbolic step has a crossing reflection.

The ranks of the integral characteristic polynomials stay fixed and
all root moduli remain at most $`\tau`$. Their integer coefficients
are bounded by the elementary-symmetric-function bounds, so only
finitely many such polynomials occur. Strict descent of the spectral
radius must terminate. Write $`C_*`$ for the last hyperbolic step and
$`s_aC_*`$ for the terminal step of radius one.

**The final step supplies a unit cusp.** In the final resolvent
$`h(y)`$, a nonzero projection of $`a`$ onto $`\ker(I-C_*)`$
would give a positive pole at two and hence a zero in
$`(2,\rho(C_*)+\rho(C_*)^{-1})`$. This would contradict the
terminal radius. That projection is therefore zero, $`h(2)`$ is
finite, and the same decreasing-resolvent argument gives
$`h(2)\le0`$.

On the rational cyclic subspace of $`a`$, define
$`v=(I-C_*)^{-1}a`$. It is well defined there, and

```math
\langle v,v\rangle
=\langle a,(2I-C_*-C_*^{-1})^{-1}a\rangle
=h(2)\le0.
```

The cyclic subspace is Lorentz and contains the expanding pair.
Rescale its form by $`2/N`$. The orbit of $`a`$ then has integral
pairings, because $`s_a\in O(L)`$ gives
$`2\langle a,C_*^ja\rangle/N\in\mathbb Z`$ for every $`j`$.
With this rescaled form, $`a^2=2`$ and
$`\langle v,(I-C_*)v\rangle=1`$.

Adjoin a fixed positive vector $`h_0`$ of squared norm $`-v^2`$
when $`v^2<0`$, and omit it when $`v^2=0`$. Then
$`e=v+h_0`$ is null and has orbit pairing $`g_1=-1`$. If
$`F_j=\langle v,C_*^jv\rangle`$, its other orbit pairings satisfy

```math
g_j=F_j-F_0,
\qquad 2g_j-g_{j-1}-g_{j+1}
=\langle a,C_*^ja\rangle\in\mathbb Z.
```

Starting with $`g_0=0,g_1=-1`$, this recurrence makes every $`g_j`$
integral. The vector $`v`$ is cyclic on the source subspace, whose
characteristic polynomial has no root one. Consequently $`e`$ spans
that source together with the fixed line when it is added. The cyclic
characteristic polynomial is a monic integral unit polynomial;
adjoining a fixed line adds only $`z-1`$. Hence
the orbit of $`e`$ generates an even integral Lorentz lattice,
stable in both directions. Its unit pairing makes $`e`$ primitive.
This is the required scalar unit-cusp model, of spectral radius
$`\tau'=\rho(C_*)`$.

This argument supplies an actual normalization for a finite-order
reflection quotient, rather than a claim about arbitrary Salem
realizations. The preceding construction proves infinite-order image
modulo its norm-two subgroup only; it does not decide the image in
the larger full reflection quotient. Whether every Salem input has
a realization meeting this proposition's hypothesis remains open.

A bounded primary-literature check on 2026-11-29 compared this argument
with [McMullen's Coxeter theorem](https://abel.math.harvard.edu/~ctm/papers/home/text/papers/cox/cox.pdf),
[McKee--Smyth interlacing](https://arxiv.org/abs/1008.0731), and the
[full reflection-group decomposition above](https://arxiv.org/pdf/2112.14642v4).
It found no matching torsion-coset normalization statement in those
sources. This records the limited overlap check, not a priority claim.

On 2026-11-29 the coordinating agent and two parallel agents independently
reviewed this saved reflection-descent proof and its README scope. Their
reviews checked the arbitrary root norms, primary chamber theorem,
strict spectral descent, termination, and final integral unit-cusp
construction. No new numerical tests or formal verification were used
for this symbolic addition.

## A zero-prefix reflection lowers the Lorentz rank

The preceding descent keeps the lattice rank fixed. The following
local move instead removes a positive invariant subspace, without
assuming finite order in a reflection-group quotient. It uses the
same positive-residue interlacing mechanism as
[McKee--Smyth, Section 2](https://arxiv.org/pdf/1008.0731v2)
and the usual norm-two reflection relation; the latter becomes the
finite $`A_2`$ relation when the integer $`k`$ below is one.
The argument is given explicitly as a supporting reduction, not as
a new general interlacing or Coxeter theorem.

**Rank-reducing lemma.** Let $`L`$ be an integral Lorentz lattice of
signature $`(N-1,1)`$, with one negative direction, and let
$`C\in O^+(L)`$ have spectral radius
$`\tau\gt1`$. Suppose $`a\in L`$ is cyclic, $`a^2=2`$, and has
the [compatible positive metric](normal-compatible-descent.md#a-compatible-positive-metric).
Write $`g_j=\langle a,C^ja\rangle`$. Suppose for some $`k\ge1`$ that

```math
g_1=\cdots=g_{k-1}=0,\qquad g_k=-1.
```

Set $`u=a+C^ka`$ and $`T=s_uC`$. Then $`u^2=2`$,
$`T\in O^+(L)`$, and

```math
1\le\rho(T)\lt\tau.
```

There is a positive definite invariant subspace
$`W=\mathop{\rm span}_{\mathbb Q}\{a,Ca,\ldots,C^{k-1}a\}`$
on which $`T`$ has characteristic polynomial $`z^k+1`$.
The lattice $`L'=L\cap W^\perp`$ is integral, Lorentz, and invariant
under $`T`$ and $`T^{-1}`$, with rank $`N-k`$. Its isometry has the
same spectral radius as $`T`$.

If this radius is greater than one, its noncyclotomic factor is a
Salem polynomial or a reciprocal quadratic, of even degree at most
$`2\lfloor(N-k)/2\rfloor`$. If the radius is one, the terminal
construction above gives a scalar unit-cusp model with expanding
root exactly $`\tau`$. Thus the move either removes $`k`$ positive
directions while strictly lowering the expanding root, or supplies
the terminal normalization.

**Crossing and the invariant subspace.** Compatibility makes the
boost projection $`a_{\rm boost}`$ have positive squared norm:
on that plane its form pairing with $`a`$ equals its positive-metric
pairing, and cyclicity makes the projection nonzero. On the boost
plane, $`C+C^{-1}`$ is the scalar $`\tau+\tau^{-1}`$. Hence

```math
\langle u_{\rm boost},u_{\rm boost}\rangle
 =(2+\tau^k+\tau^{-k})
   \langle a_{\rm boost},a_{\rm boost}\rangle\gt0.
```

The norm-two vector $`u`$ therefore has a mirror crossing the axis.
The strict inequality for $`\rho(T)`$ is precisely the
single-reflection argument above. In particular it concerns $`C`$,
not $`C^k`$.

The listed basis of $`W`$ has Gram matrix $`2I_k`$. For
$`0\le i\le k-2`$, both terms in
$`\langle u,C^{i+1}a\rangle=g_{i+1}+g_{k-i-1}`$ vanish, while
$`\langle u,C^ka\rangle=g_k+g_0=1`$. Thus

```math
T(C^ia)=C^{i+1}a\quad(0\le i\le k-2),
\qquad T(C^{k-1}a)=-a.
```

This proves the negative-cycle action on $`W`$. Since $`W`$ is
rational and positive definite, its orthogonal complement is rational
Lorentz of dimension $`N-k`$. Intersecting it with $`L`$ gives a
full lattice in that complement, preserved in both directions.
An integral orthogonal direct-sum splitting of $`L`$ is unnecessary:
the determinant of the displayed Gram matrix is $`2^k`$.
The positive block contributes only roots of unity, so the unique
expanding pair, if present, lies in $`L'`$.

**Exact polynomial.** Put $`Q=\chi_C`$ and
$`h(z)=\langle a,(zI-C)^{-1}a\rangle`$. The moment assumptions give

```math
\begin{aligned}
h_u(z)&:=\langle u,(zI-C)^{-1}u\rangle
 =(2+z^k+z^{-k})h(z)-2z^{k-1}-z^{-1},
\\ \chi_T(z)&=Q(z)\bigl(zh_u(z)-1\bigr)=(z^k+1)E(z),
\\ E(z)&=Q(z)\bigl[z^{1-k}(z^k+1)h(z)-2\bigr].
\end{aligned}
```

For the first identity, expand the two cross terms using
$`C^k(zI-C)^{-1}`$ and $`C^{-k}(zI-C)^{-1}`$; their polynomial
parts are $`-2z^{k-1}`$ and $`-z^{-1}`$ because the intermediate
moments vanish. The determinant lemma gives the second identity.
The polynomial $`E=\chi_{T|W^\perp}`$ is monic integral of degree
$`N-k`$, by the invariant lattice $`L'`$. Its leading term also
follows from $`h(z)=2z^{-1}-z^{-k-1}+O(z^{-k-2})`$.

For $`k=1`$, the integral roots $`a,b=Ca`$ have Gram matrix
$`\left(\begin{smallmatrix}2&-1\\-1&2\end{smallmatrix}\right)`$.
The equivalent double reflection $`D=s_b s_a C`$ fixes $`a`$;
$`T=s_{a+b}C`$ sends it to $`-a`$. On $`a^\perp`$ the two
operators agree, since $`T-D=-a\langle a,\cdot\rangle`$.
Consequently $`\chi_D=(z-1)E`$ and $`\chi_T=(z+1)E`$.
The single-reflection proof avoids needing a second compatible
metric on $`s_aC`$.

**Terminal scope.** If $`\rho(T)=1`$, apply the previous causal-root
construction to $`u`$ on its $`C`$-cyclic span. Multiplication by
$`I+C^k`$ removes only eigenvalues with $`\lambda^k=-1`$.
They are positive definite unit eigenspaces; the boost pair remains.
This cyclic span is therefore nondegenerate Lorentz, and the
terminal argument forces its fixed-space projection to vanish before inverting
$`I-C`$. It constructs the integral null orbit with the same
expanding eigenvalue $`\tau`$. Neither $`T`$ on the whole lattice
nor its restriction to $`L'`$ is claimed to remain cyclic on the
original mark.

The hypothesis has not been forced for an arbitrary input. In the
small-house range $`\tau\lt\vartheta`$, the first moment can be
narrowed to $`g_1\in\{-1,0,1\}`$, but this does not force the
required negative moment. Indeed positive boost and compact weights
give $`g_j\gt-2`$ and $`|g_j|\le2\cosh(j\log\tau)`$.
Their real trace distribution also gives the strict variance
inequality $`g_2\gt g_1^2-2`$ unless there is just one trace value.
That exceptional case cannot have $`g_1=2`$ and a nonzero boost
component. Thus $`g_1=2`$ would force the integer $`g_2\ge3`$,
contrary to $`2\cosh(2\log\tau)\lt3`$ for
$`\tau\lt\vartheta\lt(1+\sqrt5)/2`$.

If the current lattice came from padding an original degree-$`n`$
input, its rank is $`N=n+\deg A`$. Removing $`k`$ directions need
not lower the original degree $`n`$. This is a Lorentz rank-reducing
move under an explicit moment hypothesis; no corresponding
arbitrary-signature Mahler inequality or universal termination is
asserted.

On 2026-11-29 the coordinating agent and the independent five-flow
agent reviewed this saved zero-prefix reduction and its README scope.
Both mathematical reviews passed, including the integral complement,
polynomial identities, terminal cyclic restriction, and first-moment
bound. This was a symbolic proof review; no new numerical tests or
formal verification were used. The source comparison concerns the
standard reflection and interlacing mechanisms cited above, without
a priority claim for the supporting reduction.

## A finite-order reflection class after E8 stabilization

The isometry's image in the reflection quotient can be made finite-order
while retaining negative index two. Let $`P`$ be an irreducible Salem
polynomial of degree $`n`$, and take the even lattice $`\widetilde L`$ and isometry
$`\widetilde C`$ from the single-channel construction above. Set

```math
\widehat L=\widetilde L\mathbin{\perp}E_8,
\qquad \widehat C=\widetilde C\oplus I_{E_8},
```

where $`E_8`$ is the positive definite even unimodular root lattice.
Then $`\widehat L`$ has dimension $`n+10`$ and signature
$`(n+8,2)`$, and

```math
\chi_{\widehat C}(z)=P(z)(z+1)(z-1)^9,
\qquad \rho(\widehat C)=\tau.
```

Let $`e_D`$ be the order of the induced action of $`\widehat C`$
on the finite discriminant group
$`D(\widehat L)=\widehat L^*/\widehat L`$. Then

```math
\widehat C^{\,2e_D}\in W_2(\widehat L),
```

where $`W_2`$ is generated by reflections in all vectors of squared
norm two. This is an application of
[Kneser's original Satz 4, page 457](https://doi.org/10.1007/BF01451927)
([original scan](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0255/LOG_0069.pdf)).
In its convention $`q(x)=\langle x,x\rangle/2`$, the group
$`R'(L)`$ generated by pairs of $`q=1`$ reflections consists of the
determinant-one, rational-spinor-norm-one isometries that act trivially
on $`L^*/L`$, provided the real Witt index is at least two and the
lattice has sublattices of rank at least five with determinant prime
to three and rank at least six with odd determinant. Its standing
assumption that $`q`$ represents one also applies here.

All these hypotheses hold for $`\widehat L`$: the real Witt index
is two, and its $`E_8`$ summand supplies norm-two roots and a
rank-eight sublattice of determinant one. The power
$`\widehat C^{2e_D}`$ acts trivially on the discriminant group and
has determinant one. Its rational spinor norm is also one, since the
spinor norm takes values in
$`\mathbb Q^\times/(\mathbb Q^\times)^2`$. Kneser's theorem therefore
places it in $`R'(\widehat L)\subseteq W_2(\widehat L)`$.
The discriminant condition is essential; this argument does not
replace $`2e_D`$ by a universal exponent two.

Thus every Salem input has a realization of the same spectral radius
whose image in the norm-two reflection quotient has finite order.
The realization still has negative index two. The preceding descent
proposition applies to Lorentz signature, where its positive scalar
resolvent and chamber argument are available. An index-two descent or
construction of a maximal unit-paired frame is still required here;
reflection-group membership alone supplies no Salem gap.

On 2026-11-29 two parallel agents independently reviewed this saved
application and its README scope against Kneser's original pages 454
and 457. They checked the discriminant-kernel condition, root and
spinor-norm conventions, stabilization hypotheses, exponent and exact
spectrum. No numerical tests were needed for this symbolic application.

## Two reflections across a fixed negative direction

There is a conditional two-reflection move in negative index two that
controls the total Mahler measure. Its hypothesis restores a causal
fixed vector, and an exact scalar quotient supplies positive residues.
This is distinct from applying the preceding Lorentz reflection lemma
to one of the two roots: neither individual reflection is required to
preserve a negative fixed direction. The interlacing argument below is
the elementary positive-residue mechanism used in
[McKee--Smyth, Section 2.5](https://arxiv.org/pdf/1008.0731v2).
No existence of qualifying integral roots is asserted.

Let $`L`$ be an integral lattice of signature $`(2d,2)`$, and let
$`C\in O(L)`$ have characteristic polynomial
$`P(z)(z^2-1)`$, where
$`P(z)=z^dp(z+z^{-1})`$ is an irreducible Salem polynomial.
Assume the fixed line of $`C`$ is negative. Write
$`\tau>1`$ for the Salem number and $`\lambda=\tau+\tau^{-1}`$.
Suppose $`a,b\in L`$ have squared norm two and
$`d_0=b-a`$ is a nonzero fixed vector. Set

```math
x=\frac{a+b}{2},\qquad A=x^2,\qquad k=A-2.
```

Then $`x\perp d_0`$, $`d_0^2=8-4A=-4k<0`$, and $`k>0`$.
Let $`C_0=C|_{d_0^\perp}`$. This is a Lorentz isometry with
characteristic polynomial $`P(z)(z+1)`$ and no eigenvalue one.
Require that the projection of $`x`$ to its real boost plane have
**negative** squared norm. Define

```math
y=(I-C_0)^{-1}x,\qquad Q=4y^2-A,\qquad \eta=1-kQ.
```

The number $`Q`$ is strictly positive. If $`\eta\ge0`$, then
$`B=s_b s_a C`$ satisfies

```math
1\le M(\chi_B)\lt M(\chi_C)=\tau.
```

It has at most one expanding pair, and that pair is positive real.
If $`\eta>0`$, it has exactly one, and it fixes a negative vector.
The move takes no power and does not increase the lattice rank.

**The rank-two determinant and fixed vector.** For arbitrary norm-two
$`a_1=a,a_2=b`$, put
$`g=\langle a,b\rangle`$ and
$`H_{ij}(z)=\langle a_i,(zI-C)^{-1}a_j\rangle`$.
The order $`s_b s_a C`$ gives

```math
\begin{aligned}
\frac{\chi_{s_b s_a C}(z)}{\chi_C(z)}
&=\det\left(zH(z)-
\begin{pmatrix}1&g\\0&1\end{pmatrix}\right)
\\ &=(zH_{11}-1)(zH_{22}-1)
       -(zH_{12}-g)zH_{21}.
\end{aligned}
```

Indeed, writing $`U=[a\ b]`$, the product of reflections is
$`I-U\left(\begin{smallmatrix}1&0\\-g&1\end{smallmatrix}\right)U^*`$.
The matrix determinant lemma and
$`U^*C(zI-C)^{-1}U=zH-U^*U`$ give the formula.
For the present pair, $`g=2A-2`$ and

```math
h_0=y-\frac{A-1}{d_0^2}d_0,\qquad
Bh_0=h_0,\qquad
h_0^2=y^2-\frac{(A-1)^2}{4(A-2)}
       =-\frac{\eta}{4k}.
```

For example, the fixed-vector calculation uses
$`\langle x,y\rangle=A/2`$ and
$`\langle x,C_0y\rangle=-A/2`$, which follow from
$`x=(I-C_0)y`$. Thus the inequality in the proposition is exactly
the causal condition on this explicit fixed vector. For strict
inequality its rational orthogonal complement meets $`L`$ in a full
invariant Lorentz lattice. No integral direct-sum decomposition is
needed.

**A positive quotient controls every root.** Let $`t_j`$ run through
the roots of $`p`$ and, if it occurs in $`x`$, the trace value
$`-2`$ of the extra negative-one eigenspace. Decompose

```math
\left\langle x,
  (tI-C_0-C_0^{-1})^{-1}x\right\rangle
  =\sum_j\frac{w_j}{t-t_j},\qquad \sum_jw_j=A.
```

The residue at $`t_j=\lambda`$ is negative by hypothesis; all
compact residues are positive when active. The rational Salem
projection of $`x`$ is nonzero and cyclic, so every root of $`p`$
has a nonzero residue. In particular

```math
Q=\sum_j\frac{w_j(t_j+2)}{2-t_j}>0.
```

The negative-one component contributes zero to this expression.
Substitution in the determinant formula gives a rational function of
$`t=z+z^{-1}`$:

```math
\frac{\chi_B(z)}{\chi_C(z)}
=f(t),\qquad
f(t)=1-k\sum_j\frac{w_j(t_j+2)}{t-t_j},\qquad f(2)=\eta.
```

Equivalently,

```math
\frac{f(t)}{t-2}
=\frac{\eta}{t-2}
 +k\sum_j
  \frac{w_j(t_j+2)}{(2-t_j)(t-t_j)}.
```

Every residue at a root of $`p`$ is strictly positive, and the
residue at two is nonnegative. The negative boost residue and the
negative denominator $`2-\lambda`$ cancel signs. The residues sum
to one, by the expansion at infinity. A sum of positive simple
fractions decreases strictly between consecutive poles, with exactly
one zero in each gap and no other zeros.

For $`\eta>0`$, the poles are the compact trace roots, then two,
then $`\lambda`$. Hence the largest zero lies in
$`(2,\lambda)`$ and all others in $`(-2,2)`$. If $`\eta=0`$,
the pole at two disappears: $`f`$ has a factor $`t-2`$, and
the remaining zeros interlace the roots of $`p`$. They lie above
$`-2`$ and below $`\lambda`$, with at most one above two.
This proves the asserted bound for the total Mahler measure, including
the null boundary. A cyclotomic characteristic polynomial at that
boundary is not asserted to imply finite order.

**Integral endpoint descent and arithmetic scope.** Since the
$`t_j=-2`$ term vanishes, put $`E(t)=p(t)f(t)`$.
Then

```math
\chi_B(z)=(z^2-1)z^dE(z+z^{-1}),\qquad E\in\mathbb Z[t]
```

is monic of degree $`d`$. Integrality follows by dividing the
integral characteristic polynomial by $`z^2-1`$ and writing its
reciprocal quotient in the integral basis
$`z^d,z^d(z+z^{-1}),\ldots,z^d(z+z^{-1})^d`$.
In the strict case,

```math
0<\frac{E(2)}{p(2)}=\eta<1,\qquad
0<|E(2)|<|p(2)|=|P(1)|.
```

Thus the endpoint integer decreases as well as the Mahler measure.
In particular $`P(1)=-1`$ rules out this strict branch. At the
boundary $`E(2)=0`$, the endpoint factor instead cancels. The same
positive quotient exhibits $`E`$ as a monic integral interlacer of
$`(t-2)p(t)`$, with that cancellation in the boundary case.

The midpoint $`x`$ need only be half-integral. If
$`L_0=L\cap d_0^\perp`$ and
$`m=|\det(I-C_0)|=2|P(1)|`$, then $`2my,2x\in L_0`$.
Since $`m`$ is even, the identity
$`m^2Q=(2my)^2-m^2A`$ gives $`m^2Q\in\mathbb Z`$, hence
$`Q\ge1/m^2`$. The number $`Q`$ itself need not be an integer;
integrality of the midpoint or its inverse image was not assumed.
These are necessary arithmetic restrictions,
not a proof that a passing pair can be chosen. Positive stabilization
or membership in a reflection group does not supply the required
negative boost projection and the inequality $`kQ\le1`$.

On 2026-11-29 the coordinating agent and the independent five-flow
reviewer checked this saved two-reflection argument. Both reviews
passed the ordered determinant, fixed-vector calculation, strict and
null interlacing cases, total Mahler bound, endpoint integer, and
half-integral denominator calculation. The latter reviewer also
checked the cited positive-residue statement in McKee--Smyth,
Section 2.5. This was a symbolic proof review, without new numerical
tests or formal verification; it does not certify existence of the
required root pair.

### An inverse construction across integral forms

The preceding pair can also be constructed from its trace quotient.
This changes the invariant form and the integral lattice, rather than
searching only the universal single-channel lattice. It does not
require or assert a unit-paired null vector in the new lattice.

Fix $`P=z^dp(z+z^{-1})`$ as above. There is a qualifying pair for
some integral lattice and isometry with characteristic polynomial
$`P(z)(z^2-1)`$ if and only if the following data exist:

1. A monic $`E\in\mathbb Z[t]`$ of degree $`d`$ such that
   $`E(t)/[(t-2)p(t)]`$ has strictly positive residues at every
   root of $`p`$ and a nonnegative residue at two.
2. A positive integer $`m`$ dividing every coefficient of
   $`E-p`$, for which

```math
\frac{E(-2)}{p(-2)}\le\left(1+\frac m2\right)^2.
```

Here “qualifying” means precisely the negative boost projection and
causal fixed-vector condition of the preceding two-reflection
criterion. This is not an equivalence for arbitrary pairs of
reflections. Put $`k=m/2`$, $`r=E(-2)/p(-2)`$, and let
$`t_i`$ run through the roots of $`p`$. Define

```math
w_i=-\frac{E(t_i)}{k(t_i+2)p'(t_i)},\qquad
q_-=\frac{(k+1)^2-r}{k}\ge0.
```

The $`w_i`$ are negative on the boost trace and positive on every
compact trace. Partial fractions of $`E/p`$, evaluated at $`-2`$,
give $`\sum_iw_i=(r-1)/k`$.

**Construction and integrality.** In
$`K=\mathbb Q(\alpha)`$, with $`\alpha`$ a root of $`P`$,
write $`t=\alpha+\alpha^{-1}`$ and
$`\bar\alpha=\alpha^{-1}`$. Let multiplication by $`\alpha`$
act on the rational form

```math
J_{\rm s}(\xi,\zeta)
=\mathop{\rm Tr}_{K/\mathbb Q}(\gamma\xi\bar\zeta),
\qquad
\gamma=-\frac{E(t)}{2k(t+2)p'(t)}.
```

Its signature is $`(2d-1,1)`$, and the vector one has aggregate
trace weights $`w_i`$. Adjoin orthogonal vectors $`u,h`$ with
$`u^2=q_-`$, $`Cu=-u`$, $`h^2=-k`$, and $`Ch=h`$,
and put

```math
x=1+u,\qquad a=x-h,\qquad b=x+h.
```

When $`q_-=0`$, set $`u=0`$ and later add an unmarked positive
negative-one eigenvector of squared norm two. In either case
$`x^2=k+2`$, $`a^2=b^2=2`$, and
$`\langle a,b\rangle=m+2`$.

Let $`L_j(t)=\alpha^j+\alpha^{-j}`$, so
$`L_0=2`$, $`L_1=t`$, and
$`L_{j+1}=tL_j-L_{j-1}`$. The polynomials

```math
D_j(t)=\frac{L_j(t)-2(-1)^j}{t+2}\in\mathbb Z[t],
\qquad R(t)=\frac{E(t)-p(t)}m\in\mathbb Z[t]
```

give the exact orbit moments

```math
g_j:=\langle a,C^ja\rangle
=(k+2)(-1)^j-k
 -\mathop{\rm Tr}_{\mathbb Q(t)/\mathbb Q}
     \left(\frac{R(t)D_j(t)}{p'(t)}\right)\in\mathbb Z.
```

The first two terms equal two for even $`j`$ and $`-m-2`$
for odd $`j`$. The trace is integral by the monogenic
codifferent formula. Also
$`\langle b,C^jb\rangle=g_j`$ and
$`\langle a,C^jb\rangle=g_j+m`$.
Thus the joint orbit span of $`a,b`$ is even integral. The monic
unit recurrence makes it finitely generated and invariant in both
directions; its rational coordinates make it discrete. For
$`q_->0`$, the vector $`a`$ has nonzero projection to every
eigenspace and is cyclic of dimension $`2d+2`$. For $`q_-=0`$,
the orbit span has dimension $`2d+1`$, and the unmarked norm-two
line restores the full dimension. The resulting lattice therefore
has signature $`(2d,2)`$ and the exact required characteristic
polynomial. The previous determinant calculation gives the chosen
quotient $`E/p`$ and its strict or null descent.

**Converse and finite decision.** For any pair in the preceding
criterion, $`m=\langle a,b\rangle-2=2k`$ is a positive integer.
Its negative-one projection has squared norm
$`[(k+1)^2-E(-2)/p(-2)]/k`$, proving the inequality. The same
moment formula holds with $`R=(E-p)/m`$ initially rational.
The polynomials $`D_1,\ldots,D_d`$ have respective degrees
$`0,\ldots,d-1`$ and leading coefficient one, so they are an
integral basis of that polynomial module. Integral orbit moments
therefore put $`R(t)/p'(t)`$ in the dual of
$`\mathbb Z[t]/(p)`$. Its exact codifferent is
$`p'(t)^{-1}\mathbb Z[t]/(p)`$, forcing $`R\in\mathbb Z[t]`$
in degree less than $`d`$. This proves the coefficient divisibility.

All roots of $`E`$ lie in $`(-2,\lambda)`$, allowing the
endpoint root two, so its integer coefficients range over a finite
explicitly bounded set. Moreover $`E\ne p`$, because the residues
at the roots of $`p`$ are nonzero. The possible $`m`$ are
divisors of the nonzero coefficient gcd of $`E-p`$.
Exact real-root isolation and these finite divisor tests consequently
decide existence across all the integral forms and lattices in this
particular construction.

For example, take $`p(t)=t^2-t-3`$ and
$`E(t)=(t-2)(t+1)=p(t)+1`$. Their trace roots interlace as
required, $`P(1)=-1`$, and $`m=1`$ gives
$`r=4/3`$ and $`q_-=11/6`$. This constructs the null branch on
an even integral lattice, with

```math
\chi_B(z)=(z^2-1)(z-1)^2(z^2+z+1).
```

The example demonstrates existence in a different integral form,
including the unit-endpoint case. Its cyclotomic output does not by
itself give finite order or a unit cusp.

**Bounded certificates and the remaining existence step.** Every
qualifying pair already supplies the nonzero integer numerator
$`R_0=E-p`$ of degree less than $`d`$. Its residues
$`r_i=R_0(t_i)/p'(t_i)`$ have the signs of $`t_i-2`$, and
the positive quotient above gives

```math
\sum_i\frac{|r_i|}{|t_i-2|}=1-\eta\le1.
```

If $`\lambda\le6`$, their total variation is at most four.
The
[relative-trace lift](bounded-compatible-mark-gap.md#relative-trace-retains-all-reciprocal-certificates)
therefore gives a nonzero integer numerator for $`P`$ with total
variation at most eight. Salem powers have distinct conjugates, so
the collision-free estimate, also valid for a zero leading moment,
with prime forty-three gives
$`\tau>(43/16)^{1/88}`$. For $`\lambda>6`$ this lower bound
holds trivially. It therefore applies to every qualifying pair,
without assuming that a subsequent pair can be found.

For a qualifying null pair, write $`E(t)=(t-2)R(t)`$. The quotient
$`R/p`$ has positive residues summing to one, and $`R`$ is monic
integral of degree $`d-1`$. The
same lift is the integer polynomial

```math
h(z)=z^{d-1}(z-z^{-1})R(z+z^{-1})+\frac{P(z)}z,
```

of degree $`2d-1`$. Its negative-power terms cancel, and its
residues at the roots of $`P`$ are the two copies of
$`R(t_i)/p'(t_i)`$, with total variation two. Salem powers have
distinct conjugates, so the
[collision-free determinant bound](bounded-compatible-mark-gap.md#the-determinant-estimate-when-powers-do-not-collide)
with prime eleven gives

```math
\tau>\delta_0:=\left(\frac{11}{4}\right)^{1/24}>1.
```

Thus the null case does give a gap through this bounded certificate,
independently of whether its reflected polynomial is cyclotomic.

Consequently, if every Salem number $`1<\tau<\delta_0`$ admitted
the inverse data above, there could be no Salem number in that
interval. Otherwise choose one minimizing the positive integer
$`|P(1)|`$. The null case contradicts its gap. In the strict case
the unique expanding irreducible factor $`P_\beta`$ of
$`z^dE(z+z^{-1})`$ has $`1<\beta<\tau`$. It is a Salem
polynomial: the reciprocal-quadratic alternative has expanding root
at least $`(3+\sqrt5)/2>2>\delta_0`$. The other factors are
cyclotomic and nonzero at one, whence

```math
|P_\beta(1)|\le|E(2)|<|P(1)|,
```

a contradiction. Availability of a passing interlacer in this
small-Salem range remains unproved. The inverse construction and
finite test do not assert it, and this conditional conclusion
concerns Salem numbers rather than the full Lehmer conjecture.

On 2026-11-29 the coordinating agent and the independent five-flow
reviewer also checked the saved inverse construction and its converse,
including the zero auxiliary component, full-rank even lattice,
finite interlacer test, null example, and both residue-certificate
arguments. Both actual-file reviews passed. No numerical test,
formal verification, or universal interlacer-existence result is
claimed by this supporting construction.

## A holomorphic Borcherds product on the Salem geodesic

Borcherds' construction does apply to every Salem input here, without
an embedding into a fixed-dimensional unimodular lattice. The following
application constructs a holomorphic product and a nonzero restriction
to the relevant complex geodesic. It does not yet bound that geodesic's
translation length.

First remove the positive auxiliary directions from the single-channel
model. Its rational source space is $`V`$, with irreducible characteristic
polynomial $`P`$ of degree $`n\ge4`$, and $`h`$ is its fixed negative
auxiliary vector. Put

```math
L^{\circ}=\widetilde L\cap(V\oplus\mathbb Qh),
\qquad M=L^{\circ}(-1),
\qquad N=n-1.
```

Here $`(-1)`$ reverses the bilinear form. The intersection is a full
even lattice in this rational subspace, stable under the restricted
isometry $`C^{\circ}`$ and its inverse. Thus $`M`$ has signature
$`(2,N)`$, and

```math
\chi_{C^{\circ}}(z)=P(z)(z-1),
\qquad \rho(C^{\circ})=\tau.
```

**An explicit modular input.**
[Raum's Theorem 1.2 and Algorithm 2.3](https://arxiv.org/pdf/1212.1834v2)
construct a positive definite even lattice with the same discriminant
form as $`M`$. Each step adds $`E_8`$ and splits off a unimodular
hyperbolic plane, changing signature $`(p,q)`$ to $`(p+7,q-1)`$.
The hyperbolic plane is spanned by two null vectors with pairing
$`-1`$; this follows directly from the algorithm's specified norms
and pairings. After $`N`$ steps the positive lattice $`A_0`$ has
rank $`2+7N`$. Choose $`t\in\{0,1,2\}`$ so that $`N+t`$ is
divisible by three, and set

```math
A=A_0\mathbin{\perp}E_8^{\,t},
\qquad s=\frac{N+t}{3}=\left\lceil\frac N3\right\rceil,
\qquad r=\mathop{\rm rank}A=24s+2-N.
```

Fix the resulting identification of discriminant forms
$`A^*/A\cong M^*/M`$. In the Weil-representation convention of
[Borcherds' Theorem 13.3](https://arxiv.org/html/alg-geom/9609022), the
vector-valued theta series

```math
\Theta_A(\omega)
=\sum_{\gamma\in A^*/A}\sum_{a\in A+\gamma}
q^{a^2/2}\,\mathbf e_\gamma,
\qquad q=e^{2\pi i\omega},
```

has type $`\rho_M`$ and weight $`r/2`$. Let $`\overline C`$
be the finite discriminant action of $`C^{\circ}`$, of order $`e`$,
and define

```math
f(\omega)
=2\sum_{j=0}^{e-1}\overline C^{\,j}
\left(\frac{\Theta_A(\omega)}{\Delta(\omega)^s}\right).
```

The discriminant action permutes the components and commutes with
the Weil representation. Consequently $`f`$ is invariant under
$`\overline C`$ and has the required weight

```math
\frac r2-12s=1-\frac N2.
```

Every Fourier coefficient of $`f`$ is a nonnegative even integer:
the theta coefficients count vectors, while

```math
\Delta^{-s}=q^{-s}\prod_{a=1}^{\infty}(1-q^a)^{-24s}
```

has nonnegative integral coefficients. There are no exponents below
$`-s`$, and the coefficient of $`q^{-s}\mathbf e_0`$ is $`2e`$.
The constant coefficient $`c_0(0)`$ is strictly positive and even.
This explicitly constructs an admissible principal part, rather than
assuming that a prescribed root-only principal part has no modular
obstruction.

Borcherds' theorem therefore gives a nonzero holomorphic automorphic
product $`\Psi=\Psi_M(f)`$ of positive integral weight
$`k=c_0(0)/2`$, with a unitary character on
$`\mathop{\rm Aut}(M,f)^+`$. The dimension $`N+2\ge5`$ also
supplies the theorem's holomorphy condition at the boundary. Its
divisor is effective and supported on Heegner hyperplanes represented
by vectors $`a\in M^*`$ satisfying

```math
-2s\le a^2\lt0.
```

These divisors are locally finite. In general they include vectors
whose reflections do not preserve $`M`$. This application uses the
full Borcherds divisor theorem, without asserting reflectivity.

**Restriction to the axis.** Let $`B`$ be the real expanding and
contracting plane of $`C^{\circ}`$, and put
$`W=B\oplus\mathbb Rh`$. With the reversed form, $`W`$ has
signature $`(2,1)`$, so its oriented positive two-planes form a
complex disc inside the Type-IV domain of $`M`$.

No nonzero rational vector is orthogonal to $`W`$. Indeed, write such
a vector as $`a=a_V+c h`$. Orthogonality to $`h`$ gives $`c=0`$.
If $`a_V`$ is orthogonal to an expanding eigenvector, so is every
$`(C^{\circ})^j a_V`$. Irreducibility of $`P`$ makes the rational
span of that orbit equal to $`V`$ whenever $`a_V\ne0`$, a
contradiction to nondegeneracy. Hence no Heegner hyperplane contains
this complex disc. Local finiteness of the divisor shows that the
restriction of $`\Psi`$ is not identically zero and has discrete zeros.
Removing the positive auxiliary directions above is useful here:
divisors from fixed positive summands could otherwise contain the disc.

Normalize $`h_0^2=1`$ in $`\mathbb Rh`$, and let $`x(t)`$ be the
unit positive vector on the boost axis, parametrized so that

```math
x(t)^2=1,
\qquad C^{\circ}x(t)=x(t+\ell),
\qquad \ell=\log\tau.
```

The homogeneous lift $`Z(t)=h_0+i x(t)`$ satisfies
$`Z(t)^2=0`$ and $`(Z(t),\overline{Z(t)})=2`$. Since
$`C^{\circ}`$ preserves the chosen domain component and fixes $`f`$,
automorphy gives exactly

```math
\Psi(Z(t+\ell))=\chi(C^{\circ})\Psi(Z(t)),
\qquad |\Psi(Z(t+\ell))|=|\Psi(Z(t))|.
```

No power of $`C^{\circ}`$ was taken. Its fixed normalization on the
cone introduces no additional factor $`\tau^k`$.

More explicitly, choose orthogonal $`p,q\in B`$ with
$`p^2=1,q^2=-1`$ and $`x(t)=\cosh(t)p+\sinh(t)q`$. The
holomorphic lift

```math
Z(w)=h_0+i\bigl(\cosh(w)p+\sinh(w)q\bigr),
\qquad |\mathop{\rm Im}w|\lt\frac\pi2,
```

parametrizes the complex disc, since
$`(Z(w),\overline{Z(w)})=2\cos^2(\mathop{\rm Im}w)`$.
Writing $`\chi(C^{\circ})=e^{i\theta}`$, the nonzero holomorphic
function $`e^{-i\theta w/\ell}\Psi(Z(w))`$ is $`\ell`$-periodic.
It therefore descends under $`\zeta=e^{2\pi i w/\ell}`$ to the annulus

```math
e^{-\pi^2/\ell}\lt|\zeta|\lt e^{\pi^2/\ell},
\qquad \mathop{\rm modulus}=\frac\pi\ell,
```

where annular modulus means $`(2\pi)^{-1}\log(R/r)`$.
Thus the proposed modular construction is available at arbitrary degree, with principal
depth at most $`\lceil(n-1)/3\rceil`$, and it retains the original
translation length. A quantitative inequality controlling this period,
or equivalently this annular modulus, uniformly in the degree and
discriminant is still needed for a Salem gap. Automorphy and the
nonzero restriction alone provide no such
inequality. The construction is an application of the cited theta
and Borcherds theorems, not a new standalone modular-form theorem or
a resolution of Lehmer's conjecture.

On 2026-11-29 the coordinating agent and two parallel agents independently
reviewed this saved construction against Raum's Algorithm 2.3 and
Borcherds' Theorem 13.3. The reviews checked the discriminant convention,
rank and pole-depth count, coefficient positivity, character and boundary
conditions, nonzero geodesic restriction, and annular modulus. No
numerical test or Lean verification is claimed for this symbolic addition.

### A compact Shimura curve retaining the Salem length

A classical restriction-of-scalars realization places the same Salem
geodesic on a compact arithmetic curve. This uses a new lattice; it does
not assert that the earlier one-unit cusp pairing is preserved. Write
$`\deg P=2d\ge4`$, choose $`\alpha=\tau`$, and put

```math
E=\mathbb Q(\alpha),\qquad
F=\mathbb Q(s),\qquad s=\alpha+\alpha^{-1},\qquad
\iota(\alpha)=\alpha^{-1}.
```

The field $`F`$ is totally real of degree $`d`$, and $`E/F`$ is
quadratic. On the ternary $`F`$-space $`E\oplus F`$ take

```math
q(x,u)=N_{E/F}(x)+(2-s)u^2.
```

At the embedding $`s=\tau+\tau^{-1}`$, the norm form is split and
$`2-s\lt0`$, so $`q`$ has signature $`(1,2)`$. At each other
embedding it is positive definite: the norm is a complex absolute
square and $`-2\lt s\lt2`$. Consequently

```math
L=\mathcal O_E\oplus\mathcal O_F,
\qquad
B((x,u),(y,v))
=\mathop{\rm Tr}_{E/\mathbb Q}(x\iota(y))
 +2\mathop{\rm Tr}_{F/\mathbb Q}((2-s)uv)
```

is an even integral lattice of rank $`3d`$ and signature
$`(3d-2,2)`$: its diagonal is $`2\mathop{\rm Tr}_{F/\mathbb Q}q`$.
The isometry $`C(x,u)=(\alpha x,u)`$ preserves this lattice in both
directions and has

```math
\chi_C(z)=P(z)(z-1)^d.
```

Let $`W`$ be the primary real three-dimensional summand, and let
$`\mathcal D_W`$ be one component of its oriented negative
two-plane domain. The inclusion
$`H=\mathop{\rm Res}_{F/\mathbb Q}SO(q)\subset SO(B)`$
gives a special subvariety **of orthogonal type**, in the terminology of
[Zuffetti, Remark 2.4](https://doi.org/10.1007/s00229-024-01586-8),
which records Fiori's restriction-of-scalars construction. It need not
be an orthogonal Shimura subvariety arising from a rational quadratic
subspace as in that paper's Definition 2.3. Set
$`\Gamma_H=H(\mathbb Q)\cap SO^+(L)`$, where the plus sign selects
the domain component containing $`\mathcal D_W`$.

The form $`q`$ is anisotropic over $`F`$, since a nonzero isotropic
$`F`$-vector cannot have zero norm at a positive definite embedding.
Equivalently here, $`H(\mathbb Q)`$ has no nonidentity unipotent:
its image at a definite embedding is a unipotent orthogonal matrix,
hence the identity, and that field embedding is injective.
Since $`H`$ is semisimple, it also has no nontrivial rational character.
[Borel--Harish-Chandra, Theorem 3](https://www.mathi.uni-heidelberg.de/~wienhard/retreat10/references/borel_harishchandra1.pdf)
therefore makes $`Y=\Gamma_H\backslash\mathcal D_W`$ a compact
arithmetic orbifold curve. Since $`C\in\Gamma_H`$, its axis projects
to a closed geodesic of length $`\ell=\log\tau`$ for the
curvature-minus-one metric. This may traverse a primitive geodesic
more than once, but no power of $`C`$ is taken.

The preceding modular construction applies to $`M=L(-1)`$, now with
$`N=3d-2`$. To retain the full arithmetic group, choose the positive
definite discriminant representative $`A`$ as above, put
$`b=\lceil N/3\rceil`$, and use the finite sum

```math
f=2\sum_{g\in O(M^*/M)}g\left(\frac{\Theta_A}{\Delta^b}\right).
```

The discriminant automorphisms commute with the Weil representation.
Thus this input still has nonnegative even integral coefficients and
positive constant coefficient, and is invariant under every lattice
isometry. Borcherds' Theorem 13.3 supplies a holomorphic product
$`\Psi`$ of positive integral weight $`k`$ with unitary character on
$`SO^+(L)`$. This finite averaging changes the input, not the Salem
isometry or its length.

No nonzero rational vector is orthogonal to $`W`$. Such orthogonality
would force the primary components of both its $`E`$-coordinate and
its $`F`$-coordinate to vanish, and injectivity of field embeddings
then forces the vector to be zero. Hence no rational special divisor
contains $`\mathcal D_W`$. The locally finite effective divisor of
$`\Psi`$ restricts to a finite divisor on $`Y`$, and
$`\Psi|_Y`$ is not identically zero. These statements concern the
pullback to the arithmetic orbifold curve, so possible intersections
of its image in the ambient quotient cause no ambiguity.

There is an explicit zero on the geodesic. Here $`b=d`$, and
$`a_0=(1,0)\in L`$ has $`B(a_0,a_0)=2d`$. Its special divisor
meets the axis at the balanced point of the split norm plane, so the
positive coefficient of $`q^{-d}\mathbf e_0`$ gives a zero there
and at all its $`C`$-translates. This is the smallest norm of an
integral normal meeting the axis: such a normal has zero
$`F`$-coordinate, because every axis plane contains the primary
fixed negative line, and its nonzero $`E`$-coordinate $`x`$ has
totally positive integral norm. Thus
$`B((x,0),(x,0))=2\mathop{\rm Tr}_{F/\mathbb Q}N_{E/F}(x)\ge2d`$
by AM--GM. This threshold concerns normals in $`L`$; it supplies
neither a bound for dual-lattice normals nor a uniform ratio of zero
multiplicity to modular weight.

Let $`\mathscr L`$ be the pullback of the weight-one automorphic
line bundle. The unitary character gives a flat factor of orbifold
degree zero. The divisor-degree identity on the compact curve is

```math
\deg_{\mathrm{orb}}\mathop{\rm div}(\Psi|_Y)
=k\deg_{\mathrm{orb}}\mathscr L
=\frac{k}{2\pi}\mathop{\rm area}_{-1}(Y)\gt0.
```

For the last normalization, the conic model identifies an orthogonal
weight-one form on $`\mathcal D_W`$ with a classical weight-two
form, so $`\mathscr L`$ is the orbifold canonical bundle;
Gauss--Bonnet gives its degree. In particular this identity has no
boundary-flux term. It still controls the total divisor by the curve's
area, not by the length of the specified geodesic. A bound connecting
that divisor or a restriction height to $`\log\tau`$, uniformly in
the field, lattice and modular weight, remains necessary. This is an
application of classical arithmetic and Borcherds constructions, not
a Salem gap or a reduction of the general complex-trace Lehmer case.

On 2026-11-30 the coordinating agent and an independent review agent
checked this saved subsection and its README summary. Both read
Borel--Harish-Chandra's original Theorem 3 and Zuffetti's published
Remark 2.4. Their reviews covered the lattice and arithmetic quotient,
the exact length and discriminant averaging, nonzero restriction,
the explicit axis zero and integral-normal threshold, and the
orbifold divisor-degree normalization. The scoped diff check passed;
no numerical test or Lean verification is claimed for this symbolic
application of classical dependencies.

A [Hecke norm construction](hecke-axis-collar.md) now converts this
positive section into a meromorphic function with positive zero orders
on the same Salem axis and poles outside an explicit collar. The
construction retains all adelic components and the dual-lattice
denominator. A positive principal-part argument can instead restrict
the normals to the integral lattice, with uncontrolled pole depth;
neither version supplies a uniform length bound.

## A bounded wall search with an exact arithmetic descent test

The positive modular input also gives a finite search for possible
reflection descents. It guarantees a geometric crossing; integrality
of the reflected isometry remains a separate, exactly testable condition.
Throughout this section the Lorentz form has **one positive direction**.

Let $`K`$ be an even integral lattice of signature $`(1,b)`$, with
$`b\ge2`$, containing a vector of norm $`-2`$. Let $`C\in O(K)`$
preserve a positive cone and have expanding eigenvalue $`\tau\gt1`$.
Write $`\ell=\log\tau`$, and parametrize its unit boost axis by
$`Cx(t)=x(t+\ell)`$. Set

```math
s=\left\lceil\frac{b+1}{3}\right\rceil.
```

**Bounded crossing.** There exists $`a\in K^*`$ such that
$`0\lt-a^2\le2s`$ and $`a^\perp`$ crosses the axis transversely
in $`-\ell/2\le t\le\ell/2`$. All such vectors belong to the
finite, explicitly bounded set

```math
\mathcal A=\left\{a\in K^*:
0\lt-a^2\le2s,\quad
2(a,x(0))^2-a^2\le2s\cosh\ell,\quad
a^\perp\text{ crosses the centered period}
\right\}.
```

For the root-orbit lattice constructed above, take $`K=L_r(-1)`$
and $`b=n=\deg P`$. Thus the bound is
$`-a^2\le2\lceil(n+1)/3\rceil`$, with the original expanding
eigenvalue unchanged. The candidate vectors need not be integral
reflection roots of $`K`$.

**Proof of existence.** Apply the preceding theta construction to
$`M=K\mathbin{\perp}U`$, of signature $`(2,b+1)`$, extending
$`C`$ by the identity on the unimodular hyperbolic plane. Its
discriminant form is that of $`K`$. Raum's construction and the finite
discriminant orbit sum give a $`C`$-invariant input
$`f=2\sum_j\overline C^{\,j}\Theta_A/\Delta^s`$ of weight
$`1-(b+1)/2`$, with nonnegative integral coefficients and no exponent
below $`-s`$. In particular $`c_0(-1)\gt0`$: the zero vector of
$`A`$ and the positive coefficients of $`\Delta^{-s}`$ already
supply this coefficient.

At the cusp from $`U`$, [Borcherds' Theorems 10.3 and 13.3](https://math.berkeley.edu/~reb/papers/aut/aut.pdf)
give a continuous homogeneous piecewise-linear function on the
positive cone,

```math
\psi(y)=(\rho_W,y)\qquad(y\in W),
\qquad \psi(Cy)=\psi(y),
```

where $`\rho_W`$ is the Weyl vector of a chamber. By Koecher's principle,
the holomorphic product's cusp Fourier exponents lie in the closed positive cone;
its leading exponent in each chamber is $`\rho_W`$. Hence
$`\rho_W`$ belongs to the closed positive cone and $`\psi\ge0`$.
This is the leading-exponent argument used in Borcherds' Corollary
13.4; the input weight here is fixed by Theorem 13.3 on $`M`$.

The sign of the change across a wall follows directly from the
product. Choose a primitive dual normal $`a`$ and orient it so that
$`(a,y)\gt0`$ before crossing. The
identity

```math
1-e^{-2\pi i r(a,Z)}
=-e^{-2\pi i r(a,Z)}\bigl(1-e^{2\pi i r(a,Z)}\bigr)
```

shows that the new Weyl vector is
$`\rho_{\rm after}=\rho_{\rm before}+m_a a`$, where
$`m_a=\sum_{r\ge1}r\,c_{ra}((ra)^2/2)\gt0`$ for an active
wall, with $`r`$ integral. The sum is finite. Locally the potential is a linear function
minus $`m_a|(a,y)|/2`$. Thus every slope change is downward and
$`\psi`$ is concave on the positive cone. The norm-$`-2`$ vector
and $`c_0(-1)\gt0`$ supply an active wall, so $`\psi`$ is not
identically zero. A nonnegative concave function on an open convex
cone that vanishes at an interior point vanishes everywhere: express
that point as a convex combination of any prescribed point and
another point of the cone. Consequently $`\psi\gt0`$ everywhere.

On the axis, $`\phi(t)=\psi(x(t))`$ is positive and
$`\ell`$-periodic. Between transverse crossings it has the form
$`A\cosh t+B\sinh t`$. Walls containing the whole axis contribute
no change to this restriction; their locally finite arrangement does
not create a breakpoint along the axis. If there were no transverse
crossing in a full period, periodicity would give none anywhere, so
$`\phi''=\phi`$ on the entire line. This equation has no positive
periodic solution. There is therefore an active transverse crossing.
Its defining vector has norm at least $`-2s`$ by the principal-part
bound. Translating by $`C`$ places the crossing in the chosen period.

**Finiteness and exact enumeration.** If $`(a,x(t))=0`$, decompose
$`a`$ into its tangent-axis component and the negative-definite
orthogonal complement of the boost plane. Then

```math
|(a,x(0))|^2\le(-a^2)\sinh^2 t.
```

For $`|t|\le\ell/2`$ this gives
$`2(a,x(0))^2-a^2\le2s\cosh\ell`$. The expression on the left
is a positive-definite quadratic form, proving finiteness. The
eigenvalue $`\tau`$, a normalized choice of $`x(0)`$, and both
period endpoints can be chosen with real algebraic coordinates.
A rational outer ellipsoid therefore permits finite lattice
enumeration, followed by exact algebraic sign tests. A candidate
crosses precisely when its endpoint pairings have opposite signs
or one vanishes, excluding vectors orthogonal to the entire boost
plane. It is unnecessary to compute $`f`$ or determine which
candidates are active: the larger set $`\mathcal A`$ is nonempty.

**The arithmetic test.** For each candidate let
$`V_a=\mathop{\rm span}_{\mathbb Q}\{C^j a:j\in\mathbb Z\}`$,
$`d=\dim V_a`$, and $`Q_a(z)=\chi_{C|V_a}(z)`$. A transverse
crossing gives a nonzero spacelike boost projection. Thus $`V_a`$
contains the entire boost plane and is a nondegenerate rational
Lorentz subspace; its remaining part is negative definite. The
polynomial $`Q_a`$ is monic integral with constant term $`\pm1`$.
Define the rational reflection and its reflected polynomial by

```math
s_a(x)=x-\frac{2(x,a)}{a^2}a,
\qquad R_a(z)=\chi_{s_a C|V_a}(z).
```

The following three conditions are equivalent:

1. $`R_a\in\mathbb Z[z]`$.
2. $`2(a,C^j a)/a^2\in\mathbb Z`$ for $`1\le j\le d`$.
3. With the rescaled form $`2(\,\cdot\,,\,\cdot\,)/a^2`$,
   the orbit of $`a`$ generates an even integral lattice, stable
   under $`C^{\pm1}`$ and $`s_a`$, in which $`a^2=2`$.

Indeed, the matrix determinant lemma gives the Laurent identity

```math
\frac{R_a(z)}{Q_a(z)}
=1+\frac{2}{a^2}(a,C(zI-C)^{-1}a)
=1+\sum_{j\ge1}\frac{2(a,C^j a)}{a^2}z^{-j}.
```

Division by a monic integral polynomial proves $`1\Rightarrow2`$.
Conversely the first $`d`$ integral coefficients and the recurrence
of $`Q_a`$ give all the coefficients, and multiplication proves
$`2\Rightarrow1`$. The same recurrence, its unit constant term,
and the symmetry of the orbit pairings show that
$`\sum_{j=0}^{d-1}\mathbb Z C^j a`$ is the lattice in condition 3.
It is discrete and full because the form on $`V_a`$ is
nondegenerate; its generating vectors have norm two. Its reflection
formula is integral. Condition 3 in turn gives every pairing in
condition 2. More generally, any invariant integral lattice with
this normalized root must pass the same test. Changing a lattice
does not by itself remove a nonintegral $`R_a`$.

**What a passing candidate supplies.** It gives an integral Lorentz
isometry $`s_aC`$ with spectral radius in $`[1,\tau)`$.
To see the strictness,
use the rescaled form of condition 3 and write
$`\lambda=\tau+\tau^{-1}`$. The determinant ratio from the
[reflection-descent section](#reflection-descent-without-taking-a-power)
is

```math
\frac{R_a(z)}{Q_a(z)}
=\frac{z-z^{-1}}{2}\,h(z+z^{-1}),
\qquad
h(y)=\frac{\beta}{y-\lambda}
      +\sum_t\frac{w_t}{y-t},
\quad \beta\gt0,\quad w_t\ge0,\quad -2\le t\le2.
```

The original outlier cancels; $`h`$ has no zero above
$`\lambda`$ or below $`-2`$, and at most one zero between
$`2`$ and $`\lambda`$. Thus any new expanding eigenvalue is
strictly smaller. If none remains, $`h(2)\le0`$ and the
projection of $`a`$ to the $`C`$-fixed space vanishes. The causal
inverse $`v=(I-C)^{-1}a`$ on $`V_a`$ and a possible fixed positive
line then give the integral unit-cusp construction already proved
in that section, with expanding eigenvalue equal to the current
$`\tau`$. There is no power-dependent loss.

One may repeat the search on a passing reflected lattice. If the
cyclic Lorentz rank becomes two, its trace $`\lambda`$ is an integer
at least three; the scalar model $`R=-1`$ with
$`t^2=2(\lambda+2)`$ directly gives a unit cusp with the same
expanding pair. Otherwise strict decrease cannot continue indefinitely:
ranks do not increase and
the monic integral characteristic polynomials of bounded degree
and bounded house form a finite set. The procedure therefore
reaches a unit cusp or stops at a finite candidate set for which
every arithmetic test fails. The modular argument guarantees
crossing vectors, **not** a passing test, either initially or at
later steps. A construction choosing invariant forms or realizations
on which the needed tests pass uniformly is still missing. This section provides a finite
arithmetic search justified by the positive lift; it does not
claim a new unconditional solution of Lehmer's conjecture.

### A fixed form can fail every arithmetic test

The freedom to choose the invariant form is necessary, even in degree
four. This control gives both a local obstruction for one form and a
successful replacement, with the same Salem polynomial and isometry.
It is a check on the proposed descent, not an obstruction to Lehmer's
conjecture.

Let $`C`$ be the companion matrix, in the basis $`1,z,z^2,z^3`$, of
$`P(z)=z^4-z^3-z^2-z+1`$. In this subsection use the opposite
Lorentz convention, with **one negative direction**. Put

```math
J=\begin{pmatrix}
4&1&3&7
\\1&4&1&3
\\3&1&4&1
\\7&3&1&4
\end{pmatrix},
\qquad T=C+C^{-1}.
```

This is the integral trace form: $`C^TJC=J`$, its signature is
$`(3,1)`$, and $`e_0-e_2`$ has norm two. Thus $`K=(\mathbb Z^4,-J)`$
satisfies the bounded-wall theorem. Nevertheless, **no rational vector
whose reflection wall crosses the axis has an integral reflected
characteristic polynomial**, for this fixed form.

Here is an elementary local certificate. For an integer $`k`$ set
$`M_k=J(T-kI)`$. Modulo thirteen,

```math
JT\equiv7J,\qquad
R=\begin{pmatrix}1&7\\6&4\\1&0\\0&1\end{pmatrix},
\qquad JR\equiv0.
```

The two columns of $`R`$ span the radical of $`J`$ modulo thirteen.
On the complementary coordinates $`e_0,e_1`$, the nonsingular
quotient has Gram matrix

```math
A=\begin{pmatrix}4&1\\1&4\end{pmatrix},
\qquad -\det A\equiv11\pmod {13}.
```

The number eleven is a nonsquare modulo thirteen, so this binary
form is anisotropic. Therefore, if $`k\not\equiv7\pmod {13}`$,
every zero of $`M_k`$ modulo thirteen lies in the span of $`R`$.
On that radical the next congruence is

```math
\frac{R^TM_kR}{13}\equiv(7-k)
\begin{pmatrix}1&4\\4&8\end{pmatrix}\pmod {13}.
```

Its negative determinant is $`8(7-k)^2`$, again a nonsquare.
If a nonzero rational isotropic vector existed, clear its denominators
and divide out every common power of thirteen to obtain a primitive
integer vector $`a`$. The first congruence writes $`a=Ru+13w`$.
Since $`M_kR\equiv0\pmod {13}`$, reduction of
$`a^TM_ka=0`$ modulo $`169`$ makes $`u`$ isotropic for the second
binary form. Hence $`u\equiv0\pmod {13}`$, contradicting
primitivity. Thus a rational zero of $`M_k`$ requires
$`k\equiv7\pmod {13}`$.

For a crossing vector $`a`$, its boost projection has positive
$`J`$-norm. The two eigenspaces of $`T`$ have eigenvalues

```math
\lambda=\frac{1+\sqrt {13}}2,
\qquad t=\frac{1-\sqrt {13}}2.
```

They are $`J`$-orthogonal, and the rotation eigenspace is positive
definite. Consequently

```math
k=\frac{2(a,Ca)}{a^2}
=\frac{(a,Ta)}{a^2}\in[t,\lambda]
\subset(-3/2,5/2).
```

An integral characteristic polynomial for $`s_aC`$ would make
$`k=\mathop{\rm tr}C-\mathop{\rm tr}(s_aC)`$ an integer.
Its possible values $`-1,0,1,2`$ contradict the local certificate.
This excludes every rational crossing vector, rather than only the
bounded set supplied by the modular construction.

**A different invariant form succeeds.** Set

```math
J_1=\frac{J(6I+T)}{13}
=\begin{pmatrix}
2&1&2&4
\\1&2&1&2
\\2&1&2&1
\\4&2&1&2
\end{pmatrix}.
```

Both $`6+\lambda`$ and $`6+t`$ are positive, so $`J_1`$ has
the same Lorentz signature. It is even integral and $`C`$-invariant.
The vector $`a=e_0`$ now has norm two, has positive boost-projection
norm $`1+1/\sqrt {13}`$, and satisfies
$`\chi_{s_aC}(z)=z^4-1`$. Its reflection is integral and gives a
terminal descent. Explicitly,
$`v=(I-C)^{-1}a=(2,1,0,-1)`$ has norm $`-4`$ and
$`(v,Cv)=-5`$. Adding a fixed orthogonal positive vector of norm
four makes $`e=v+h`$ an integral null vector with $`(e,Ce)=-1`$.
The resulting unit-cusp model retains the original Salem eigenvalue.
This changes the invariant rational form; changing only the lattice
for $`(C,J)`$ could not pass the preceding test.

The [standard-library exact control](verify_borcherds_descent.py)
checks the two invariant forms, both binary congruence certificates,
the Laurent identity, the reflected polynomials, and the terminal
unit-cusp pairings. It does not enumerate general wall sets or
assert a successful form selection for arbitrary Salem inputs.

On 2026-11-29 the coordinating agent and a parallel reviewer checked
the saved bounded-wall argument against the cited Borcherds source.
A second parallel reviewer checked the saved quartic subsection and
its exact replay, including the symbolic local certificate. These
mathematical reviews passed, and the coordinating agent ran the
arithmetic replay successfully. This is supporting research with
explicitly unresolved form selection, without Lean verification or
a claim to have proved a uniform Salem or Mahler gap.

## Remaining existence step and review scope

The unresolved step is to choose a rationally rescaled basis of the
reversing half-space, or another rational symmetric frame, whose unique
correction passes positivity and the signature test. Rational
diagonalization and scaling do not guarantee either condition. There
is no assertion that every
Salem input passes, and the unrestricted Lehmer conjecture additionally
allows several expanding conjugates.

The argument uses finite-dimensional Gram realization, cyclic Fourier
positivity, the integer cycle-Laplacian image, rational quadratic-form
diagonalization, with the four-square identity used only for the optional
equal-displacement subclass. The reduction to the
unit-frame spectral-gap theorem is an application of the existing
research package, not a new standalone gap theorem.

On 2026-11-29 the coordinating agent and a parallel agent independently
reviewed the mathematical derivation, including the prescribed-period
argument, centered-fraction rule, cycle wrap, constant-mode cancellation,
the signature boundary, and exact spectral retention. This records
mathematical review of the derivation, not a run of an exact verifier or
Lean verification. Saved-file review and computational receipts are
recorded separately when completed.

The [standard-library exact replay](verify_matrix_cusp_completion.py)
implements the unique-candidate test. It checks explicit quadratic source
isometries with auxiliary periods two and four, including a zero fixed
form, and reuses the previously verified degree-ten Salem source. A
rational Hadamard change couples four quadratic channels; its source is
cyclic and its completion matrix has three negative eigenvalues and one
zero eigenvalue. Separate rejection controls exercise the entry bound,
zero Fourier mode, block positivity, and excess negative index. In the
block-positivity rejection every diagonal kernel passes, while an exact
joint quadratic vector has value $`-32/5`$. The coordinating agent ran
these controls successfully. They check the construction and its boundary
cases; the written argument proves the criterion in general.

The generalized replay also checks actual quadratic sources with unequal,
off-diagonal, singular and zero correction displacement. The off-diagonal
control has an even cycle-image matrix at zero that is not twice the
identity, testing the generalized parity step. An additional quartic
Salem source verifies the one-copy starting-frame construction, with
displacement $`\mathop{\rm diag}(8/9,39/50)`$; this control makes no claim
that its completion passes. The coordinating agent ran all old and new
controls successfully after generalizing the verifier.

The parallel reviewer subsequently read the saved proof and checked the
source-cyclicity and noncyclotomic hypotheses, radical quotient,
block-resolvent symmetry transfer, and canonical four-copy construction.
That mathematical review passed; it is not a computational receipt.

The coordinating agent and a second parallel reviewer independently
checked the saved arithmetic-return section on 2026-11-29. Both reviews
passed the denominator divisibility, resultant norm, return-time
inequality, geodesic normalization and quaternion-scaling argument.
This is review of the written proof; no additional computational test
or Lean verification is claimed for that section.

On 2026-11-29 the coordinating agent and a parallel reviewer independently checked the saved
general-displacement extension and its README scope. The review passed
the singular positive-semidefinite correction, entrywise period and
rounding bounds, even cycle-image condition, and one-copy rational
starting frame. It also checked that the scalar return-time bound
remains confined to its stated subclass. This is mathematical and
navigation review; no new computational run is claimed by that reviewer.

A second parallel reviewer read the final generalized proof and verifier.
That audit passed the full-matrix API, exact bounds, generalized parity,
new source constructions and quartic characteristic-polynomial check.
The reviewer did not rerun the controls; their successful execution is
the coordinating agent's receipt above.

On 2026-11-29 the coordinating agent and a parallel reviewer
independently checked the saved single-channel index-two construction
and its README scope. Both reviews passed the spacelike cyclic-vector
choice, integral orbit lattice, exact characteristic polynomial and
three-vector obstruction to extending the specified column. This is
review of a symbolic supporting proof; no new numerical test or Lean
verification is claimed.

On 2026-11-29 the coordinating agent and a parallel reviewer
independently checked the saved geometry subsection, its README link
and primary citations. Both reviews passed the signatures and
dimensions, AdS fixed point, hyperbolic translation length, integral
root-orbit lattice and exact characteristic polynomial. They also
checked the additional scaling, avoidance of every norm-two root
mirror, and exclusion of every nonzero power from the norm-two Weyl
group, with its stated scope. This is review of the written proof;
no new computational test was needed.
